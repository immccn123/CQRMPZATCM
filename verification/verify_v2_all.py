"""
Standalone 5-Tier Independent Certification for ALL v2 Benchmark Artifacts inside repo/:
  1. Protocol A (--raw, from scratch, zero VarTODD): 15 circuits
  2. Protocol B (single-seed official 16-seed VarTODD direct stacking): 14 circuits
  3. Frontier SOTA Relay (AlphaTensor-Quantum / Wang tcount-rm-lns / GigaEvo-VarTODD): 14 circuits

Run from the repository root:
    python verification/verify_v2_all.py

Checks performed on every circuit (43 total):
  - Tier 1: Exact Z2 FullSignature (L, Q, C mod 2) equality vs reference matrix
  - Tier 2: Pure-Clifford residual + exhaustive wt <= 3 mod-8 Mobius completeness
  - Tier 3: IBM Qiskit OpenQASM 2.0 parse & gate audit (+ full 2^n Statevector for n <= 18)
  - Tier 4: Oxford PyZX OpenQASM 2.0 parse & T-count audit
  - Tier 5: 100,000 random computational basis states mod-8 phase regression
"""
import json
import os
import sys
import tempfile
import time
import numpy as np
import pyzx as zx
import qiskit
from qiskit import qasm2
from qiskit.quantum_info import Statevector

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))

from verify_stacked_qiskit_pyzx import (
    load_txt_to_np,
    synthesize_phase_poly_qasm,
    write_qasm,
    eval_pyzx_circuit_on_states,
)


def full_signature_np(mat):
    n = mat.shape[1]
    lin = np.bitwise_xor.reduce(mat, axis=0) if len(mat) else np.zeros(n, dtype=np.uint8)
    quad = []
    cubic = []
    for i in range(n):
        mi = mat[:, i] == 1
        if not np.any(mi):
            continue
        sub_i = mat[mi]
        for j in range(i + 1, n):
            mj = sub_i[:, j] == 1
            cnt_ij = int(np.count_nonzero(mj))
            if cnt_ij & 1:
                quad.append((i, j))
            if cnt_ij == 0:
                continue
            sub_ij = sub_i[mj]
            for k in range(j + 1, n):
                if int(np.count_nonzero(sub_ij[:, k])) & 1:
                    cubic.append((i, j, k))
    return (tuple(lin.tolist()), tuple(quad), tuple(cubic))


def build_mobius_and_random(n, seed):
    rng = np.random.default_rng(seed)
    w_list = [[0] * n]
    for i in range(n):
        r = [0] * n; r[i] = 1; w_list.append(r)
    for i in range(n):
        for j in range(i + 1, n):
            r = [0] * n; r[i] = 1; r[j] = 1; w_list.append(r)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                r = [0] * n; r[i] = 1; r[j] = 1; r[k] = 1; w_list.append(r)
    w_arr = np.array(w_list, dtype=np.uint8)
    rand_arr = rng.integers(0, 2, size=(100_000, n), dtype=np.uint8)
    return len(w_arr), np.vstack([w_arr, rand_arr]), rng


def verify_one(label, ref_mat, opt_parity_rel, opt_qasm_rel, expected_t, tmpdir, run_sv=True):
    t0 = time.time()
    opt_mat = load_txt_to_np(os.path.join(ROOT, opt_parity_rel))
    qasm_path = os.path.join(ROOT, opt_qasm_rel)
    n = ref_mat.shape[1]
    assert opt_mat.shape == (expected_t, n), f"{label}: shape {opt_mat.shape} != ({expected_t}, {n})"

    # Tier 1: Exact Z2 FullSignature
    assert full_signature_np(ref_mat) == full_signature_np(opt_mat), f"{label}: FullSignature mismatch!"

    # Synthesize reference QASM to temporary file for exact mod-8 & statevector comparison
    ref_gates = synthesize_phase_poly_qasm(ref_mat, None)
    ref_qasm = os.path.join(tmpdir, f"{label}_ref.qasm")
    write_qasm(n, ref_gates, ref_qasm)

    # Tier 3a & Tier 4: IBM Qiskit + Oxford PyZX parse & non-Clifford audit on published QASM
    qc_ref = qasm2.load(ref_qasm)
    qc_opt = qasm2.load(qasm_path)
    ops = dict(qc_opt.count_ops())
    non_cliff = {k: v for k, v in ops.items() if k not in {"cx", "s", "sdg", "z", "cz"}}
    assert qc_opt.num_qubits == n
    assert set(non_cliff.keys()) == {"t"} and non_cliff["t"] == expected_t
    zx_opt = zx.Circuit.from_qasm_file(qasm_path)
    assert zx_opt.qubits == n and zx_opt.tcount() == expected_t

    # Tier 2 + Tier 5: Exhaustive wt <= 3 Mobius completeness + 100,000 random basis states
    w_cnt, all_st, rng = build_mobius_and_random(n, 20261214 + n * 53 + expected_t)
    ph_ref = eval_pyzx_circuit_on_states(ref_qasm, n, all_st)
    ph_opt = eval_pyzx_circuit_on_states(qasm_path, n, all_st)
    mm = int(np.count_nonzero(ph_ref != ph_opt))
    assert mm == 0, f"{label}: {mm} phase mismatches!"

    # Tier 3b: Full 2^n Qiskit Statevector for n <= 18
    sv_note = ""
    if run_sv and n <= 18:
        dim = 1 << n
        raw = (rng.standard_normal(dim) + 1j * rng.standard_normal(dim)).astype(np.complex128)
        raw /= np.linalg.norm(raw)
        psi = Statevector(raw)
        out_ref = psi.evolve(qc_ref)
        out_opt = psi.evolve(qc_opt)
        fid = float(np.abs(np.vdot(out_ref.data, out_opt.data)) ** 2)
        err = float(np.max(np.abs(out_opt.data - out_ref.data)))
        assert abs(fid - 1.0) < 1e-12 and err < 1e-11, f"{label}: SV mismatch fid={fid} err={err}"
        sv_note = f" + SV 2^{n} (err={err:.2e})"

    dt = time.time() - t0
    print(f"  [PASS] {label:<30} n={n:>2} T={expected_t:>3} | Mobius {w_cnt:>6,}+100k: 0 err{sv_note} ({dt:.2f}s)")


def main():
    print(f"=== STANDALONE 5-TIER CERTIFICATION (Qiskit {qiskit.__version__} + PyZX {zx.__version__}) ===")
    total = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        # 1. Protocol A
        pa = json.load(open(os.path.join(ROOT, "data/results/results_protocol_a_raw.json")))
        print(f"\n[1/3] Protocol A (--raw from scratch): {len(pa['records'])} circuits")
        for r in pa["records"]:
            ref_mat = (np.load(os.path.join(ROOT, r["ref_npy"]), allow_pickle=True) != 0).astype(np.uint8)
            verify_one(r["name"], ref_mat, r["parity_file"], r["qasm_file"], r["protocol_a_t"], tmpdir)
            total += 1

        # 2. Protocol B
        pb = json.load(open(os.path.join(ROOT, "data/results/results_protocol_b_vartodd.json")))
        print(f"\n[2/3] Protocol B (single-seed official VarTODD stacking): {len(pb['records'])} circuits")
        for r in pb["records"]:
            ref_mat = (np.load(os.path.join(ROOT, r["ref_npy"]), allow_pickle=True) != 0).astype(np.uint8)
            verify_one(r["name"], ref_mat, r["parity_file"], r["qasm_file"], r["protocol_b_t"], tmpdir)
            total += 1

        # 3. Frontier SOTA Relay (14 records)
        sr = json.load(open(os.path.join(ROOT, "data/results/results_sota_relay_14.json")))
        print(f"\n[3/3] Frontier SOTA Relay (14 breakthroughs): {len(sr['records'])} circuits")
        for r in sr["records"]:
            ref_mat = load_txt_to_np(os.path.join(ROOT, r["ref_parity_file"]))
            verify_one(r["name"], ref_mat, r["parity_file"], r["qasm_file"], r["new_t"], tmpdir)
            total += 1

    print(f"\nALL {total}/{total} v2 CIRCUITS PASSED 5-TIER INDEPENDENT CERTIFICATION (0 ERRORS)!")


if __name__ == "__main__":
    main()
