"""
Exact No-Ancilla Parallel T-Depth Certification (Amy-Maslov-Mosca Binary Linear Matroid Partitioning)
for all 14 Frontier SOTA Relay Records inside repo/.

Run from the repository root:
    python verification/analyze_tdepth_matroid.py
"""
import json
import math
import os
import sys
from collections import deque
from qiskit import qasm2

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))
from verify_stacked_qiskit_pyzx import load_txt_to_np


def mat_to_int_rows(mat):
    m, n = mat.shape
    rows = []
    for r in range(m):
        v = 0
        for j in range(n):
            if mat[r, j]:
                v |= (1 << j)
        rows.append(v)
    return rows


def gf2_basis_insert(basis, v):
    x = v
    while x:
        b = x.bit_length() - 1
        if b in basis:
            x ^= basis[b]
        else:
            return True
    return False


def circuit_of_element(vecs, idxs, target_v):
    basis = {}
    for pos, i in enumerate(idxs):
        x = vecs[i]
        mask = 1 << pos
        while x:
            b = x.bit_length() - 1
            if b in basis:
                bv, bm = basis[b]
                x ^= bv
                mask ^= bm
            else:
                basis[b] = (x, mask)
                break
    x = target_v
    mask = 0
    while x:
        b = x.bit_length() - 1
        if b in basis:
            bv, bm = basis[b]
            x ^= bv
            mask ^= bm
        else:
            return None
    dep = []
    m = mask
    while m:
        lsb = m & -m
        pos = lsb.bit_length() - 1
        dep.append(idxs[pos])
        m ^= lsb
    return dep


def can_partition_into_k_bases(vecs, k):
    m = len(vecs)
    layers = [[] for _ in range(k)]
    elem_layer = [-1] * m
    bases = [{} for _ in range(k)]
    unassigned = []
    for i in range(m):
        placed = False
        for L in range(k):
            x = vecs[i]
            while x:
                b = x.bit_length() - 1
                if b in bases[L]:
                    x ^= bases[L][b]
                else:
                    bases[L][b] = x
                    layers[L].append(i)
                    elem_layer[i] = L
                    placed = True
                    break
            if placed:
                break
        if not placed:
            unassigned.append(i)

    for src in unassigned:
        parent = {src: None}
        q = deque([src])
        found_layer = None
        last_elem = None
        while q and found_layer is None:
            u = q.popleft()
            v = vecs[u]
            for L in range(k):
                if elem_layer[u] == L:
                    continue
                dep = circuit_of_element(vecs, layers[L], v)
                if dep is None:
                    found_layer = L
                    last_elem = u
                    break
                for w in dep:
                    if w not in parent:
                        parent[w] = (u, L)
                        q.append(w)
        if found_layer is None:
            return None
        cur = last_elem
        target_L = found_layer
        while True:
            prev_info = parent[cur]
            old_L = elem_layer[cur]
            if old_L != -1:
                layers[old_L].remove(cur)
            layers[target_L].append(cur)
            elem_layer[cur] = target_L
            if prev_info is None:
                break
            cur, target_L = prev_info[0], old_L
    return layers


def exact_min_t_depth(mat):
    vecs = mat_to_int_rows(mat)
    m, n = mat.shape
    lb = math.ceil(m / n)
    k = lb
    while True:
        layers = can_partition_into_k_bases(vecs, k)
        if layers is not None:
            seen = set()
            for L in layers:
                b = {}
                for idx in L:
                    assert idx not in seen
                    seen.add(idx)
                    assert gf2_basis_insert(b, vecs[idx])
                    x = vecs[idx]
                    while x:
                        bit = x.bit_length() - 1
                        if bit in b:
                            x ^= b[bit]
                        else:
                            b[bit] = x
                            break
            assert len(seen) == m
            return k, lb, [len(L) for L in layers]
        k += 1


def main():
    sr = json.load(open(os.path.join(ROOT, "data/results/results_sota_relay_14.json")))
    print("=== EXACT NO-ANCILLA T-DEPTH (EDMONDS MATROID PARTITION) & QASM GATE AUDIT ===")
    print(f"{'Circuit':<28} {'n':>3} {'T':>4} {'ceil(T/n)':>9} {'Exact TD':>8} {'Optimal?':>9} {'CNOT':>6} {'Clifford1/2':>11}")
    print("-" * 88)
    hits = 0
    for r in sr["records"]:
        mat = load_txt_to_np(os.path.join(ROOT, r["parity_file"]))
        td, lb, sizes = exact_min_t_depth(mat)
        qc = qasm2.load(os.path.join(ROOT, r["qasm_file"]))
        ops = dict(qc.count_ops())
        cx = int(ops.get("cx", 0))
        cliff = sum(int(ops.get(g, 0)) for g in ("s", "sdg", "z", "cz"))
        assert td == r["exact_t_depth"] and lb == r["t_depth_lb"]
        assert cx == r["cx_count"] and cliff == r["diag_clifford_count"]
        if td == lb:
            hits += 1
        opt_flag = "YES (=LB)" if td == lb else f"+{td - lb}"
        print(f"{r['name']:<28} {r['n']:>3} {r['new_t']:>4} {lb:>9} {td:>8} {opt_flag:>9} {cx:>6} {cliff:>11}")
    print("-" * 88)
    print(f"VERIFIED: {hits}/{len(sr['records'])} certified frontier circuits achieve exact optimal no-ancilla T-depth = ceil(T/n)!")


if __name__ == "__main__":
    main()
