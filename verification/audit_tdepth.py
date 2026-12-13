"""
Independent T-Count and T-Depth Audit for the 7 Matroid-Partitioned Schoolbook Circuits.
Parses standalone OpenQASM 2.0 files in `circuits/tdepth_optimal_qasm/` and verifies:
  1. Only Clifford+T gates {cx, cz, s, sdg, z, t, tdg} appear (zero hidden non-Clifford gates).
  2. Achieved zero-ancilla T-depth equals the exact information-theoretic layer lower bound ceil(T / n).
"""
import glob
import math
import os
import re


def audit_qasm(path: str):
    text = open(path, encoding="utf-8").read()
    m_q = re.search(r"qreg\s+q\[(\d+)\]\s*;", text)
    assert m_q, f"Missing qreg declaration in {path}"
    n = int(m_q.group(1))
    td = [0] * n
    t_count = 0
    allowed = {"h", "cx", "cz", "s", "sdg", "z", "t", "tdg"}

    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("//") or line.startswith(("OPENQASM", "include", "qreg")):
            continue
        gate = line.split()[0]
        assert gate in allowed, f"Unexpected gate {gate!r} in {path}: {line}"
        m1 = re.match(r"(t|tdg)\s+q\[(\d+)\]\s*;", line)
        m2 = re.match(r"(cx|cz)\s+q\[(\d+)\]\s*,\s*q\[(\d+)\]\s*;", line)
        if m1:
            q = int(m1.group(2))
            td[q] += 1
            t_count += 1
        elif m2:
            a, b = int(m2.group(2)), int(m2.group(3))
            mx = max(td[a], td[b])
            td[a] = mx
            td[b] = mx

    lb = math.ceil(t_count / n)
    achieved = max(td) if td else 0
    assert achieved == lb, f"T-depth mismatch on {path}: achieved {achieved} != ceil({t_count}/{n})={lb}"
    return n, t_count, lb, achieved


def main():
    files = sorted(glob.glob("circuits/tdepth_optimal_qasm/*.qasm"))
    assert len(files) == 7, f"Expected 7 QASM files, found {len(files)}"
    print("=== INDEPENDENT T-DEPTH AUDIT (circuits/tdepth_optimal_qasm/) ===")
    print(f"  {'Circuit File':<30} | {'n':>2} | {'T':>3} | {'ceil(T/n)':>9} | {'Achieved':>8} | Status")
    print("  " + "-" * 72)
    for f in files:
        n, tc, lb, ach = audit_qasm(f)
        print(f"  {os.path.basename(f):<30} | {n:>2} | {tc:>3} | {lb:>9} | {ach:>8} | EXACT OPT")
    print("\nALL 7 MATROID-PARTITIONED SCHOOLBOOK CIRCUITS HIT EXACT T-DEPTH = ceil(T/n)!")


if __name__ == "__main__":
    main()
