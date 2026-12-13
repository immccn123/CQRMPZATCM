#!/usr/bin/env bash
# One-command reviewer verification script (Linux / macOS)
# Run from the repo/ root directory: bash reproduce.sh
set -euo pipefail

mkdir -p build

echo "=== [1/3] Compiling & Running Core Exactness, Regressions & Micro-Benchmarks (src/quotient_rm24.rs) ==="
rustc -O -C target-cpu=native src/quotient_rm24.rs -o build/quotient_rm24
./build/quotient_rm24

echo ""
echo "=== [2/3] Running Independent T-Depth Lower-Bound Audit (circuits/tdepth_optimal_qasm/) ==="
python3 verification/audit_tdepth.py

echo ""
echo "=== [3/3] Running Full 5-Tier Verification (FullSignature + Mobius + Qiskit + PyZX) ==="
python3 verification/verify_official_vartodd_stacked.py

if command -v lake >/dev/null 2>&1; then
  echo ""
  echo "=== [Optional] Running Formal Lean 4 Verification (formal/) ==="
  (cd formal && lake build)
fi

echo ""
echo "ALL REVIEWER VERIFICATION CHECKS PASSED!"
