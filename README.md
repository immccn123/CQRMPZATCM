# PLEASE NOTICE

Most contribution of this research is made by LLM agents. The author is not a quantum computing researcher. The algorithms, code implementations, and accompanying technical draft in this repository were generated through an LLM-assisted exploration workflow.

---

# Coset-Quotient Reed-Muller Projection for T-Count Minimization

Code, verified circuits, and Lean 4 proofs accompanying [paper/CQRMPZATCM.pdf](paper/CQRMPZATCM.pdf) ([LaTeX source](paper/CQRMPZATCM.tex)).

This repo implements quotient-space search over $\mathbb{F}_2^n / K$ ($d = \dim K \in \{2, 3\}$) for zero-ancilla Clifford+$T$ phase-polynomial optimization. For $d = 3$, it computes globally optimal 4-cube moves in expected $O(m+1)$ time. For $d = 2$, it runs an exact thresholded search over Kasami-Tokura weight-23/24 codewords using Top-5 empty-coset dominance, Balanced-Split MITM, and depth-3 Monien avoidance-tree buckets.

## Quick verification

Everything in `src/` compiles with plain `rustc` (stdlib only, no Cargo crates). From the repo root, run `bash reproduce.sh` on Linux/macOS or `.\reproduce.ps1` on Windows, or run the checks individually.

```bash
# 1. Core exactness oracle (200 trials, 400 tau-checks), boundary regressions
#    (n=7 m=22 double-negative, k=3, k=4), and micro-benchmarks (~5 s)
mkdir -p build
rustc -O -C target-cpu=native src/quotient_rm24.rs -o build/quotient_rm24
./build/quotient_rm24

# 2. Check achieved T-depth == ceil(T/n) on the 7 schoolbook QASM files (<1 s)
python3 verification/audit_tdepth.py

# 3. 5-tier verification on the 15 directly-stacked official VarTODD circuits (~30 s)
pip install -r requirements.txt
python3 verification/verify_official_vartodd_stacked.py
```

The Lean 4 proofs require Lean `v4.36.0` (pinned in `formal/lean-toolchain`) with no Mathlib dependency.

```bash
cd formal && lake build   # ~10 s; prints #print axioms for all 24 theorems
```

## Layout

- `paper/` holds the compiled PDF (`CQRMPZATCM.pdf`, 17 pages), `CQRMPZATCM.tex`, `references.bib`, and `generate_figures.py` (re-plots Figures 1-3 directly from `data/results/*.json`).
- `src/` holds four standalone Rust programs.
  - `quotient_rm24.rs` implements the 3D projection (`rref_3d`, `project_3d_om`, L224-305), Monien depth-3 avoidance-tree buckets (`AvoidNode`, L415-463), exact 2D RM24 search (`search_2d_rm24_exact`, L650-914), and threshold-exhaustive oracle & regressions (`oracle_2d_separate`, L922-1190).
  - `operator_duel.rs` runs the 4-way policy duel under matched wall-clock budgets (Table 2).
  - `stack_official_vartodd.rs` runs post-optimization directly on unmodified 16-seed official `VarTODD` C++ outputs (Table 3, Protocol 1).
  - `stack_sota.rs` runs stacking on 16-start full-signature TODD floors (Table 3, Protocol 2).
- `formal/` contains Lean 4.36.0 proofs of 24 theorems across four modules (`BalancedSplit.lean`, `AvoidanceTree.lean`, `Theorem3DominanceAndMITM.lean`, `AlgebraicAndReductions.lean`) plus `QuotientRM.lean` for `#print axioms` checks. Every theorem depends only on `[propext, Classical.choice, Quot.sound]` (no `sorry`, no custom axioms, no compiler-trust axioms). Theorem 2(2) takes the Kasami-Tokura `d >= 2` lower bound as an explicit hypothesis, and Theorem 3(2) proves the exact combinatorial 6-XOR/5-XOR reductions without assuming the $k$-XOR conjecture as an axiom.
- `verification/` contains `verify_official_vartodd_stacked.py` (FullSignature, exhaustive wt-$\le 3$ mod-8 Möbius check up to $n=61$, Qiskit full-$2^n$ statevector for $n\le 18$, Qiskit/PyZX QASM gate audit, 100k random states), `verify_stacked_qiskit_pyzx.py`, and `audit_tdepth.py`.
- `data/` stores the input `.npy` / parity matrices, official 16-seed `VarTODD` outputs, archived stacked outputs, and JSON logs behind Tables 2-4 and Figures 1-3.
- `circuits/` stores 30 OpenQASM 2.0 files for the directly-stacked `VarTODD` comparison and 7 matroid-scheduled $T$-depth-optimal schoolbook circuits.

## Re-running experiments

You can run the fast self-tests (`k=4`, `m=22`, deterministic diff-pool order) on the three experiment binaries before launching longer runs.

```bash
rustc -O -C target-cpu=native src/operator_duel.rs -o build/operator_duel && ./build/operator_duel --self-test
rustc -O -C target-cpu=native src/stack_official_vartodd.rs -o build/stack_official_vartodd && ./build/stack_official_vartodd --self-test
rustc -O -C target-cpu=native src/stack_sota.rs -o build/stack_sota && ./build/stack_sota --self-test
```

Full experiment runs write fresh outputs into `runs/` and leave `data/` and `circuits/` untouched.

```bash
./build/operator_duel            # Table 2 (~4 min)
./build/stack_official_vartodd   # Table 3, Protocol 1
./build/stack_sota               # Table 3, Protocol 2
python3 paper/generate_figures.py
```

Because these searches terminate on wall-clock budgets across 16 threads, fresh runs vary slightly from the archived numbers. In the archived run (backed by all QASM files in `circuits/`), direct stacking reduced 10/14 $\mathrm{GF}(2^4)$-$\mathrm{GF}(2^{10})$ circuits beyond 16-seed official `VarTODD` ($-58$ $T$-gates total), and taking the row-wise best across Protocols 1 and 2 brought aggregate Vandaele $T$-count from 955 (published `VarTODD` CSV) down to 785 ($-17.8\%$). On an independent local rerun, direct stacking reduced 12/14 circuits ($-52$ $T$-gates) and the Vandaele total was 793 ($-17.0\%$, matching 5/7 rows identically).

## License

This repository is licensed under [Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0)](https://creativecommons.org/licenses/by-sa/4.0/) ([`LICENSE`](LICENSE)).
