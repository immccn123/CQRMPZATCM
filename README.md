# PLEASE NOTICE

Most contribution of this research is made by LLM agents. The author is not a quantum computing researcher. The algorithms, code implementations, and accompanying technical draft in this repository were generated through an LLM-assisted exploration workflow.

---

# Coset-Quotient Reed-Muller Projection for T-Count Minimization

Code, verified circuits, and Lean 4 proofs accompanying [paper/CQRMPZATCM.pdf](paper/CQRMPZATCM.pdf) ([LaTeX source](paper/CQRMPZATCM.tex)).

This repo implements quotient-space search over $\mathbb{F}_2^n / K$ ($d = \dim K \in \{2, 3\}$) for zero-ancilla Clifford+$T$ phase-polynomial optimization. For fixed $d = 3$, it computes globally optimal 4-cube and multi-coset moves in expected $O(m+1)$ time. For fixed $d = 2$, it runs exact thresholded searches over Kasami-Tokura weight-23/24 codewords (Top-5 dominance, Balanced-Split MITM, depth-3 Monien avoidance-tree buckets) and generalizes to Top-$(2r-1)$ and weight-31/32 search. Across entire Grassmannians $\mathrm{Gr}(3,n)$ and $\mathrm{Gr}(2,n)$, local-occupancy cores (4-point parallelograms for 3D; 3-point affine cores with exact difference-degree bound $F(U) \ge 2r+2$ for 2D) enable exact, zero-sampling local-minimality certification up to $n = 96$ in milliseconds.

## Quick verification

Everything in `src/` compiles with plain `rustc` (stdlib only, no Cargo crates). From the repo root, you can run the checks below directly.

```bash
# 1. Core RM24 exactness oracle (200 trials, 400 tau-checks), boundary regressions
#    (n=7 m=22 double-negative, k=3, k=4), and micro-benchmarks (~5 s)
mkdir -p build
rustc -O -C target-cpu=native src/quotient_rm24.rs -o build/quotient_rm24
./build/quotient_rm24

# 2. Exact Global Gr(3,n) and Gr(2,n) RM23/24 full-Grassmannian brute-force oracles
#    (100/100 trials each across n=6..8, 0 misses) + millisecond audit on repo circuits
rustc -O -D warnings -C target-cpu=native src/exact_global_3d.rs -o build/exact_global_3d
./build/exact_global_3d
rustc -O -D warnings -C target-cpu=native src/exact_global_2d_rm24.rs -o build/exact_global_2d_rm24
./build/exact_global_2d_rm24

# 3. Exact 2D-RM32 (weight 31/32) self-test (m=28 -> -16 + 50/50 O(C(k,8)) oracle)
rustc -O -D warnings -C target-cpu=native src/rm32_explorer.rs -o build/rm32_explorer
./build/rm32_explorer --self-test

# 4. 5-tier verification on all 43 OpenQASM 2.0 circuits
#    (Protocol A: 15, Protocol B: 14, Frontier SOTA Relay: 14; ~40 s)
pip install -r requirements.txt
python3 verification/verify_v2_all.py

# 5. Exact Edmonds matroid-partition T-depth audit on all 14 frontier circuits (<2 s)
python3 verification/analyze_tdepth_matroid.py
```

The Lean 4 formalization requires Lean `v4.36.0` (pinned in `formal/lean-toolchain`) with zero Mathlib dependency.

```bash
cd formal && lake build   # ~10 s; checks all 40 theorems and prints #print axioms
```

## Summary of verified results

- **Unified single-run protocols** (`src/relay_u128.rs`, 12 threads, 60 s stagnation patience / 600 s hard cap, Appendix C Table 4 in the paper):
  - **Protocol A (`--raw`, from scratch, zero VarTODD)**: Vandaele $\mathrm{GF}(2^4)\text{--}\mathrm{GF}(2^{10})$ drops from 1,293 to **779** ($-18.43\%$ vs. published `VarTODD` CSV 955); Khoruzhii `PolyTof` drops from 1,018 to **715**; 61-qubit `adder_8` reaches **117** in 3.4 s.
  - **Protocol B (single-seed direct stacking on official 16-seed `VarTODD` C++ outputs)**: strictly improves 13/14 arithmetic circuits by **$-114$ $T$-gates** (1,636 to 1,522: Vandaele 909 to **823**, `PolyTof` 727 to **699**).
- **Frontier SOTA relay** (post-optimization initialized from published upstream matrices, Table 2 in the paper):
  - **14 five-tier-certified improvements** totaling **$-44$ $T$-gates** below best published zero-ancilla results (2,566 to 2,522): 3/11 on Wang `tcount-rm-lns` (`gf_2pow10`: 194 to **185**, `hamming_15_high_b8`: 97 to **95**, `qcla_mod_7_b2`: 102 to **100**), 1 on DeepMind `AlphaTensor-Quantum` (`gf_2pow7`: 104 to **101**), and 10/18 (10/11 of $\mathrm{GF}(2^5)\text{--}\mathrm{GF}(2^{16})$) on `GigaEvo-VarTODD` (including `gf2^10_khor`: 157 to **155** and `gf2^16`: 385 to **383**).
  - **14/14 achieve exact optimal no-ancilla $T$-depth layering $\lceil T/n \rceil$** for their fixed parity sets under Edmonds binary-matroid partitioning, eliminating a full parallel $T$-layer on `giga_gf29` ($7 \to 6$) and `giga_gf216` ($9 \to 8$).
- **Exact multi-neighborhood local-minimality certification ($\mathrm{Gr}(3,n)$, $\mathrm{Gr}(2,n)$ RM23/24, 1D/2-hop) & weight-32 phase boundary**:
  - `src/exact_global_3d.rs` and `src/exact_global_2d_rm24.rs` certify all 17 audited converged circuits up to 96-qubit `GF(2^32)` ($T=1{,}177$) as exact local minima simultaneously with respect to all $\mathrm{Gr}(3,n)$ 3D moves ($\le 305.9\text{ ms}$) and all $\mathrm{Gr}(2,n)$ RM23/24 moves ($\le 210.8\text{ ms}$, pruning $\binom{1178}{3} = 271.76\text{M}$ triple cores to 241 unique 2D subspaces, $1.13\times 10^6\times$ losslessly).
  - Probing **264,519,922** exact 2D-RM32 planes across 16 converged circuits (`src/rm32_explorer.rs`) finds **0** strict weight-31/32 improvements (16/16).
  - Exhaustively auditing all **362,253** distinct 1D shifts across 16 circuits (`src/exhaustive_1d_audit.rs`, `src/twohop_1d_search.rs`) certifies 16/16 as exact 1-hop 1D-TODD local minima (12/16 also exact 2-hop local minima), with neutral 1D density decaying from $4.82\%$ ($\mathrm{GF}(2^5)$) down to $0.55\%$ ($\mathrm{GF}(2^{16})$) and $0.19\%\text{--}0.21\%$ ($n=58\text{--}59$).

## Layout

- `paper/` holds the compiled PDF (`CQRMPZATCM.pdf`, 20 pages: cover/TOC, 8-page main body, references, and Appendices A--D), `CQRMPZATCM.tex`, `references.bib`, and `generate_figures.py` (regenerates all 4 vector figures strictly from `data/results/*.json`).
- `src/` holds twelve standalone zero-dependency Rust programs:
  - `quotient_rm24.rs` (3D expected-$O(m+1)$ projection, depth-3 Monien avoidance-tree buckets, exact 2D-RM24 search, threshold-exhaustive oracle & regressions).
  - `exact_global_3d.rs` & `exact_global_2d_rm24.rs` (zero-sampling exact global Grassmannian $\mathrm{Gr}(3,n)$ parallelogram-core and $\mathrm{Gr}(2,n)$ $F(U)\ge 8$ difference-degree certifiers, each backed by 100/100 full-Grassmannian brute-force oracles).
  - `incr_grassmannian_bench.rs` & `relay_incr.rs` ($O(|D|\cdot m)$ incremental difference-index maintenance benchmark with 50-step bit-for-bit audit, plus controlled `baseline` / `incr-sm` / `incr-hybrid` exact-harvest state-machine ablation).
  - `relay_u128.rs` (128-qubit multi-personality elite-pool relay engine backing Protocols A/B, the 14 frontier improvements, and `--no-rm24` ablation).
  - `rm32_explorer.rs` (exact 2D-RM32 solver with Top-7 dominance, 4+4 Balanced-Split, depth-4 Monien avoidance trees, and `--self-test` $O(\binom{k}{8})$ oracle).
  - `exhaustive_1d_audit.rs` & `twohop_1d_search.rs` (exhaustive all-pairs 1-hop and 2-hop 1D-TODD nullspace spectral certifiers).
  - `operator_duel.rs`, `stack_official_vartodd.rs`, `stack_sota.rs` (4-way policy duel and earlier stacking benchmarks, all supporting `--self-test`).
- `formal/` contains Lean 4.36.0 proofs of **40 theorems** across six modules (`BalancedSplit.lean`, `AvoidanceTree.lean`, `Theorem3DominanceAndMITM.lean`, `AlgebraicAndReductions.lean`, `GeneralDominanceRM32.lean`, `GrassmannianCores.lean`) plus `QuotientRM.lean` for `#print axioms` checks, covering algebraic/combinatorial properties, deterministic 6-XOR/5-XOR gadget equivalence, and abstract MITM/Monien-tree correctness and finite-depth bounds (word-RAM asymptotics and the probabilistic self-reduction bridge are proved analytically in Appendix A, while Rust-to-model correspondence is audited via brute-force oracles and circuit verification). Every theorem depends only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `ofReduceBool`/`trustCompiler`; the 2D-RM32 balanced-split and $\mathbb{F}_2^3$ 5-point parallelogram kernel proofs depend only on `[propext]`).
- `verification/` contains `verify_v2_all.py` (5-tier certification across all 43 circuits: FullSignature, exhaustive wt-$\le 3$ mod-8 Möbius completeness up to $n=61$, Qiskit full-$2^n$ statevector for $n\le 18$, Qiskit/PyZX QASM gate audit, 100k random states), `analyze_tdepth_matroid.py` (Edmonds matroid partitioning on all 14 frontier records), plus standalone scripts `verify_official_vartodd_stacked.py`, `verify_stacked_qiskit_pyzx.py`, and `audit_tdepth.py`.
- `data/` stores benchmark inputs, official 16-seed `VarTODD` outputs, Protocol A/B outputs, the 14 frontier SOTA relay parity matrices and upstream reference exports (with `ATTRIBUTION.md`), and all JSON result tables backing Figures 1-4.
- `circuits/` stores standalone OpenQASM 2.0 circuits for Protocol A (`protocol_a_raw_qasm/`), Protocol B (`protocol_b_vartodd_qasm/`), the 14 frontier SOTA records (`sota_relay_14_qasm/`), plus additional reference exports.

## Re-running experiments and figures

```bash
# Incremental Grassmannian maintenance audit & exact-harvest state-machine self-test
rustc -O -D warnings src/incr_grassmannian_bench.rs -o build/incr_grassmannian_bench && ./build/incr_grassmannian_bench
rustc -O -D warnings src/relay_incr.rs -o build/relay_incr && ./build/relay_incr --self-test

# Self-tests on experimental entrypoints
rustc -O -D warnings src/relay_u128.rs -o build/relay_u128
rustc -O -D warnings src/exhaustive_1d_audit.rs -o build/exhaustive_1d_audit
rustc -O -D warnings src/twohop_1d_search.rs -o build/twohop_1d_search
rustc -O src/operator_duel.rs -o build/operator_duel && ./build/operator_duel --self-test
rustc -O src/stack_official_vartodd.rs -o build/stack_official_vartodd && ./build/stack_official_vartodd --self-test
rustc -O src/stack_sota.rs -o build/stack_sota && ./build/stack_sota --self-test

# Re-plot all 4 figures directly from data/results/*.json
python3 paper/generate_figures.py
```

## License

This repository is licensed under [Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0)](https://creativecommons.org/licenses/by-sa/4.0/) ([`LICENSE`](LICENSE)).
