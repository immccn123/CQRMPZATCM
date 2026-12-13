/-
  Top-Level Entrypoint & Axiom Audit for Coset-Quotient Reed-Muller Formalization
  Paper: "Coset-Quotient Reed-Muller Projection for Zero-Ancilla T-Count Minimization"

  Run `lake build` from `repo/formal/` to machine-verify every theorem with zero `sorry`.
-/
import QuotientRM.BalancedSplit
import QuotientRM.AvoidanceTree
import QuotientRM.Theorem3DominanceAndMITM
import QuotientRM.AlgebraicAndReductions

-- Axiom audit: confirms every core theorem uses ONLY standard Lean 4 core axioms
-- (propext, Classical.choice, Quot.sound, Lean.ofReduceBool / Lean.trustCompiler where `decide` is used)
-- and ZERO `sorryAx` or custom axioms!
#print axioms QuotientRM.lemma1_balanced_split_strict
#print axioms QuotientRM.lemma1_balanced_split_neutral
#print axioms QuotientRM.avoidTree_queryVisits_le_4
#print axioms QuotientRM.avoidTree_nodeCount_le_40
#print axioms QuotientRM.avoidTree_insertVisits_le_40
#print axioms QuotientRM.avoidTree_exact_optimal
#print axioms QuotientRM.theorem3_top5_dominance
#print axioms QuotientRM.empty_coset_rm24_lower_bound
#print axioms QuotientRM.oracle_rm24_le2_active_ge_8
#print axioms QuotientRM.oracle_rm16_le1_active_ge_8
#print axioms QuotientRM.small_k2_no_nonpos
#print axioms QuotientRM.small_k3_no_rm24
#print axioms QuotientRM.small_k_neutral_rm16_dominated
#print axioms QuotientRM.small_k4_neutral_rm24_dominated
#print axioms QuotientRM.pigeonhole_empty_pair_exists
#print axioms QuotientRM.online_query_before_insert_completeness
#print axioms QuotientRM.m22_double_negative_verified
#print axioms QuotientRM.theorem1_3d_quotient_iff
#print axioms QuotientRM.theorem2_2d_quotient_iff
#print axioms QuotientRM.theorem2_unique_2d_stabilizer
#print axioms QuotientRM.reduction_6xor_exact
#print axioms QuotientRM.reduction_5xor_exact
#print axioms QuotientRM.mobius_inversion_mod8
#print axioms QuotientRM.mobius_completeness_mod8
