/-
  Top-Level Entrypoint & Axiom Audit for Coset-Quotient Reed-Muller Formalization
  Paper: "Coset-Quotient Reed-Muller Projection for Zero-Ancilla T-Count Minimization"

  Run `lake build` from `repo/formal/` to machine-verify every theorem with zero `sorry`.
-/
import QuotientRM.BalancedSplit
import QuotientRM.AvoidanceTree
import QuotientRM.Theorem3DominanceAndMITM
import QuotientRM.AlgebraicAndReductions
import QuotientRM.GeneralDominanceRM32
import QuotientRM.GrassmannianCores

-- Axiom audit: confirms every core theorem uses ONLY standard Lean 4 core axioms
-- (propext, Classical.choice, Quot.sound) and ZERO `sorryAx`, `ofReduceBool`, or custom axioms!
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
#print axioms QuotientRM.Ext.generalized_top_2r_minus_1_dominance
#print axioms QuotientRM.Ext.top5_dominance_from_general
#print axioms QuotientRM.Ext.top7_dominance_from_general
#print axioms QuotientRM.Ext.rm32_balanced_split_strict
#print axioms QuotientRM.Ext.rm32_balanced_split_uphill
#print axioms QuotientRM.Ext.AvoidTree4.query_sound
#print axioms QuotientRM.Ext.AvoidTree4.querySteps_le
#print axioms QuotientRM.Ext.AvoidTree4.depth4_bounds
#print axioms QuotientRM.Grassmannian.even_multicoset_imp_iff_4cube
#print axioms QuotientRM.Grassmannian.all14Planes_are_parallelograms
#print axioms QuotientRM.Grassmannian.five_points_f2_cube_contains_parallelogram
#print axioms QuotientRM.Grassmannian.unique_core_rigidity_cost
#print axioms QuotientRM.Grassmannian.d3_strict_completeness_filter
#print axioms QuotientRM.Grassmannian.general_2r_diff_degree_lower_bound
#print axioms QuotientRM.Grassmannian.rm24_diff_degree_adjacency_bounds
#print axioms QuotientRM.Grassmannian.rm32_diff_degree_min_max
