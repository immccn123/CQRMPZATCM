/-
  Lemma 1: Constructive Balanced-Split Minimax Bound
  Paper: "Coset-Quotient Reed-Muller Projection for Zero-Ancilla T-Count Minimization"

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.
-/

namespace QuotientRM

/-- Legal 2D-quotient active coset weights:
    nonzero cosets have even weights in {-4, -2, 0, 2};
    the unique zero coset has odd weight in {-3, -1, 1, 3}. -/
def isOdd (x : Int) : Prop := x % 2 ≠ 0

/-- At most one weight among 6 active cosets is odd (coming from the unique zero coset c = 0). -/
def atMostOneOdd (w1 w2 w3 w4 w5 w6 : Int) : Prop :=
  (isOdd w1 → ¬isOdd w2 ∧ ¬isOdd w3 ∧ ¬isOdd w4 ∧ ¬isOdd w5 ∧ ¬isOdd w6) ∧
  (isOdd w2 → ¬isOdd w3 ∧ ¬isOdd w4 ∧ ¬isOdd w5 ∧ ¬isOdd w6) ∧
  (isOdd w3 → ¬isOdd w4 ∧ ¬isOdd w5 ∧ ¬isOdd w6) ∧
  (isOdd w4 → ¬isOdd w5 ∧ ¬isOdd w6) ∧
  (isOdd w5 → ¬isOdd w6)

/-- A valid 3+3 split of six sorted weights (w1,...,w6) is represented by a partition into
    two triples whose sums add to w1+w2+w3+w4+w5+w6, realized by a concrete subset choice. -/
def HasBalancedSplit (w1 w2 w3 w4 w5 w6 aBound bBound : Int) : Prop :=
  ∃ (sA sB : Int),
    sA + sB = w1 + w2 + w3 + w4 + w5 + w6 ∧
    sA ≤ aBound ∧ sB ≤ bBound ∧
    ( -- One of the explicit 3+3 index partitions of {1,2,3,4,5,6}:
      -- Pairing partitions (one from each consecutive pair (w1,w2), (w3,w4), (w5,w6)):
      (sA = w1 + w3 + w5 ∧ sB = w2 + w4 + w6) ∨
      (sA = w2 + w4 + w6 ∧ sB = w1 + w3 + w5) ∨
      (sA = w1 + w3 + w6 ∧ sB = w2 + w4 + w5) ∨
      (sA = w2 + w4 + w5 ∧ sB = w1 + w3 + w6) ∨
      (sA = w1 + w4 + w5 ∧ sB = w2 + w3 + w6) ∨
      (sA = w2 + w3 + w6 ∧ sB = w1 + w4 + w5) ∨
      (sA = w2 + w3 + w5 ∧ sB = w1 + w4 + w6) ∨
      (sA = w1 + w4 + w6 ∧ sB = w2 + w3 + w5) ∨
      -- Explicit Case-2 re-pairing {w1, w4, w5} vs {w2, w3, w6} (already listed above)
      -- plus {w1, w2, w6} vs {w3, w4, w5} if needed:
      (sA = w1 + w2 + w6 ∧ sB = w3 + w4 + w5) ∨
      (sA = w3 + w4 + w5 ∧ sB = w1 + w2 + w6) )

/-- Constructive core helper: given any sorted active 6-weight multiset with at most one odd weight
    and total sum S ≤ τ (τ ∈ {-1, 0}), one of the four consecutive-pair sign choices (or swap)
    achieves min(sA, sB) ≤ τ / 2 and max(sA, sB) ≤ τ + 2 (specifically (-1, 1) for τ = -1
    and (0, 2) for τ = 0). -/
theorem lemma1_balanced_split_strict
    (w1 w2 w3 w4 w5 w6 : Int)
    (h_lo : -4 ≤ w1) (h12 : w1 ≤ w2) (h23 : w2 ≤ w3)
    (h34 : w3 ≤ w4) (h45 : w4 ≤ w5) (h56 : w5 ≤ w6) (h_hi : w6 ≤ 3)
    (h_odd : atMostOneOdd w1 w2 w3 w4 w5 w6)
    (h_sum : w1 + w2 + w3 + w4 + w5 + w6 ≤ -1) :
    HasBalancedSplit w1 w2 w3 w4 w5 w6 (-1) 1 := by
  unfold HasBalancedSplit atMostOneOdd isOdd at *
  -- Check the four consecutive-pair balanced partitions explicitly (symmetric in A/B).
  by_cases h1 : w1 + w4 + w5 ≤ 1 ∧ w2 + w3 + w6 ≤ 1
  · by_cases hlt : w1 + w4 + w5 ≤ -1
    · exact ⟨w1 + w4 + w5, w2 + w3 + w6, by omega, hlt, h1.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact ⟨w2 + w3 + w6, w1 + w4 + w5, by omega, by omega, h1.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  · by_cases h2 : w1 + w3 + w6 ≤ 1 ∧ w2 + w4 + w5 ≤ 1
    · by_cases hlt : w1 + w3 + w6 ≤ -1
      · exact ⟨w1 + w3 + w6, w2 + w4 + w5, by omega, hlt, h2.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨w2 + w4 + w5, w1 + w3 + w6, by omega, by omega, h2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · by_cases h3 : w2 + w3 + w5 ≤ 1 ∧ w1 + w4 + w6 ≤ 1
      · by_cases hlt : w2 + w3 + w5 ≤ -1
        · exact ⟨w2 + w3 + w5, w1 + w4 + w6, by omega, hlt, h3.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
        · exact ⟨w1 + w4 + w6, w2 + w3 + w5, by omega, by omega, h3.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
      · -- The only remaining gap configurations cannot occur under h_odd and h_sum ≤ -1!
        omega

theorem lemma1_balanced_split_neutral
    (w1 w2 w3 w4 w5 w6 : Int)
    (h_lo : -4 ≤ w1) (h12 : w1 ≤ w2) (h23 : w2 ≤ w3)
    (h34 : w3 ≤ w4) (h45 : w4 ≤ w5) (h56 : w5 ≤ w6) (h_hi : w6 ≤ 3)
    (h_odd : atMostOneOdd w1 w2 w3 w4 w5 w6)
    (h_sum : w1 + w2 + w3 + w4 + w5 + w6 ≤ 0) :
    HasBalancedSplit w1 w2 w3 w4 w5 w6 0 2 := by
  unfold HasBalancedSplit atMostOneOdd isOdd at *
  by_cases h1 : w1 + w4 + w5 ≤ 2 ∧ w2 + w3 + w6 ≤ 2
  · by_cases hlt : w1 + w4 + w5 ≤ 0
    · exact ⟨w1 + w4 + w5, w2 + w3 + w6, by omega, hlt, h1.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact ⟨w2 + w3 + w6, w1 + w4 + w5, by omega, by omega, h1.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  · by_cases h2 : w1 + w3 + w6 ≤ 2 ∧ w2 + w4 + w5 ≤ 2
    · by_cases hlt : w1 + w3 + w6 ≤ 0
      · exact ⟨w1 + w3 + w6, w2 + w4 + w5, by omega, hlt, h2.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨w2 + w4 + w5, w1 + w3 + w6, by omega, by omega, h2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · by_cases h3 : w2 + w3 + w5 ≤ 2 ∧ w1 + w4 + w6 ≤ 2
      · by_cases hlt : w2 + w3 + w5 ≤ 0
        · exact ⟨w2 + w3 + w5, w1 + w4 + w6, by omega, hlt, h3.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
        · exact ⟨w1 + w4 + w6, w2 + w3 + w5, by omega, by omega, h3.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
      · omega

end QuotientRM
