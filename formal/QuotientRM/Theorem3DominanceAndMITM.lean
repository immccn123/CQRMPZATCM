/-
  Theorem 3(1) & Theorem 3(3):
    - Top-5 Exact Dominance Reduction for Empty-Coset RM24 Candidates (k ≥ 5)
    - Small-Support Boundary Analysis & Neutral Dominance (k ≤ 4, incl. pigeonhole 2^{n-3} > 4)
    - Threshold-Exhaustive Oracle Lower Bounds (≤ 2 active RM24 ≥ +8, ≤ 1 active RM16 ≥ +8)
    - Exact Soundness, Completeness, and Online Query-Before-Insert Theorem for Case (0,0) MITM
    - Concrete Machine-Checked Verification of the n=7, m=22 Double-Negative Instance (Δm = -12)

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.
-/
import QuotientRM.BalancedSplit
import QuotientRM.AvoidanceTree

namespace QuotientRM

/-! ### 2D-Quotient Weight Model over V = F_2^d (`BitVec d`) -/

/-- Coset weight function from occupancy h : BitVec d → Nat (with h(0) ≤ 3, h(c) ≤ 4). -/
def cosetWeight {d : Nat} (h : BitVec d → Nat) (c : BitVec d) : Int :=
  if c = 0#d then 3 - 2 * (h 0#d : Int) else 4 - 2 * (h c : Int)

/-- Valid 2D coset occupancy: every nonzero 4-point coset holds ≤ 4 points;
    the punctured zero coset (excluding 0 ∈ F_2^n) holds ≤ 3 points. -/
def ValidOcc {d : Nat} (h : BitVec d → Nat) : Prop :=
  h 0#d ≤ 3 ∧ ∀ c, c ≠ 0#d → h c ≤ 4

theorem cosetWeight_bounds {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h) (c : BitVec d) :
    -4 ≤ cosetWeight h c ∧ cosetWeight h c ≤ 4 := by
  unfold cosetWeight
  split
  · have := hv.1; omega
  · next hne => have := hv.2 c hne; omega

theorem cosetWeight_zero_bounds {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h) :
    -3 ≤ cosetWeight h 0#d ∧ cosetWeight h 0#d ≤ 3 ∧ isOdd (cosetWeight h 0#d) := by
  unfold cosetWeight isOdd
  have := hv.1
  simp only [↓reduceIte]
  omega

theorem cosetWeight_nonzero_even {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    {c : BitVec d} (hne : c ≠ 0#d) :
    -4 ≤ cosetWeight h c ∧ cosetWeight h c ≤ 4 ∧ ¬isOdd (cosetWeight h c) := by
  unfold cosetWeight isOdd
  have := hv.2 c hne
  simp only [hne, ↓reduceIte]
  omega

theorem cosetWeight_empty {d : Nat} {h : BitVec d → Nat} {c : BitVec d}
    (hne : c ≠ 0#d) (hemp : h c = 0) : cosetWeight h c = 4 := by
  unfold cosetWeight
  simp only [hne, ↓reduceIte, hemp]
  omega

theorem cosetWeight_active_lt_4 {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    {c : BitVec d} (hact : c = 0#d ∨ h c ≥ 1) : cosetWeight h c ≤ 3 := by
  unfold cosetWeight
  rcases hact with rfl | hpos
  · simp; have := hv.1; omega
  · split
    · have := hv.1; omega
    · omega

/-! ### Arbitrary-Width BitVec XOR Algebra -/

theorem bv_xor_eq_zero_iff {d : Nat} (a b : BitVec d) : a ^^^ b = 0#d ↔ a = b := by
  constructor
  · intro h
    ext i hi
    have hbit := congrArg (fun v : BitVec d => v[i]) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit
    cases ha : a[i] <;> cases hb : b[i] <;> simp_all
  · rintro rfl; exact BitVec.xor_self

theorem bv_xor_right_cancel {d : Nat} (a b : BitVec d) : (a ^^^ b) ^^^ b = a := by
  ext i hi
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

theorem bv_xor_left_cancel {d : Nat} (a b : BitVec d) : a ^^^ (a ^^^ b) = b := by
  ext i hi
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

theorem bv_xor5_eq_1 {d : Nat} {c1 c2 c3 c4 c5 : BitVec d}
    (h : c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5 = c1) : c2 ^^^ c3 ^^^ c4 ^^^ c5 = 0#d := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit ⊢
  cases h1 : c1[i] <;> cases h2 : c2[i] <;> cases h3 : c3[i] <;> cases h4 : c4[i] <;> cases h5 : c5[i] <;> simp_all

theorem bv_xor5_eq_2 {d : Nat} {c1 c2 c3 c4 c5 : BitVec d}
    (h : c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5 = c2) : c1 ^^^ c3 ^^^ c4 ^^^ c5 = 0#d := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit ⊢
  cases h1 : c1[i] <;> cases h2 : c2[i] <;> cases h3 : c3[i] <;> cases h4 : c4[i] <;> cases h5 : c5[i] <;> simp_all

theorem bv_xor5_eq_3 {d : Nat} {c1 c2 c3 c4 c5 : BitVec d}
    (h : c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5 = c3) : c1 ^^^ c2 ^^^ c4 ^^^ c5 = 0#d := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit ⊢
  cases h1 : c1[i] <;> cases h2 : c2[i] <;> cases h3 : c3[i] <;> cases h4 : c4[i] <;> cases h5 : c5[i] <;> simp_all

theorem bv_xor5_eq_4 {d : Nat} {c1 c2 c3 c4 c5 : BitVec d}
    (h : c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5 = c4) : c1 ^^^ c2 ^^^ c3 ^^^ c5 = 0#d := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit ⊢
  cases h1 : c1[i] <;> cases h2 : c2[i] <;> cases h3 : c3[i] <;> cases h4 : c4[i] <;> cases h5 : c5[i] <;> simp_all

theorem bv_xor5_eq_5 {d : Nat} {c1 c2 c3 c4 c5 : BitVec d}
    (h : c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5 = c5) : c1 ^^^ c2 ^^^ c3 ^^^ c4 = 0#d := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit ⊢
  cases h1 : c1[i] <;> cases h2 : c2[i] <;> cases h3 : c3[i] <;> cases h4 : c4[i] <;> cases h5 : c5[i] <;> simp_all

theorem bv_xor3_eq_a {d : Nat} {a b c : BitVec d} (h : a ^^^ b ^^^ c = a) : b = c := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor] at hbit
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> simp_all

theorem bv_xor3_eq_b {d : Nat} {a b c : BitVec d} (h : a ^^^ b ^^^ c = b) : a = c := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor] at hbit
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> simp_all

theorem bv_xor3_eq_c {d : Nat} {a b c : BitVec d} (h : a ^^^ b ^^^ c = c) : a = b := by
  ext i hi
  have hbit := congrArg (fun v : BitVec d => v[i]) h
  simp only [BitVec.getElem_xor] at hbit
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> simp_all

/-- Valid 4-coset RM16 move in V = F_2^d: 4 distinct cosets with XOR sum 0. -/
def ValidRM16 {d : Nat} (a b c e : BitVec d) : Prop :=
  [a, b, c, e].Nodup ∧ (a ^^^ b ^^^ c ^^^ e = 0#d)

/-- Valid 6-coset RM24 move in V = F_2^d: 6 distinct cosets with XOR sum 0. -/
def ValidRM24 {d : Nat} (x1 x2 x3 x4 x5 x6 : BitVec d) : Prop :=
  [x1, x2, x3, x4, x5, x6].Nodup ∧ (x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6 = 0#d)

/-! ### Theorem 3(1) Part A: Main Regime (k ≥ 5) Unconditional Top-5 Dominance -/

def cost4 {d : Nat} (h : BitVec d → Nat) (a b c e : BitVec d) : Int :=
  cosetWeight h a + cosetWeight h b + cosetWeight h c + cosetWeight h e

def cost6 {d : Nat} (h : BitVec d → Nat) (x1 x2 x3 x4 x5 x6 : BitVec d) : Int :=
  cosetWeight h x1 + cosetWeight h x2 + cosetWeight h x3 +
  cosetWeight h x4 + cosetWeight h x5 + cosetWeight h x6

/-- Theorem 3(1) Main Regime (k ≥ 5):
    Given 5 distinct active cosets c1,...,c5, we ALWAYS produce a single valid codeword
    in RM16 ∪ RM24 of cost ≤ w(c1)+...+w(c5)+4 (unconditionally dominating all empty-coset RM24 moves). -/
theorem theorem3_top5_dominance {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (c1 c2 c3 c4 c5 : BitVec d) (hNd : [c1, c2, c3, c4, c5].Nodup) :
    (∃ a b c e, ValidRM16 a b c e ∧
        cost4 h a b c e ≤ cosetWeight h c1 + cosetWeight h c2 + cosetWeight h c3 +
                          cosetWeight h c4 + cosetWeight h c5 + 4) ∨
    (∃ x1 x2 x3 x4 x5 x6, ValidRM24 x1 x2 x3 x4 x5 x6 ∧
        cost6 h x1 x2 x3 x4 x5 x6 ≤ cosetWeight h c1 + cosetWeight h c2 + cosetWeight h c3 +
                                    cosetWeight h c4 + cosetWeight h c5 + 4) := by
  let e := c1 ^^^ c2 ^^^ c3 ^^^ c4 ^^^ c5
  have hb1 := (cosetWeight_bounds hv c1).1
  have hb2 := (cosetWeight_bounds hv c2).1
  have hb3 := (cosetWeight_bounds hv c3).1
  have hb4 := (cosetWeight_bounds hv c4).1
  have hb5 := (cosetWeight_bounds hv c5).1
  have hbe := (cosetWeight_bounds hv e).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
  rcases hNd with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
  by_cases he1 : e = c1
  · left; refine ⟨c2, c3, c4, c5, ⟨?_, bv_xor5_eq_1 he1⟩, by unfold cost4; omega⟩
    simp [List.nodup_cons, h23, h24, h25, h34, h35, h45]
  · by_cases he2 : e = c2
    · left; refine ⟨c1, c3, c4, c5, ⟨?_, bv_xor5_eq_2 he2⟩, by unfold cost4; omega⟩
      simp [List.nodup_cons, h13, h14, h15, h34, h35, h45]
    · by_cases he3 : e = c3
      · left; refine ⟨c1, c2, c4, c5, ⟨?_, bv_xor5_eq_3 he3⟩, by unfold cost4; omega⟩
        simp [List.nodup_cons, h12, h14, h15, h24, h25, h45]
      · by_cases he4 : e = c4
        · left; refine ⟨c1, c2, c3, c5, ⟨?_, bv_xor5_eq_4 he4⟩, by unfold cost4; omega⟩
          simp [List.nodup_cons, h12, h13, h15, h23, h25, h35]
        · by_cases he5 : e = c5
          · left; refine ⟨c1, c2, c3, c4, ⟨?_, bv_xor5_eq_5 he5⟩, by unfold cost4; omega⟩
            simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]
          · right
            refine ⟨c1, c2, c3, c4, c5, e, ⟨?_, ?_⟩, by unfold cost6; omega⟩
            · simp [List.nodup_cons, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
                Ne.symm he1, Ne.symm he2, Ne.symm he3, Ne.symm he4, Ne.symm he5]
            · show e ^^^ e = 0#d; exact BitVec.xor_self

/-- Lower bound for ANY empty-coset RM24 move:
    if a 6-coset move uses ≥ 1 empty coset (weight 4) and its remaining 5 weights are bounded
    below by the 5 smallest active weights w1 ≤ w2 ≤ w3 ≤ w4 ≤ w5 ≤ 3, cost ≥ w1+...+w5+4. -/
theorem empty_coset_rm24_lower_bound
    (w1 w2 w3 w4 w5 : Int) (_hw : w1 ≤ w2 ∧ w2 ≤ w3 ∧ w3 ≤ w4 ∧ w4 ≤ w5 ∧ w5 ≤ 3)
    (a1 a2 a3 a4 a5 a6 : Int) (h_empty : a6 = 4)
    (h1 : w1 ≤ a1) (h2 : w2 ≤ a2) (h3 : w3 ≤ a3) (h4 : w4 ≤ a4) (h5 : w5 ≤ a5) :
    w1 + w2 + w3 + w4 + w5 + 4 ≤ a1 + a2 + a3 + a4 + a5 + a6 := by
  omega

/-! ### Theorem 3(1) Part B: Small-Support Boundary (k ≤ 4) & Threshold-Exhaustive Oracle Bounds -/

/-- Oracle Bound 1: Any RM24 move using ≤ 2 active cosets has cost ≥ 2(-4) + 4(4) = +8 > 0. -/
theorem oracle_rm24_le2_active_ge_8 {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a1 a2 e1 e2 e3 e4 : BitVec d)
    (he1 : e1 ≠ 0#d ∧ h e1 = 0) (he2 : e2 ≠ 0#d ∧ h e2 = 0)
    (he3 : e3 ≠ 0#d ∧ h e3 = 0) (he4 : e4 ≠ 0#d ∧ h e4 = 0) :
    cost6 h a1 a2 e1 e2 e3 e4 ≥ 8 := by
  unfold cost6
  have ha1 := (cosetWeight_bounds hv a1).1
  have ha2 := (cosetWeight_bounds hv a2).1
  rw [cosetWeight_empty he1.1 he1.2, cosetWeight_empty he2.1 he2.2,
      cosetWeight_empty he3.1 he3.2, cosetWeight_empty he4.1 he4.2]
  omega

/-- Oracle Bound 2: Any RM16 move using ≤ 1 active coset has cost ≥ -4 + 3(4) = +8 > 0. -/
theorem oracle_rm16_le1_active_ge_8 {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a1 e1 e2 e3 : BitVec d)
    (he1 : e1 ≠ 0#d ∧ h e1 = 0) (he2 : e2 ≠ 0#d ∧ h e2 = 0) (he3 : e3 ≠ 0#d ∧ h e3 = 0) :
    cost4 h a1 e1 e2 e3 ≥ 8 := by
  unfold cost4
  have ha1 := (cosetWeight_bounds hv a1).1
  rw [cosetWeight_empty he1.1 he1.2, cosetWeight_empty he2.1 he2.2, cosetWeight_empty he3.1 he3.2]
  omega

/-- Small-support k ≤ 2: Since 0 ∈ A has w(0) ≥ -3, any RM16 has cost ≥ +1 and any RM24 ≥ +9. -/
theorem small_k2_no_nonpos {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a : BitVec d) (e1 e2 e3 e4 : BitVec d)
    (he1 : e1 ≠ 0#d ∧ h e1 = 0) (he2 : e2 ≠ 0#d ∧ h e2 = 0)
    (he3 : e3 ≠ 0#d ∧ h e3 = 0) (he4 : e4 ≠ 0#d ∧ h e4 = 0) :
    cost4 h 0#d a e1 e2 ≥ 1 ∧ cost6 h 0#d a e1 e2 e3 e4 ≥ 9 := by
  have h0 := (cosetWeight_zero_bounds hv).1
  have ha := (cosetWeight_bounds hv a).1
  unfold cost4 cost6
  rw [cosetWeight_empty he1.1 he1.2, cosetWeight_empty he2.1 he2.2,
      cosetWeight_empty he3.1 he3.2, cosetWeight_empty he4.1 he4.2]
  omega

/-- Small-support k = 3: No RM24 move achieves Δm ≤ 0 (cost ≥ -3 - 4 - 4 + 12 = +1 > 0). -/
theorem small_k3_no_rm24 {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a b e1 e2 e3 : BitVec d)
    (he1 : e1 ≠ 0#d ∧ h e1 = 0) (he2 : e2 ≠ 0#d ∧ h e2 = 0) (he3 : e3 ≠ 0#d ∧ h e3 = 0) :
    cost6 h 0#d a b e1 e2 e3 ≥ 1 := by
  have h0 := (cosetWeight_zero_bounds hv).1
  have ha := (cosetWeight_bounds hv a).1
  have hb := (cosetWeight_bounds hv b).1
  unfold cost6
  rw [cosetWeight_empty he1.1 he1.2, cosetWeight_empty he2.1 he2.2, cosetWeight_empty he3.1 he3.2]
  omega

/-- Small-support neutral dominance (1):
    2-active+2-empty neutral RM16 (w(a)=w(b)=-4) is strictly dominated by {0, a, b, a^b} (≤ -1). -/
theorem small_k_neutral_rm16_dominated {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a b : BitVec d) (ha0 : a ≠ 0#d) (hb0 : b ≠ 0#d) (hab : a ≠ b)
    (hwa : cosetWeight h a = -4) (hwb : cosetWeight h b = -4) :
    ValidRM16 0#d a b (a ^^^ b) ∧ cost4 h 0#d a b (a ^^^ b) ≤ -1 := by
  have h0_hi := (cosetWeight_zero_bounds hv).2.1
  have he_hi := (cosetWeight_bounds hv (a ^^^ b)).2
  have hne_0 : a ^^^ b ≠ 0#d := fun h0 => hab ((bv_xor_eq_zero_iff a b).mp h0)
  have hne_a : a ^^^ b ≠ a := fun h => hb0 (by
    have := congrArg (fun z => a ^^^ z) h
    rw [bv_xor_left_cancel, BitVec.xor_self] at this; exact this)
  have hne_b : a ^^^ b ≠ b := fun h => ha0 (by
    have := congrArg (fun z => z ^^^ b) h
    rw [bv_xor_right_cancel, BitVec.xor_self] at this; exact this)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [List.nodup_cons, Ne.symm ha0, Ne.symm hb0, Ne.symm hne_0, hab, Ne.symm hne_a, Ne.symm hne_b]
  · simp only [BitVec.zero_xor]; exact BitVec.xor_self
  · unfold cost4; omega

/-- Small-support neutral dominance (2):
    3-active+3-empty neutral RM24 (w(a)=w(b)=w(c)=-4) is strictly dominated by an RM16 move (≤ -8). -/
theorem small_k4_neutral_rm24_dominated {d : Nat} {h : BitVec d → Nat} (hv : ValidOcc h)
    (a b c : BitVec d) (ha0 : a ≠ 0#d) (hb0 : b ≠ 0#d) (hc0 : c ≠ 0#d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : cosetWeight h a = -4) (hwb : cosetWeight h b = -4) (hwc : cosetWeight h c = -4) :
    ∃ x1 x2 x3 x4, ValidRM16 x1 x2 x3 x4 ∧ cost4 h x1 x2 x3 x4 ≤ -8 := by
  have h0_hi := (cosetWeight_zero_bounds hv).2.1
  by_cases hsum : a ^^^ b ^^^ c = 0#d
  · refine ⟨0#d, a, b, c, ⟨?_, ?_⟩, ?_⟩
    · simp [List.nodup_cons, ha0.symm, hb0.symm, hc0.symm, hab, hac, hbc]
    · simpa [BitVec.zero_xor] using hsum
    · unfold cost4; omega
  · let e := a ^^^ b ^^^ c
    have he_hi := (cosetWeight_bounds hv e).2
    have hea : e ≠ a := fun h => hbc (bv_xor3_eq_a h)
    have heb : e ≠ b := fun h => hac (bv_xor3_eq_b h)
    have hec : e ≠ c := fun h => hab (bv_xor3_eq_c h)
    refine ⟨a, b, c, e, ⟨?_, ?_⟩, ?_⟩
    · simp [List.nodup_cons, hab, hac, hbc, Ne.symm hea, Ne.symm heb, Ne.symm hec]
    · show e ^^^ e = 0#d; exact BitVec.xor_self
    · unfold cost4; omega

/-- Pigeonhole Empty-Pair Existence for n ≥ 6 (d = n - 2 ≥ 4):
    For any nonzero t ∈ F_2^d and any ≤ 4-element forbidden set A, there exists a disjoint empty
    pair {e1, e2} with e1, e2 ∉ A, e1 ≠ e2, and e1 ^^^ e2 = t (2^{n-3} ≥ 8 > 4 disjoint pairs). -/
theorem pigeonhole_empty_pair_exists {d : Nat} (hd : d ≥ 4)
    (t : BitVec d) (ht : t ≠ 0#d) (A : List (BitVec d)) (hA : A.length ≤ 4) :
    ∃ e1 e2 : BitVec d, e1 ∉ A ∧ e2 ∉ A ∧ e1 ≠ e2 ∧ e1 ^^^ e2 = t := by
  let F : List (BitVec d) := A ++ A.map (· ^^^ t)
  have hF : F.length ≤ 8 := by simp [F]; omega
  let cands : List (BitVec d) := (List.range 9).map (BitVec.ofNat d)
  have hCandsLen : cands.length = 9 := by simp [cands]
  have hCandsNd : cands.Nodup := by
    have hInj : ∀ i j, i < 9 → j < 9 → BitVec.ofNat d i = BitVec.ofNat d j → i = j := by
      intro i j hi hj heq
      have h2d : 9 ≤ 2 ^ d := by
        have h16 : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
        omega
      have hv := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact hv
    rw [List.nodup_iff_pairwise_ne]
    simp only [cands, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hlt heq
    rw [List.mem_range] at ha hb
    have := hInj a b ha hb heq
    omega
  have sub_len_le : ∀ (L M : List (BitVec d)), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro _ _ _; simp
    | cons a as ih =>
        intro M hnd hsub
        rw [List.nodup_cons] at hnd
        have ha : a ∈ M := hsub a List.mem_cons_self
        have hlen_erase : (M.erase a).length + 1 = M.length := by
          have h1 := List.length_erase_of_mem ha
          have h2 : M.length ≥ 1 := List.length_pos_of_mem ha
          omega
        have hsub' : ∀ x ∈ as, x ∈ M.erase a := by
          intro x hx
          have hne : x ≠ a := by intro heq; subst heq; exact hnd.1 hx
          exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
        have := ih (M.erase a) hnd.2 hsub'
        simp only [List.length_cons]
        omega
  have hEx : ∃ e1 ∈ cands, e1 ∉ F := by
    by_cases hAll : ∀ e1 ∈ cands, e1 ∈ F
    · have := sub_len_le cands F hCandsNd hAll
      omega
    · cases hFind : cands.find? (fun x => decide (x ∉ F)) with
      | none =>
          exfalso; apply hAll; intro x hx
          have hfalse := List.find?_eq_none.mp hFind x hx
          simpa using hfalse
      | some e1 =>
          have hmem := List.mem_of_find?_eq_some hFind
          have hpred := List.find?_some hFind
          exact ⟨e1, hmem, by simpa using hpred⟩
  rcases hEx with ⟨e1, _, he1_notF⟩
  have he1_notA : e1 ∉ A := fun h => he1_notF (List.mem_append_left _ h)
  have he2_notA : e1 ^^^ t ∉ A := by
    intro h
    apply he1_notF
    apply List.mem_append_right
    rw [List.mem_map]
    exact ⟨e1 ^^^ t, h, bv_xor_right_cancel e1 t⟩
  refine ⟨e1, e1 ^^^ t, he1_notA, he2_notA, ?_, bv_xor_left_cancel e1 t⟩
  intro heq
  apply ht
  have := congrArg (fun z => e1 ^^^ z) heq
  rw [BitVec.xor_self, bv_xor_left_cancel] at this
  exact this.symm

/-! ### Theorem 3(3): Online Query-Before-Insert Completeness & Optimality -/

/-- Online query-before-insert completeness:
    for ANY two disjoint triples `a`, `b` in a weight-ordered Phase-1 stream `ts`
    (including double-negative pairs where both have negative weight!), the later triple `b`
    queries the Avoidance Tree built from the prefix containing `a` and receives a disjoint
    representative `r` with `w(r) ≤ w(a)`, hence `w(r) + w(b) ≤ w(a) + w(b)`! -/
theorem online_query_before_insert_completeness [DecidableEq α] (w : Triple α → Int)
    (ts : List (Triple α)) (hSorted : List.Pairwise (fun a b => w a ≤ w b) ts)
    (pref mid suff : List (Triple α)) (a b : Triple α)
    (hSplit : ts = pref ++ [a] ++ mid ++ [b] ++ suff)
    (hDisj : a.disjoint b) :
    let earlierBucket := AvoidTree.buildStream (pref ++ [a] ++ mid)
    ∃ r, earlierBucket.query b = some r ∧
         r ∈ (pref ++ [a] ++ mid) ∧ r.disjoint b ∧ w r + w b ≤ w a + w b := by
  have hPrefSorted : List.Pairwise (fun x y => w x ≤ w y) (pref ++ [a] ++ mid) := by
    have hEq : ts = (pref ++ [a] ++ mid) ++ ([b] ++ suff) := by simp [hSplit, List.append_assoc]
    rw [hEq] at hSorted
    exact (List.pairwise_append.mp hSorted).1
  have hQ := avoidTree_exact_optimal w (pref ++ [a] ++ mid) hPrefSorted b
  have haMem : a ∈ pref ++ [a] ++ mid := by simp
  cases hRes : (AvoidTree.buildStream (pref ++ [a] ++ mid)).query b with
  | none =>
      rw [hRes] at hQ
      exact False.elim (hQ a haMem hDisj)
  | some r =>
      rw [hRes] at hQ
      rcases hQ with ⟨hrMem, hrDisj, hrMin⟩
      have hle := hrMin a haMem hDisj
      exact ⟨r, hRes, hrMem, hrDisj, by omega⟩

/-- Concrete Machine-Checked Verification of the Reviewer's n=7, m=22 Double-Negative Instance:
    V = F_2^5; h(1)=h(2)=h(3)=h(4)=h(8)=h(12)=3 (w=-2); h(16)=4 (w=-4); h(0)=0 (w=+3).
    Directly kernel-checked:
      (1) ValidOcc holds;
      (2) {1, 2, 3, 4, 8, 12} is a valid RM24 codeword with cost -12;
      (3) Online query-before-insert on the bucket containing {1, 2, 3} returns {1, 2, 3} on
          query {4, 8, 12}, giving exact cost -12 (strictly beating Top-5's -8)! -/
def m22_occ (c : BitVec 5) : Nat :=
  if c = 1#5 ∨ c = 2#5 ∨ c = 3#5 ∨ c = 4#5 ∨ c = 8#5 ∨ c = 12#5 then 3
  else if c = 16#5 then 4
  else 0

theorem m22_double_negative_verified :
    ValidOcc m22_occ ∧
    ValidRM24 1#5 2#5 3#5 4#5 8#5 12#5 ∧
    cost6 m22_occ 1#5 2#5 3#5 4#5 8#5 12#5 = -12 ∧
    (AvoidTree.buildStream [⟨1#5, 2#5, 3#5⟩]).query ⟨4#5, 8#5, 12#5⟩ = some ⟨1#5, 2#5, 3#5⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · decide
    · intro c _
      unfold m22_occ
      split
      · omega
      · split <;> omega
  · unfold ValidRM24; decide
  · decide
  · decide

end QuotientRM
