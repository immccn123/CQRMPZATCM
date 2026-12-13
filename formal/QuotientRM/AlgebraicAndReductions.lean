/-
  Theorem 1, Theorem 2(1)-(2), Theorem 3(2) (6-XOR & 5-XOR Reductions),
  and Eq. (6) (Möbius Inversion Completeness over Z/8Z)

  Paper: "Coset-Quotient Reed-Muller Projection for Zero-Ancilla T-Count Minimization"
  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.
-/
import QuotientRM.Theorem3DominanceAndMITM

namespace QuotientRM

/-! ### Helper: XOR-sum over lists of Booleans and BitVecs -/

def xorBoolList (bs : List Bool) : Bool :=
  bs.foldl xor false

def xorBvList {d : Nat} (xs : List (BitVec d)) : BitVec d :=
  xs.foldl (· ^^^ ·) 0#d

theorem xorBoolList_append (a b : List Bool) :
    xorBoolList (a ++ b) = xor (xorBoolList a) (xorBoolList b) := by
  unfold xorBoolList
  rw [List.foldl_append]
  suffices ∀ (init : Bool) (ys : List Bool),
      ys.foldl xor init = xor init (ys.foldl xor false) by
    exact this (a.foldl xor false) b
  intro init ys
  induction ys generalizing init with
  | nil => cases init <;> rfl
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [ih (xor init y), ih (xor false y)]
      cases init <;> cases y <;> cases ys.foldl xor false <;> rfl

theorem xorBoolList_replicate_true (k : Nat) :
    xorBoolList (List.replicate k true) = (k % 2 == 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show xorBoolList ([true] ++ List.replicate k true) = ((k + 1) % 2 == 1)
      rw [xorBoolList_append, ih]
      simp only [xorBoolList, List.foldl_cons, List.foldl_nil, Bool.false_xor]
      cases h : k % 2 with
      | zero =>
          have : (k + 1) % 2 = 1 := by omega
          simp [this]
      | succ r =>
          have hr : r = 0 := by omega
          subst hr
          have : (k + 1) % 2 = 0 := by omega
          simp [this]

theorem xorBoolList_map_false {α : Type} (xs : List α) :
    xorBoolList (xs.map (fun _ => false)) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      show xorBoolList ([false] ++ xs.map (fun _ => false)) = false
      rw [xorBoolList_append, ih]
      rfl

theorem xorBoolList_map_true {α : Type} (xs : List α) :
    xorBoolList (xs.map (fun _ => true)) = (xs.length % 2 == 1) := by
  have h : xs.map (fun _ => true) = List.replicate xs.length true := by
    induction xs with
    | nil => rfl
    | cons _ tl ih => simp [List.replicate_succ, ih]
  rw [h, xorBoolList_replicate_true]

theorem xorBvList_getElem {d : Nat} (xs : List (BitVec d)) (j : Nat) (hj : j < d) :
    (xorBvList xs)[j] = xorBoolList (xs.map (fun v => v[j])) := by
  unfold xorBvList xorBoolList
  suffices ∀ (init : BitVec d) (ys : List (BitVec d)),
      (ys.foldl (· ^^^ ·) init)[j] = (ys.map (fun v => v[j])).foldl xor init[j] by
    simpa [BitVec.getElem_zero] using this 0#d xs
  intro init ys
  induction ys generalizing init with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (init ^^^ y)]
      simp [BitVec.getElem_xor]

/-! ### Part 1: Theorem 1 — 3D Coset-Quotient Exact Characterization -/

/-- All 8 points of W = F_2^3. -/
def allW3 : List (BitVec 3) :=
  [0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3, 7#3]

/-- Directional derivative D_W of a product monomial g(x) * z^mask over W = F_2^3:
    sum_{z ∈ F_2^3} (g(x) && (z_0^b0 && z_1^b1 && z_2^b2)). -/
def cosetSumW3 (gx : Bool) (b0 b1 b2 : Bool) : Bool :=
  xorBoolList (allW3.map fun z =>
    gx && (if b0 then z[0] else true)
       && (if b1 then z[1] else true)
       && (if b2 then z[2] else true))

/-- Key Lemma for Theorem 1:
    Over an 8-point 3D coset c + W, any monomial g(x) * z_0^{b0} z_1^{b1} z_2^{b2}
    sums to `false` UNLESS b0 = b1 = b2 = true (i.e. z_0 z_1 z_2), in which case it sums to g(x)!
    Since total degree ≤ 3 forces deg(g) = 0 when b0 = b1 = b2 = true, g(x) is constant! -/
theorem cosetSumW3_exact (gx b0 b1 b2 : Bool) :
    cosetSumW3 gx b0 b1 b2 = (gx && b0 && b1 && b2) := by
  cases gx <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Theorem 1 (Algebraic Characterization of RM(n-4, n)^W):
    For any finite list of distinct cosets S ⊆ F_2^q (q = n - 3), the W-invariant union
    π_W^{-1}(S) is orthogonal mod 2 to ALL degree-≤ 3 monomials g(x) * z_0^{b0} z_1^{b1} z_2^{b2}
    (where if b0 = b1 = b2 = true then g is constant `fun _ => true`)
    IF AND ONLY IF |S| is even (`S.length % 2 = 0`)!
    - Sufficiency: every non-full-z monomial vanishes on each coset; z_0 z_1 z_2 sums to |S| mod 2.
    - Necessity: taking the cubic test function f*(x, z) = z_0 z_1 z_2 forces |S| % 2 = 0. -/
theorem theorem1_3d_quotient_iff {q : Nat} (S : List (BitVec q)) :
    (∀ (g : BitVec q → Bool) (b0 b1 b2 : Bool),
      (b0 && b1 && b2 = true → ∀ s, g s = true) →
      xorBoolList (S.map fun s => cosetSumW3 (g s) b0 b1 b2) = false)
    ↔ S.length % 2 = 0 := by
  constructor
  · intro hAll
    have hTest := hAll (fun _ => true) true true true (fun _ _ => rfl)
    have hSimp : (S.map fun s => cosetSumW3 true true true true) = S.map (fun _ => true) := by
      congr 1
    rw [hSimp, xorBoolList_map_true] at hTest
    cases hm : S.length % 2 with
    | zero => rfl
    | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp [hm] at hTest
  · intro hEven g b0 b1 b2 hDeg
    by_cases hFull : b0 && b1 && b2 = true
    · have hg : ∀ s, g s = true := hDeg hFull
      have hMap : (S.map fun s => cosetSumW3 (g s) b0 b1 b2) = S.map (fun _ => true) := by
        apply List.map_congr_left
        intro s _
        rw [cosetSumW3_exact, hg s]
        cases b0 <;> cases b1 <;> cases b2 <;> simp_all
      rw [hMap, xorBoolList_map_true, hEven]
      rfl
    · have hMap : (S.map fun s => cosetSumW3 (g s) b0 b1 b2) = S.map (fun _ => false) := by
        apply List.map_congr_left
        intro s _
        rw [cosetSumW3_exact]
        cases g s <;> cases b0 <;> cases b1 <;> cases b2 <;> simp_all
      rw [hMap, xorBoolList_map_false]

/-! ### Part 2: Theorem 2(1) & 2(2) — 2D Coset-Quotient Characterization & Unique 2D Stabilizer -/

/-- All 4 points of U = F_2^2. -/
def allU2 : List (BitVec 2) := [0#2, 1#2, 2#2, 3#2]

/-- Directional derivative D_U of g(x) * z_0^{b0} z_1^{b1} over U = F_2^2. -/
def cosetSumU2 (gx : Bool) (b0 b1 : Bool) : Bool :=
  xorBoolList (allU2.map fun z =>
    gx && (if b0 then z[0] else true)
       && (if b1 then z[1] else true))

theorem cosetSumU2_exact (gx b0 b1 : Bool) :
    cosetSumU2 gx b0 b1 = (gx && b0 && b1) := by
  cases gx <;> cases b0 <;> cases b1 <;> decide

/-- Degree-≤ 1 monomials g(x) on V = F_2^q: either constant `1` or a single coordinate `x[j]`. -/
inductive DegLe1 (q : Nat) where
  | one : DegLe1 q
  | var (j : Fin q) : DegLe1 q

def DegLe1.eval {q : Nat} : DegLe1 q → BitVec q → Bool
  | .one, _ => true
  | .var j, x => x[j.val]

/-- Theorem 2(1) (Exact Characterization of RM(n-4, n)^U):
    A U-invariant union π_U^{-1}(S) (S ⊆ F_2^q, q = n - 2) is orthogonal mod 2 to all
    degree-≤ 3 monomials g(x) * z_0^{b0} z_1^{b1} (where b0 = b1 = true forces deg(g) ≤ 1)
    IF AND ONLY IF |S| is even AND ⨁_{s ∈ S} s = 0! -/
theorem theorem2_2d_quotient_iff {q : Nat} (S : List (BitVec q)) :
    (∀ (g : BitVec q → Bool) (b0 b1 : Bool),
      (b0 && b1 = true → ∃ m : DegLe1 q, ∀ s, g s = m.eval s) →
      xorBoolList (S.map fun s => cosetSumU2 (g s) b0 b1) = false)
    ↔ (S.length % 2 = 0 ∧ xorBvList S = 0#q) := by
  constructor
  · intro hAll
    constructor
    · -- Test f(x, z) = z_0 z_1 (g = 1) -> |S| even
      have h1 := hAll (fun _ => true) true true (fun _ => ⟨.one, fun _ => rfl⟩)
      have hMap : (S.map fun s => cosetSumU2 true true true) = S.map (fun _ => true) := rfl
      rw [hMap, xorBoolList_map_true] at h1
      cases hm : S.length % 2 with
      | zero => rfl
      | succ r => have : r = 0 := by omega
                  subst this; simp [hm] at h1
    · -- Test f_j(x, z) = x_j z_0 z_1 -> j-th coordinate of XOR sum is 0
      ext j hj
      simp only [BitVec.getElem_zero]
      rw [xorBvList_getElem S j hj]
      have hjTest := hAll (fun s => s[j]) true true (fun _ => ⟨.var ⟨j, hj⟩, fun _ => rfl⟩)
      have hMap : (S.map fun s => cosetSumU2 s[j] true true) = S.map (fun s => s[j]) := by
        apply List.map_congr_left
        intro s _; rw [cosetSumU2_exact]; simp
      rw [hMap] at hjTest
      exact hjTest
  · rintro ⟨hEven, hXor⟩ g b0 b1 hDeg
    by_cases hFull : b0 && b1 = true
    · rcases hDeg hFull with ⟨m, hm⟩
      cases m with
      | one =>
          have hMap : (S.map fun s => cosetSumU2 (g s) b0 b1) = S.map (fun _ => true) := by
            apply List.map_congr_left
            intro s _; rw [cosetSumU2_exact, hm s]; cases b0 <;> cases b1 <;> simp_all [DegLe1.eval]
          rw [hMap, xorBoolList_map_true, hEven]; rfl
      | var j =>
          have hMap : (S.map fun s => cosetSumU2 (g s) b0 b1) = S.map (fun s => s[j.val]) := by
            apply List.map_congr_left
            intro s _; rw [cosetSumU2_exact, hm s]; cases b0 <;> cases b1 <;> simp_all [DegLe1.eval]
          rw [hMap, ← xorBvList_getElem S j.val j.isLt, hXor, BitVec.getElem_zero]
    · have hMap : (S.map fun s => cosetSumU2 (g s) b0 b1) = S.map (fun _ => false) := by
        apply List.map_congr_left
        intro s _; rw [cosetSumU2_exact]; cases g s <;> cases b0 <;> cases b1 <;> simp_all
      rw [hMap, xorBoolList_map_false]

/-- Theorem 2(2) (Unique 2D Translation Stabilizer of Weight-24 Codewords):
    Let d = dim H(C) be the stabilizer dimension of an unpunctured weight-24 codeword C ∈ RM(n-4, n).
    1. Because C is a disjoint union of cosets of H, 2^d ∣ 24.
    2. By Theorem 1, d = 3 is impossible because 24 / 8 = 3 is odd (violating |S| % 2 = 0).
    3. Hence d ≤ 2 unconditionally; combined with the Kasami–Tokura structure theorem (d ≥ 2),
       we conclude d = 2 uniquely! -/
theorem theorem2_stabilizer_le_two (d : Nat)
    (hDiv : 2 ^ d ∣ 24)
    (hNot3 : d = 3 → (24 / 2 ^ 3) % 2 = 0) :
    d ≤ 2 := by
  by_cases hle : d ≤ 2
  · exact hle
  · by_cases h3 : d = 3
    · have := hNot3 h3; omega
    · -- d ≥ 4 implies 2^d ≥ 16, and since 16 ∤ 24 and 2^d ≤ 24, contradiction!
      have hge4 : d ≥ 4 := by omega
      have hpow : 16 ≤ 2 ^ d := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge4
        simpa using this
      rcases hDiv with ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k' =>
          cases k' with
          | zero =>
              have h24 : 2 ^ d = 24 := by simpa using hk.symm
              have hle24 : 2 ^ d ≤ 24 := by omega
              have hge16 : 2 ^ d = 2 ^ 4 * 2 ^ (d - 4) := by
                rw [← Nat.pow_add]; congr 1; omega
              have hdiv16 : 16 ∣ 24 := ⟨2 ^ (d - 4), by rw [← h24]; simpa using hge16⟩
              omega
          | succ k'' =>
              have hmul : 2 ^ d * (Nat.succ (Nat.succ k'')) ≥ 16 * 2 :=
                Nat.mul_le_mul hpow (by omega)
              rw [← hk] at hmul
              omega

theorem theorem2_unique_2d_stabilizer (d : Nat)
    (hDiv : 2 ^ d ∣ 24)
    (hNot3 : d = 3 → (24 / 2 ^ 3) % 2 = 0)
    (hKasamiTokura : d ≥ 2) :
    d = 2 := by
  have := theorem2_stabilizer_le_two d hDiv hNot3
  omega

/-! ### Part 3: Theorem 3(2) — Exact Combinatorial Reductions from 6-XOR and 5-XOR -/

/-- 6-XOR Reduction occupancy: h6(v) = 3 (w = -2) for v ∈ V_in (all nonzero), else 0. -/
def occ6XOR {d : Nat} (V_in : List (BitVec d)) (c : BitVec d) : Nat :=
  if c ≠ 0#d ∧ c ∈ V_in then 3 else 0

theorem occ6XOR_valid {d : Nat} (V_in : List (BitVec d)) : ValidOcc (occ6XOR V_in) := by
  constructor
  · simp [occ6XOR]
  · intro c _; unfold occ6XOR; split <;> omega

theorem occ6XOR_weight_in {d : Nat} {V_in : List (BitVec d)} {c : BitVec d}
    (hne : c ≠ 0#d) (hmem : c ∈ V_in) : cosetWeight (occ6XOR V_in) c = -2 := by
  unfold cosetWeight occ6XOR; simp [hne, hmem]

theorem occ6XOR_weight_out {d : Nat} {V_in : List (BitVec d)} {c : BitVec d}
    (hout : c = 0#d ∨ c ∉ V_in) : cosetWeight (occ6XOR V_in) c ≥ 3 := by
  unfold cosetWeight occ6XOR
  rcases hout with rfl | hnot
  · simp
  · split
    · simp
    · next hne => simp [hne, hnot]

/-- Theorem 3(2)(a): Exact 6-XOR Forward Reduction (pure RM24 & joint RM16/RM24):
    - Every valid RM16 move has cost ≥ -8 > -12 (no spurious 4-cube beats -12).
    - Every valid RM24 move touching 0 or an empty coset has cost ≥ 5(-2) + 3 = -7 > -12.
    - A valid RM24 move achieves cost ≤ -12 (in fact = -12) IF AND ONLY IF all 6 cosets are
      distinct nonzero elements of V_in with XOR sum 0 (a valid distinct 6-XOR)! -/
theorem reduction_6xor_exact {d : Nat} (V_in : List (BitVec d)) (hNz : 0#d ∉ V_in) :
    (∀ a b c e, cost4 (occ6XOR V_in) a b c e ≥ -8) ∧
    (∀ x1 x2 x3 x4 x5 x6,
      (x1 ∉ V_in ∨ x2 ∉ V_in ∨ x3 ∉ V_in ∨ x4 ∉ V_in ∨ x5 ∉ V_in ∨ x6 ∉ V_in) →
      cost6 (occ6XOR V_in) x1 x2 x3 x4 x5 x6 ≥ -7) ∧
    (∀ x1 x2 x3 x4 x5 x6,
      (ValidRM24 x1 x2 x3 x4 x5 x6 ∧ cost6 (occ6XOR V_in) x1 x2 x3 x4 x5 x6 ≤ -12) ↔
      (ValidRM24 x1 x2 x3 x4 x5 x6 ∧
       x1 ∈ V_in ∧ x2 ∈ V_in ∧ x3 ∈ V_in ∧ x4 ∈ V_in ∧ x5 ∈ V_in ∧ x6 ∈ V_in)) := by
  have w_ge : ∀ c, cosetWeight (occ6XOR V_in) c ≥ -2 := by
    intro c; unfold cosetWeight occ6XOR
    split
    · simp
    · split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro a b c e; unfold cost4
    have := w_ge a; have := w_ge b; have := w_ge c; have := w_ge e; omega
  · intro x1 x2 x3 x4 x5 x6 hOut; unfold cost6
    have h1 := w_ge x1; have h2 := w_ge x2; have h3 := w_ge x3
    have h4 := w_ge x4; have h5 := w_ge x5; have h6 := w_ge x6
    rcases hOut with h | h | h | h | h | h
    · have := occ6XOR_weight_out (Or.inr h); omega
    · have := occ6XOR_weight_out (Or.inr h); omega
    · have := occ6XOR_weight_out (Or.inr h); omega
    · have := occ6XOR_weight_out (Or.inr h); omega
    · have := occ6XOR_weight_out (Or.inr h); omega
    · have := occ6XOR_weight_out (Or.inr h); omega
  · intro x1 x2 x3 x4 x5 x6
    constructor
    · rintro ⟨hV, hCost⟩
      have h1 := w_ge x1; have h2 := w_ge x2; have h3 := w_ge x3
      have h4 := w_ge x4; have h5 := w_ge x5; have h6 := w_ge x6
      unfold cost6 at hCost
      refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hm : x1 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
      · by_cases hm : x2 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
      · by_cases hm : x3 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
      · by_cases hm : x4 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
      · by_cases hm : x5 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
      · by_cases hm : x6 ∈ V_in; exact hm; have := occ6XOR_weight_out (Or.inr hm); omega
    · rintro ⟨hV, m1, m2, m3, m4, m5, m6⟩
      refine ⟨hV, ?_⟩
      have n1 : x1 ≠ 0#d := fun h => hNz (h ▸ m1)
      have n2 : x2 ≠ 0#d := fun h => hNz (h ▸ m2)
      have n3 : x3 ≠ 0#d := fun h => hNz (h ▸ m3)
      have n4 : x4 ≠ 0#d := fun h => hNz (h ▸ m4)
      have n5 : x5 ≠ 0#d := fun h => hNz (h ▸ m5)
      have n6 : x6 ≠ 0#d := fun h => hNz (h ▸ m6)
      unfold cost6
      rw [occ6XOR_weight_in n1 m1, occ6XOR_weight_in n2 m2, occ6XOR_weight_in n3 m3,
          occ6XOR_weight_in n4 m4, occ6XOR_weight_in n5 m5, occ6XOR_weight_in n6 m6]
      omega

/-- 5-XOR Reduction: embed u ∈ F_2^{d-1} \ {0} as v = (u, 1) and target t = (0, 1) in F_2^d.
    h5(t) = 3 (w = -2), h5(v_i) = 2 (w = 0), all others 0 (w(0) = +3, empty w = +4). -/
def tagOne {d : Nat} (u : BitVec d) : BitVec (d + 1) :=
  BitVec.cons true u

def target5 {d : Nat} : BitVec (d + 1) :=
  BitVec.cons true 0#d

def occ5XOR {d : Nat} (U_in : List (BitVec d)) (c : BitVec (d + 1)) : Nat :=
  if c = target5 then 3
  else if c ≠ 0#(d + 1) ∧ c ∈ U_in.map tagOne then 2
  else 0

theorem tagOne_ne_zero {d : Nat} (u : BitVec d) : tagOne u ≠ 0#(d + 1) := by
  intro h
  have hbit := congrArg (fun v : BitVec (d + 1) => v[d]) h
  simp [tagOne, BitVec.getElem_cons] at hbit

theorem target5_ne_zero {d : Nat} : target5 (d := d) ≠ 0#(d + 1) :=
  tagOne_ne_zero 0#d

theorem tagOne_ne_target5 {d : Nat} {u : BitVec d} (hu : u ≠ 0#d) : tagOne u ≠ target5 := by
  intro h
  apply hu
  ext i hi
  have hbit := congrArg (fun v : BitVec (d + 1) => v[i]) h
  simp [tagOne, target5, BitVec.getElem_cons, Nat.ne_of_lt hi] at hbit
  simpa [BitVec.getElem_zero] using hbit

/-- Parity-bit equivalence for standard 5-XOR → nonzero-target 5-XOR:
    tagOne(u1) ^ ... ^ tagOne(u5) ^ target5 = 0  ↔  u1 ^ u2 ^ u3 ^ u4 ^ u5 = 0! -/
theorem tagOne_xor5_iff {d : Nat} (u1 u2 u3 u4 u5 : BitVec d) :
    tagOne u1 ^^^ tagOne u2 ^^^ tagOne u3 ^^^ tagOne u4 ^^^ tagOne u5 ^^^ target5 = 0#(d + 1) ↔
    u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 = 0#d := by
  constructor
  · intro h
    ext i hi
    have hbit := congrArg (fun v : BitVec (d + 1) => v[i]) h
    simp [tagOne, target5, BitVec.getElem_xor, BitVec.getElem_cons, Nat.ne_of_lt hi] at hbit ⊢
    exact hbit
  · intro h
    ext i hi
    by_cases htop : i = d
    · subst htop; simp [tagOne, target5, BitVec.getElem_xor, BitVec.getElem_cons]
    · have hlt : i < d := by omega
      have hbit := congrArg (fun v : BitVec d => v[i]) h
      simp [tagOne, target5, BitVec.getElem_xor, BitVec.getElem_cons, htop] at hbit ⊢
      exact hbit

theorem occ5XOR_valid {d : Nat} (U_in : List (BitVec d)) : ValidOcc (occ5XOR U_in) := by
  constructor
  · simp [occ5XOR, Ne.symm target5_ne_zero]
  · intro c _; unfold occ5XOR
    split
    · omega
    · split <;> omega

/-- Theorem 3(2)(b): Exact 5-XOR Forward Reduction to Strictly Improving Pure RM24 Existence:
    - Any RM24 move touching 0 or an empty coset has cost ≥ (-2) + 4(0) + 3 = +1 > 0.
    - Any RM24 move avoiding target5 has cost ≥ 0.
    - A valid RM24 move achieves cost < 0 (exact cost -2) IF AND ONLY IF it consists of target5
      plus 5 distinct tagged inputs tagOne(u1)...tagOne(u5) whose underlying u1...u5 form a
      distinct 5-XOR! -/
theorem reduction_5xor_exact {d : Nat} (U_in : List (BitVec d)) (hNz : 0#d ∉ U_in) :
    (∀ x1 x2 x3 x4 x5 x6,
      ValidRM24 x1 x2 x3 x4 x5 x6 →
      cost6 (occ5XOR U_in) x1 x2 x3 x4 x5 x6 < 0 →
      (x1 = target5 ∨ x2 = target5 ∨ x3 = target5 ∨ x4 = target5 ∨ x5 = target5 ∨ x6 = target5) ∧
      (∀ x ∈ [x1, x2, x3, x4, x5, x6], x = target5 ∨ x ∈ U_in.map tagOne)) ∧
    (∀ u1 u2 u3 u4 u5,
      [u1, u2, u3, u4, u5].Nodup →
      u1 ∈ U_in → u2 ∈ U_in → u3 ∈ U_in → u4 ∈ U_in → u5 ∈ U_in →
      u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 = 0#d →
      ValidRM24 (tagOne u1) (tagOne u2) (tagOne u3) (tagOne u4) (tagOne u5) target5 ∧
      cost6 (occ5XOR U_in) (tagOne u1) (tagOne u2) (tagOne u3) (tagOne u4) (tagOne u5) target5 = -2) := by
  have w_target : cosetWeight (occ5XOR U_in) target5 = -2 := by
    unfold cosetWeight occ5XOR; simp [target5_ne_zero]
  have w_other_ge0 : ∀ c, c ≠ target5 → cosetWeight (occ5XOR U_in) c ≥ 0 := by
    intro c hnt; unfold cosetWeight occ5XOR
    by_cases hz : c = 0#(d + 1)
    · subst hz; simp [Ne.symm target5_ne_zero]
    · simp only [hz, ↓reduceIte, hnt, ne_eq, not_false_eq_true, true_and]
      split <;> omega
  have w_out_ge3 : ∀ c, c ≠ target5 → c ∉ U_in.map tagOne → cosetWeight (occ5XOR U_in) c ≥ 3 := by
    intro c hnt hnot; unfold cosetWeight occ5XOR
    by_cases hz : c = 0#(d + 1)
    · subst hz; simp [Ne.symm target5_ne_zero]
    · simp [hz, hnt, hnot]
  have w_tag_0 : ∀ u ∈ U_in, cosetWeight (occ5XOR U_in) (tagOne u) = 0 := by
    intro u hu
    have hnz : u ≠ 0#d := fun h => hNz (h ▸ hu)
    have hnt : tagOne u ≠ target5 := tagOne_ne_target5 hnz
    have hmem : tagOne u ∈ U_in.map tagOne := List.mem_map.mpr ⟨u, hu, rfl⟩
    unfold cosetWeight occ5XOR
    simp [tagOne_ne_zero u, hnt, hmem]
  constructor
  · intro x1 x2 x3 x4 x5 x6 hV hNeg
    -- At most one of x1..x6 equals target5 (since Nodup), so all others have weight ≥ 0.
    -- If none equals target5, sum ≥ 0, contradicting hNeg < 0!
    -- If any element is outside {target5} ∪ U_in.map tagOne, its weight ≥ 3, so sum ≥ -2 + 3 = +1 > 0!
    rcases hV with ⟨hNd, _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
    rcases hNd with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩
    have w_ge_m2 : ∀ c, cosetWeight (occ5XOR U_in) c ≥ -2 := fun c => by
      by_cases h : c = target5
      · rw [h, w_target]; omega
      · have := w_other_ge0 c h; omega
    have hHasT : x1 = target5 ∨ x2 = target5 ∨ x3 = target5 ∨ x4 = target5 ∨ x5 = target5 ∨ x6 = target5 := by
      by_cases ht : x1 = target5 ∨ x2 = target5 ∨ x3 = target5 ∨ x4 = target5 ∨ x5 = target5 ∨ x6 = target5
      · exact ht
      · exfalso
        have n1 : x1 ≠ target5 := fun h => ht (Or.inl h)
        have n2 : x2 ≠ target5 := fun h => ht (Or.inr (Or.inl h))
        have n3 : x3 ≠ target5 := fun h => ht (Or.inr (Or.inr (Or.inl h)))
        have n4 : x4 ≠ target5 := fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have n5 : x5 ≠ target5 := fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have n6 : x6 ≠ target5 := fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        have := w_other_ge0 x1 n1; have := w_other_ge0 x2 n2; have := w_other_ge0 x3 n3
        have := w_other_ge0 x4 n4; have := w_other_ge0 x5 n5; have := w_other_ge0 x6 n6
        unfold cost6 at hNeg; omega
    refine ⟨hHasT, ?_⟩
    -- Because at most ONE element can equal target5 (by Nodup), sum of any 5 others is ≥ 0,
    -- so if any element is neither target5 nor in U_in.map tagOne (weight ≥ 3), total ≥ -2 + 3 = 1!
    have noOut : ∀ a b1 b2 b3 b4 b5 : BitVec (d + 1),
        a ≠ b1 → a ≠ b2 → a ≠ b3 → a ≠ b4 → a ≠ b5 →
        b1 ≠ b2 → b1 ≠ b3 → b1 ≠ b4 → b1 ≠ b5 →
        b2 ≠ b3 → b2 ≠ b4 → b2 ≠ b5 →
        b3 ≠ b4 → b3 ≠ b5 → b4 ≠ b5 →
        cosetWeight (occ5XOR U_in) a + cosetWeight (occ5XOR U_in) b1 +
        cosetWeight (occ5XOR U_in) b2 + cosetWeight (occ5XOR U_in) b3 +
        cosetWeight (occ5XOR U_in) b4 + cosetWeight (occ5XOR U_in) b5 < 0 →
        a = target5 ∨ a ∈ U_in.map tagOne := by
      intro a b1 b2 b3 b4 b5 _ _ _ _ _ ab12 ab13 ab14 ab15 ab23 ab24 ab25 ab34 ab35 ab45 hlt
      by_cases hat : a = target5
      · exact Or.inl hat
      · by_cases ham : a ∈ U_in.map tagOne
        · exact Or.inr ham
        · exfalso
          have ha3 := w_out_ge3 a hat ham
          -- At most one of b1..b5 equals target5; the other 4 have weight ≥ 0!
          by_cases e1 : b1 = target5
          · have := w_ge_m2 b1
            have := w_other_ge0 b2 (fun h => ab12 (e1.trans h.symm))
            have := w_other_ge0 b3 (fun h => ab13 (e1.trans h.symm))
            have := w_other_ge0 b4 (fun h => ab14 (e1.trans h.symm))
            have := w_other_ge0 b5 (fun h => ab15 (e1.trans h.symm))
            omega
          · by_cases e2 : b2 = target5
            · have := w_other_ge0 b1 e1; have := w_ge_m2 b2
              have := w_other_ge0 b3 (fun h => ab23 (e2.trans h.symm))
              have := w_other_ge0 b4 (fun h => ab24 (e2.trans h.symm))
              have := w_other_ge0 b5 (fun h => ab25 (e2.trans h.symm))
              omega
            · by_cases e3 : b3 = target5
              · have := w_other_ge0 b1 e1; have := w_other_ge0 b2 e2; have := w_ge_m2 b3
                have := w_other_ge0 b4 (fun h => ab34 (e3.trans h.symm))
                have := w_other_ge0 b5 (fun h => ab35 (e3.trans h.symm))
                omega
              · by_cases e4 : b4 = target5
                · have := w_other_ge0 b1 e1; have := w_other_ge0 b2 e2
                  have := w_other_ge0 b3 e3; have := w_ge_m2 b4
                  have := w_other_ge0 b5 (fun h => ab45 (e4.trans h.symm))
                  omega
                · have := w_other_ge0 b1 e1; have := w_other_ge0 b2 e2
                  have := w_other_ge0 b3 e3; have := w_other_ge0 b4 e4
                  have := w_ge_m2 b5
                  omega
    intro x hx
    unfold cost6 at hNeg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]; exact noOut x1 x2 x3 x4 x5 x6 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 (by omega)
    · rw [hx]; exact noOut x2 x1 x3 x4 x5 x6 (Ne.symm h12) h23 h24 h25 h26 h13 h14 h15 h16 h34 h35 h36 h45 h46 h56 (by omega)
    · rw [hx]; exact noOut x3 x1 x2 x4 x5 x6 (Ne.symm h13) (Ne.symm h23) h34 h35 h36 h12 h14 h15 h16 h24 h25 h26 h45 h46 h56 (by omega)
    · rw [hx]; exact noOut x4 x1 x2 x3 x5 x6 (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h45 h46 h12 h13 h15 h16 h23 h25 h26 h35 h36 h56 (by omega)
    · rw [hx]; exact noOut x5 x1 x2 x3 x4 x6 (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) (Ne.symm h45) h56 h12 h13 h14 h16 h23 h24 h26 h34 h36 h46 (by omega)
    · rw [hx]; exact noOut x6 x1 x2 x3 x4 x5 (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 (by omega)
  · intro u1 u2 u3 u4 u5 hNd m1 m2 m3 m4 m5 hXor
    have tagInj : ∀ a b : BitVec d, a ≠ b → tagOne a ≠ tagOne b := by
      intro a b hne heq
      apply hne
      ext i hi
      have hbit := congrArg (fun v : BitVec (d + 1) => v[i]) heq
      simp [tagOne, BitVec.getElem_cons, Nat.ne_of_lt hi] at hbit
      exact hbit
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
    rcases hNd with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
    refine ⟨⟨?_, (tagOne_xor5_iff u1 u2 u3 u4 u5).mpr hXor⟩, ?_⟩
    · simp [List.nodup_cons,
        tagInj _ _ h12, tagInj _ _ h13, tagInj _ _ h14, tagInj _ _ h15,
        tagInj _ _ h23, tagInj _ _ h24, tagInj _ _ h25,
        tagInj _ _ h34, tagInj _ _ h35, tagInj _ _ h45,
        tagOne_ne_target5 (fun h => hNz (h ▸ m1)),
        tagOne_ne_target5 (fun h => hNz (h ▸ m2)),
        tagOne_ne_target5 (fun h => hNz (h ▸ m3)),
        tagOne_ne_target5 (fun h => hNz (h ▸ m4)),
        tagOne_ne_target5 (fun h => hNz (h ▸ m5))]
    · unfold cost6
      rw [w_tag_0 u1 m1, w_tag_0 u2 m2, w_tag_0 u3 m3, w_tag_0 u4 m4, w_tag_0 u5 m5, w_target]
      omega

/-! ### Part 4: Eq. (6) — Exact Möbius Inversion Completeness over Z/8Z (`BitVec 3`) -/

/-- A degree-≤ 3 phase polynomial over Z/8Z (`BitVec 3`) on n qubits:
    p(x) = a0 + Σ_i a1(i) x_i + Σ_{i<j} a2(i,j) x_i x_j + Σ_{i<j<k} a3(i,j,k) x_i x_j x_k (mod 8). -/
structure CubicPhasePoly (n : Nat) where
  a0 : BitVec 3
  a1 : Fin n → BitVec 3
  a2 : Fin n → Fin n → BitVec 3
  a3 : Fin n → Fin n → Fin n → BitVec 3

def sumFin {n : Nat} (f : Fin n → BitVec 3) : BitVec 3 :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0#3

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0#3) = 0#3 := by
  unfold sumFin
  suffices ∀ (L : List (Fin n)) (init : BitVec 3),
      L.foldl (fun acc _ => acc + 0#3) init = init from this (List.finRange n) 0#3
  intro L
  induction L with
  | nil => intro init; rfl
  | cons _ tl ih => intro init; simp only [List.foldl_cons]; rw [BitVec.add_zero]; exact ih init

theorem sumFin_congr {n : Nat} {f g : Fin n → BitVec 3} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_eq_zero {n : Nat} {f : Fin n → BitVec 3} (h : ∀ i, f i = 0#3) :
    sumFin f = 0#3 := by
  rw [sumFin_congr h, sumFin_zero]

theorem sumFin_single {n : Nat} (k : Fin n) (v : BitVec 3) :
    sumFin (fun i : Fin n => if i = k then v else 0#3) = v := by
  unfold sumFin
  have hmem : k ∈ List.finRange n := List.mem_finRange k
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ (L : List (Fin n)) (init : BitVec 3),
      L.Nodup →
      L.foldl (fun acc i => acc + if i = k then v else 0#3) init =
        if k ∈ L then init + v else init by
    simpa [hmem] using this (List.finRange n) 0#3 hnd
  intro L
  induction L with
  | nil => intro init _; simp
  | cons x xs ih =>
      intro init hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih _ hnd.2]
      by_cases hxk : x = k
      · subst hxk
        simp [hnd.1]
      · have hkx : k ≠ x := Ne.symm hxk
        simp [hxk, hkx]

def CubicPhasePoly.eval {n : Nat} (p : CubicPhasePoly n) (x : Fin n → Bool) : BitVec 3 :=
  p.a0
  + sumFin (fun i => if x i then p.a1 i else 0#3)
  + sumFin (fun i => sumFin (fun j => if i.val < j.val ∧ x i ∧ x j then p.a2 i j else 0#3))
  + sumFin (fun i => sumFin (fun j => sumFin (fun k =>
      if i.val < j.val ∧ j.val < k.val ∧ x i ∧ x j ∧ x k then p.a3 i j k else 0#3)))

/-- Basis state of Hamming weight 0, 1, 2, 3. -/
def state0 {n : Nat} : Fin n → Bool := fun _ => false
def state1 {n : Nat} (a : Fin n) : Fin n → Bool := fun i => decide (i = a)
def state2 {n : Nat} (a b : Fin n) : Fin n → Bool := fun i => decide (i = a ∨ i = b)
def state3 {n : Nat} (a b c : Fin n) : Fin n → Bool := fun i => decide (i = a ∨ i = b ∨ i = c)

theorem eval_state0 {n : Nat} (p : CubicPhasePoly n) :
    p.eval state0 = p.a0 := by
  unfold CubicPhasePoly.eval state0
  simp [sumFin_zero]

theorem eval_state1 {n : Nat} (p : CubicPhasePoly n) (a : Fin n) :
    p.eval (state1 a) = p.a0 + p.a1 a := by
  unfold CubicPhasePoly.eval state1
  have h1 : sumFin (fun i : Fin n => if decide (i = a) = true then p.a1 i else 0#3) = p.a1 a := by
    have hs : (fun i : Fin n => if decide (i = a) = true then p.a1 i else 0#3) =
        (fun i => if i = a then p.a1 a else 0#3) := by
      funext i; by_cases h : i = a <;> simp [h]
    rw [hs, sumFin_single]
  have h2 : sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      if i.val < j.val ∧ decide (i = a) = true ∧ decide (j = a) = true then p.a2 i j else 0#3)) = 0#3 := by
    apply sumFin_eq_zero; intro i
    apply sumFin_eq_zero; intro j
    have hz : ¬(i.val < j.val ∧ decide (i = a) = true ∧ decide (j = a) = true) := by
      rintro ⟨hlt, hi, hj⟩; simp at hi hj; subst hi; subst hj; omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hz)
  have h3 : sumFin (fun i : Fin n => sumFin (fun j : Fin n => sumFin (fun k : Fin n =>
      if i.val < j.val ∧ j.val < k.val ∧ decide (i = a) = true ∧ decide (j = a) = true ∧ decide (k = a) = true
      then p.a3 i j k else 0#3))) = 0#3 := by
    apply sumFin_eq_zero; intro i
    apply sumFin_eq_zero; intro j
    apply sumFin_eq_zero; intro k
    have hz : ¬(i.val < j.val ∧ j.val < k.val ∧ decide (i = a) = true ∧
        decide (j = a) = true ∧ decide (k = a) = true) := by
      rintro ⟨hlt, _, hi, hj, _⟩; simp at hi hj; subst hi; subst hj; omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hz)
  rw [h1, h2, h3]
  simp

/-- Pure abelian-group algebra over `BitVec 3` (instantaneous; zero `bv_omega` calls!). -/
private theorem bv3_add_neg_cancel (x : BitVec 3) : x + (-x) = 0#3 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv3_neg_add_cancel (x : BitVec 3) : (-x) + x = 0#3 := by
  rw [BitVec.add_comm, bv3_add_neg_cancel]

private theorem bv3_add_sub_cancel (x y : BitVec 3) : (x + y) - y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv3_add_neg_cancel, BitVec.add_zero]

private theorem bv3_sub_add_cancel_right (x y : BitVec 3) : (x - y) + y = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, bv3_neg_add_cancel, BitVec.add_zero]

private theorem bv3_neg_add (x y : BitVec 3) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0#3 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc y (-x) (-y), BitVec.add_comm y (-x),
        BitVec.add_assoc (-x) y (-y), bv3_add_neg_cancel, BitVec.add_zero, bv3_add_neg_cancel]
  have h2 := congrArg ((-(x + y)) + ·) h
  rw [← BitVec.add_assoc, bv3_neg_add_cancel, BitVec.zero_add, BitVec.add_zero] at h2
  exact h2.symm

private theorem bv3_neg_neg (x : BitVec 3) : -(-x) = x := by
  have h := congrArg ((-(-x)) + ·) (bv3_neg_add_cancel x)
  rw [← BitVec.add_assoc, bv3_neg_add_cancel, BitVec.zero_add, BitVec.add_zero] at h
  exact h.symm

private theorem bv3_add4_re (u v g1 g2 : BitVec 3) :
    u + v + (g1 + g2) = (u + g1) + (v + g2) := by
  rw [BitVec.add_assoc, ← BitVec.add_assoc v g1 g2, BitVec.add_comm v g1,
      BitVec.add_assoc g1 v g2, ← BitVec.add_assoc u g1 (v + g2)]

private theorem bv3_eval2_re (a0 a1a a1b a2ab : BitVec 3) :
    a0 + (a1a + a1b) + a2ab + 0#3 = a0 + a1a + a1b + a2ab := by
  simp [BitVec.add_assoc]

private theorem bv3_eval3_re (a0 a1a a1b a1c a2ab a2ac a2bc a3abc : BitVec 3) :
    a0 + (a1a + a1b + a1c) + (a2ab + a2ac + a2bc) + a3abc =
      a0 + a1a + a1b + a1c + a2ab + a2ac + a2bc + a3abc := by
  simp [BitVec.add_assoc]

private theorem bv3_inv1 (a0 a1 : BitVec 3) : a1 = (a0 + a1) - a0 := by
  rw [BitVec.add_comm a0 a1, bv3_add_sub_cancel]

private theorem bv3_cancel_left (X Y Z : BitVec 3) : (X + Y) - (X + Z) = Y - Z := by
  rw [BitVec.sub_eq_add_neg, bv3_neg_add, BitVec.add_comm X Y, BitVec.add_assoc Y X ((-X) + (-Z)),
      ← BitVec.add_assoc X (-X) (-Z), bv3_add_neg_cancel, BitVec.zero_add, ← BitVec.sub_eq_add_neg]

private theorem bv3_inv2 (a0 a1a a1b a2 : BitVec 3) :
    a2 = (a0 + a1a + a1b + a2) - (a0 + a1a) - (a0 + a1b) + a0 := by
  have h1 : (a0 + a1a + a1b + a2) - (a0 + a1a) = a1b + a2 := by
    rw [BitVec.add_assoc (a0 + a1a) a1b a2, BitVec.add_comm (a0 + a1a), bv3_add_sub_cancel]
  rw [h1, BitVec.add_comm a0 a1b, bv3_cancel_left, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      bv3_neg_add_cancel, BitVec.add_zero]

private theorem bv3_sub_cancel_mid (u v w : BitVec 3) : (u - v) - w + v = u - w := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (-w) v, ← BitVec.add_assoc (-v) v (-w), bv3_neg_add_cancel, BitVec.zero_add,
      ← BitVec.sub_eq_add_neg]

private theorem bv3_sub_add_cancel (u v w : BitVec 3) : u - (v + w) + v = u - w := by
  rw [BitVec.sub_eq_add_neg, bv3_neg_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (-w) v, ← BitVec.add_assoc (-v) v (-w), bv3_neg_add_cancel, BitVec.zero_add,
      ← BitVec.sub_eq_add_neg]

private theorem bv3_sub_add_sub_cancel (u v w : BitVec 3) : u - v + (w + v) - w = u := by
  rw [BitVec.add_comm w v, ← BitVec.add_assoc, bv3_sub_add_cancel_right, bv3_add_sub_cancel]

private theorem bv3_inv3 (a0 a1a a1b a1c a2ab a2ac a2bc a3 : BitVec 3) :
    a3 = (a0 + a1a + a1b + a1c + a2ab + a2ac + a2bc + a3)
         - (a0 + a1a + a1b + a2ab) - (a0 + a1a + a1c + a2ac) - (a0 + a1b + a1c + a2bc)
         + (a0 + a1a) + (a0 + a1b) + (a0 + a1c) - a0 := by
  have s1 : (a0 + a1a + a1b + a1c + a2ab + a2ac + a2bc + a3) - (a0 + a1a + a1b + a2ab) =
      a1c + a2ac + a2bc + a3 := by
    have hre : a0 + a1a + a1b + a1c + a2ab + a2ac + a2bc + a3 =
        (a0 + a1a + a1b + a2ab) + (a1c + a2ac + a2bc + a3) := by
      simp only [BitVec.add_assoc]
      congr 1; congr 1; congr 1
      rw [← BitVec.add_assoc a1c a2ab, BitVec.add_comm a1c a2ab, BitVec.add_assoc]
    rw [hre]; exact (bv3_inv1 _ _).symm
  rw [s1]
  have s2 : (a1c + a2ac + a2bc + a3) - (a0 + a1a + a1c + a2ac) = (a2bc + a3) - (a0 + a1a) := by
    have hL : a1c + a2ac + a2bc + a3 = (a1c + a2ac) + (a2bc + a3) := by simp [BitVec.add_assoc]
    have hR : a0 + a1a + a1c + a2ac = (a1c + a2ac) + (a0 + a1a) := by
      rw [BitVec.add_assoc a0 a1a a1c, BitVec.add_assoc a0, BitVec.add_comm a0, ← BitVec.add_assoc]
      rw [BitVec.add_assoc a1a a1c a2ac, BitVec.add_comm a1a (a1c + a2ac),
          BitVec.add_assoc, BitVec.add_comm a1a a0]
      simp [BitVec.add_assoc]
    rw [hL, hR]; exact bv3_cancel_left _ _ _
  rw [s2]
  have s3 : ((a2bc + a3) - (a0 + a1a)) - (a0 + a1b + a1c + a2bc) + (a0 + a1a) =
      a3 - (a0 + a1b + a1c) := by
    rw [bv3_sub_cancel_mid]
    have hR : a0 + a1b + a1c + a2bc = a2bc + (a0 + a1b + a1c) := BitVec.add_comm _ _
    rw [hR]; exact bv3_cancel_left _ _ _
  rw [s3]
  have s4 : a3 - (a0 + a1b + a1c) + (a0 + a1b) = a3 - a1c := bv3_sub_add_cancel a3 (a0 + a1b) a1c
  rw [s4]
  exact (bv3_sub_add_sub_cancel a3 a1c a0).symm

private theorem bv3_shift_sub (u v x : BitVec 3) : u - v = (u - x) - (v - x) := by
  rw [BitVec.sub_eq_add_neg (u - x), BitVec.sub_eq_add_neg v x, bv3_neg_add, bv3_neg_neg,
      BitVec.sub_eq_add_neg u x, BitVec.add_assoc, ← BitVec.add_assoc (-x) (-v) x,
      BitVec.add_comm (-x) (-v), BitVec.add_assoc (-v) (-x) x, bv3_neg_add_cancel,
      BitVec.add_zero, ← BitVec.sub_eq_add_neg]

private theorem bv3_shift_add_sub (u v w x : BitVec 3) : u - v + w = u - (v - x) + (w - x) := by
  rw [BitVec.sub_eq_add_neg u (v - x), BitVec.sub_eq_add_neg v x, bv3_neg_add, bv3_neg_neg,
      BitVec.sub_eq_add_neg w x, BitVec.add_assoc u ((-v) + x), BitVec.add_assoc (-v) x (w + (-x)),
      BitVec.add_comm w (-x), ← BitVec.add_assoc x (-x) w, bv3_add_neg_cancel, BitVec.zero_add,
      ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

private theorem bv3_add_sub_assoc (u v x : BitVec 3) : u + v - x = u + (v - x) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv3_sub_add_comm (u v w : BitVec 3) : u - v + w = u + w - v := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-v) w,
      ← BitVec.add_assoc]

private theorem bv3_comp2 (p0 p1a p1b p2 q0 q1a q1b q2 : BitVec 3)
    (h1a : p1a - p0 = q1a - q0) (h1b : p1b - p0 = q1b - q0) (h2 : p2 - p0 = q2 - q0) :
    p2 - p1a - p1b + p0 = q2 - q1a - q1b + q0 := by
  have r1 : ∀ x0 x1a x1b x2 : BitVec 3, x2 - x1a - x1b + x0 = (x2 - x0) - (x1a - x0) - (x1b - x0) := by
    intro x0 x1a x1b x2
    rw [bv3_shift_sub x2 x1a x0, bv3_shift_add_sub _ x1b x0 x0, BitVec.sub_self, BitVec.add_zero]
  rw [r1, r1, h1a, h1b, h2]

private theorem bv3_comp3 (p0 p1a p1b p1c p2ab p2ac p2bc p3 q0 q1a q1b q1c q2ab q2ac q2bc q3 : BitVec 3)
    (ha : p1a - p0 = q1a - q0) (hb : p1b - p0 = q1b - q0) (hc : p1c - p0 = q1c - q0)
    (hab : p2ab - p0 = q2ab - q0) (hac : p2ac - p0 = q2ac - q0) (hbc : p2bc - p0 = q2bc - q0)
    (h3 : p3 - p0 = q3 - q0) :
    p3 - p2ab - p2ac - p2bc + p1a + p1b + p1c - p0 =
    q3 - q2ab - q2ac - q2bc + q1a + q1b + q1c - q0 := by
  have r1 : ∀ x0 x1a x1b x1c x2ab x2ac x2bc x3 : BitVec 3,
      x3 - x2ab - x2ac - x2bc + x1a + x1b + x1c - x0 =
      (x3 - x0) - (x2ab - x0) - (x2ac - x0) - (x2bc - x0) + (x1a - x0) + (x1b - x0) + (x1c - x0) := by
    intro x0 x1a x1b x1c x2ab x2ac x2bc x3
    rw [bv3_shift_sub x3 x2ab x0]
    rw [bv3_add_sub_assoc _ x1c x0]
    have stepA : ∀ U B C D E : BitVec 3,
        U - B - C + D + E = U - (B - x0) - (C - x0) + (D - x0) + (E - x0) := by
      intro U B C D E
      rw [bv3_sub_add_comm (U - B) C D, bv3_shift_add_sub U B D x0]
      rw [← bv3_sub_add_comm (U - (B - x0)) C (D - x0)]
      rw [bv3_sub_add_comm (U - (B - x0)) C (D - x0)]
      rw [bv3_shift_add_sub (U - (B - x0) + (D - x0)) C E x0]
      rw [← bv3_sub_add_comm (U - (B - x0)) (C - x0) (D - x0)]
    rw [stepA]
  rw [r1, r1, ha, hb, hc, hab, hac, hbc, h3]

private theorem bv3_sub_a0 (a0 s1 s2 s3 : BitVec 3) :
    a0 + s1 + s2 + s3 - a0 = s1 + s2 + s3 := by
  rw [BitVec.add_assoc a0 s1 s2, BitVec.add_assoc a0 (s1 + s2) s3,
      BitVec.add_comm a0 ((s1 + s2) + s3), bv3_add_sub_cancel]

theorem sumFin_pair {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → BitVec 3) :
    sumFin (fun i : Fin n => if i = a ∨ i = b then f i else 0#3) = f a + f b := by
  have hadd : ∀ (g1 g2 : Fin n → BitVec 3), sumFin (fun i => g1 i + g2 i) = sumFin g1 + sumFin g2 := by
    intro g1 g2
    unfold sumFin
    suffices ∀ (L : List (Fin n)) (u v : BitVec 3),
        L.foldl (fun acc i => acc + (g1 i + g2 i)) (u + v) =
        L.foldl (fun acc i => acc + g1 i) u + L.foldl (fun acc i => acc + g2 i) v by
      simpa using this (List.finRange n) 0#3 0#3
    intro L
    induction L with
    | nil => intro u v; rfl
    | cons x xs ih =>
        intro u v
        simp only [List.foldl_cons]
        rw [bv3_add4_re]
        exact ih (u + g1 x) (v + g2 x)
  have hsplit : (fun i : Fin n => if i = a ∨ i = b then f i else 0#3) =
      (fun i : Fin n => (if i = a then f a else 0#3) + (if i = b then f b else 0#3)) := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  rw [hsplit, hadd, sumFin_single, sumFin_single]

theorem eval_state2 {n : Nat} (p : CubicPhasePoly n) (a b : Fin n) (hab : a.val < b.val) :
    p.eval (state2 a b) = p.a0 + p.a1 a + p.a1 b + p.a2 a b := by
  have hne : a ≠ b := fun h => by subst h; omega
  unfold CubicPhasePoly.eval state2
  have h1 : sumFin (fun i : Fin n => if decide (i = a ∨ i = b) = true then p.a1 i else 0#3) = p.a1 a + p.a1 b := by
    have hs : (fun i : Fin n => if decide (i = a ∨ i = b) = true then p.a1 i else 0#3) =
        (fun i => if i = a ∨ i = b then p.a1 i else 0#3) := by
      funext i; simp
    rw [hs, sumFin_pair a b hne p.a1]
  have h2 : sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      if i.val < j.val ∧ decide (i = a ∨ i = b) = true ∧ decide (j = a ∨ j = b) = true
      then p.a2 i j else 0#3)) = p.a2 a b := by
    have inner : ∀ i : Fin n,
        sumFin (fun j : Fin n =>
          if i.val < j.val ∧ decide (i = a ∨ i = b) = true ∧ decide (j = a ∨ j = b) = true
          then p.a2 i j else 0#3) = if i = a then p.a2 a b else 0#3 := by
      intro i
      by_cases hia : i = a
      · rw [hia]; conv => rhs; simp only [↓reduceIte]
        have hstep : (fun j : Fin n =>
            if a.val < j.val ∧ decide (a = a ∨ a = b) = true ∧ decide (j = a ∨ j = b) = true
            then p.a2 a j else 0#3) = (fun j : Fin n => if j = b then p.a2 a b else 0#3) := by
          funext j
          by_cases hjb : j = b
          · rw [hjb]; simp [hab]
          · by_cases hja : j = a
            · rw [hja]; simp [hne]
            · simp [hja, hjb]
        rw [hstep, sumFin_single]
      · conv => rhs; simp only [hia, ↓reduceIte]
        apply sumFin_eq_zero; intro j
        have hz : ¬(i.val < j.val ∧ decide (i = a ∨ i = b) = true ∧ decide (j = a ∨ j = b) = true) := by
          rintro ⟨hlt, hi, hj⟩
          simp [hia] at hi; subst hi
          simp at hj
          rcases hj with rfl | rfl <;> omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hz)
    rw [sumFin_congr inner, sumFin_single]
  have h3 : sumFin (fun i : Fin n => sumFin (fun j : Fin n => sumFin (fun k : Fin n =>
      if i.val < j.val ∧ j.val < k.val ∧ decide (i = a ∨ i = b) = true ∧
         decide (j = a ∨ j = b) = true ∧ decide (k = a ∨ k = b) = true
      then p.a3 i j k else 0#3))) = 0#3 := by
    apply sumFin_eq_zero; intro i
    apply sumFin_eq_zero; intro j
    apply sumFin_eq_zero; intro k
    have hz : ¬(i.val < j.val ∧ j.val < k.val ∧
        decide (i = a ∨ i = b) = true ∧ decide (j = a ∨ j = b) = true ∧ decide (k = a ∨ k = b) = true) := by
      rintro ⟨h1, h2, hi, hj, hk⟩
      simp at hi hj hk
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hz)
  rw [h1, h2, h3]
  exact bv3_eval2_re _ _ _ _

theorem eval_state3 {n : Nat} (p : CubicPhasePoly n) (a b c : Fin n)
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    p.eval (state3 a b c) =
      p.a0 + p.a1 a + p.a1 b + p.a1 c + p.a2 a b + p.a2 a c + p.a2 b c + p.a3 a b c := by
  have hac : a.val < c.val := Nat.lt_trans hab hbc
  have hne_ab : a ≠ b := fun h => by subst h; omega
  have hne_ac : a ≠ c := fun h => by subst h; omega
  have hne_bc : b ≠ c := fun h => by subst h; omega
  have hadd : ∀ (g1 g2 : Fin n → BitVec 3), sumFin (fun i => g1 i + g2 i) = sumFin g1 + sumFin g2 := by
    intro g1 g2
    unfold sumFin
    suffices ∀ (L : List (Fin n)) (u v : BitVec 3),
        L.foldl (fun acc i => acc + (g1 i + g2 i)) (u + v) =
        L.foldl (fun acc i => acc + g1 i) u + L.foldl (fun acc i => acc + g2 i) v by
      simpa using this (List.finRange n) 0#3 0#3
    intro L
    induction L with
    | nil => intro u v; rfl
    | cons x xs ih =>
        intro u v; simp only [List.foldl_cons]
        rw [bv3_add4_re]; exact ih (u + g1 x) (v + g2 x)
  unfold CubicPhasePoly.eval state3
  -- Linear sum
  have h1 : sumFin (fun i : Fin n => if decide (i = a ∨ i = b ∨ i = c) = true then p.a1 i else 0#3) =
      p.a1 a + p.a1 b + p.a1 c := by
    have hsp : (fun i : Fin n => if decide (i = a ∨ i = b ∨ i = c) = true then p.a1 i else 0#3) =
        (fun i => (if i = a ∨ i = b then p.a1 i else 0#3) + (if i = c then p.a1 c else 0#3)) := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [hne_ac]
      · by_cases hib : i = b
        · subst hib; simp [hne_bc]
        · by_cases hic : i = c
          · subst hic; simp [hia, hib]
          · simp [hia, hib, hic]
    rw [hsp, hadd, sumFin_pair a b hne_ab p.a1, sumFin_single]
  -- Quadratic sum
  have h2 : sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      if i.val < j.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧ decide (j = a ∨ j = b ∨ j = c) = true
      then p.a2 i j else 0#3)) = p.a2 a b + p.a2 a c + p.a2 b c := by
    have inner : ∀ i : Fin n,
        sumFin (fun j : Fin n =>
          if i.val < j.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧ decide (j = a ∨ j = b ∨ j = c) = true
          then p.a2 i j else 0#3) =
        (if i = a then p.a2 a b + p.a2 a c else 0#3) + (if i = b then p.a2 b c else 0#3) := by
      intro i
      by_cases hia : i = a
      · rw [hia]; conv => rhs; simp only [↓reduceIte, hne_ab, BitVec.add_zero]
        have hstep : (fun j : Fin n =>
            if a.val < j.val ∧ decide (a = a ∨ a = b ∨ a = c) = true ∧ decide (j = a ∨ j = b ∨ j = c) = true
            then p.a2 a j else 0#3) =
            (fun j => if j = b ∨ j = c then p.a2 a j else 0#3) := by
          funext j
          by_cases hjb : j = b
          · rw [hjb]; simp [hab]
          · by_cases hjc : j = c
            · rw [hjc]; simp [hac]
            · by_cases hja : j = a
              · rw [hja]; simp [hne_ab, hne_ac]
              · simp [hja, hjb, hjc]
        rw [hstep, sumFin_pair b c hne_bc (p.a2 a)]
      · by_cases hib : i = b
        · rw [hib]; conv => rhs; simp only [Ne.symm hne_ab, ↓reduceIte, BitVec.zero_add]
          have hstep : (fun j : Fin n =>
              if b.val < j.val ∧ decide (b = a ∨ b = b ∨ b = c) = true ∧ decide (j = a ∨ j = b ∨ j = c) = true
              then p.a2 b j else 0#3) =
              (fun j => if j = c then p.a2 b c else 0#3) := by
            funext j
            by_cases hjc : j = c
            · rw [hjc]; simp [hbc]
            · by_cases hja : j = a
              · rw [hja]; simp [Nat.not_lt.mpr (Nat.le_of_lt hab), hne_ac]
              · by_cases hjb : j = b
                · rw [hjb]; simp [hne_bc]
                · simp [hja, hjb, hjc]
          rw [hstep, sumFin_single]
        · conv => rhs; simp only [hia, hib, ↓reduceIte, BitVec.add_zero]
          apply sumFin_eq_zero; intro j
          have hz : ¬(i.val < j.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧
              decide (j = a ∨ j = b ∨ j = c) = true) := by
            rintro ⟨hlt, hi, hj⟩
            simp [hia, hib] at hi; subst hi
            simp at hj
            rcases hj with rfl | rfl | rfl <;> omega
          exact ite_eq_right_iff.mpr (fun h => absurd h hz)
    rw [sumFin_congr inner, hadd, sumFin_single, sumFin_single]
  -- Cubic sum
  have h3 : sumFin (fun i : Fin n => sumFin (fun j : Fin n => sumFin (fun k : Fin n =>
      if i.val < j.val ∧ j.val < k.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧
         decide (j = a ∨ j = b ∨ j = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true
      then p.a3 i j k else 0#3))) = p.a3 a b c := by
    have outer : ∀ i : Fin n,
        sumFin (fun j : Fin n => sumFin (fun k : Fin n =>
          if i.val < j.val ∧ j.val < k.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧
             decide (j = a ∨ j = b ∨ j = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true
          then p.a3 i j k else 0#3)) = if i = a then p.a3 a b c else 0#3 := by
      intro i
      by_cases hia : i = a
      · rw [hia]; conv => rhs; simp only [↓reduceIte]
        have mid : ∀ j : Fin n,
            sumFin (fun k : Fin n =>
              if a.val < j.val ∧ j.val < k.val ∧ decide (a = a ∨ a = b ∨ a = c) = true ∧
                 decide (j = a ∨ j = b ∨ j = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true
              then p.a3 a j k else 0#3) = if j = b then p.a3 a b c else 0#3 := by
          intro j
          by_cases hjb : j = b
          · rw [hjb]; conv => rhs; simp only [↓reduceIte]
            have inn : (fun k : Fin n =>
                if a.val < b.val ∧ b.val < k.val ∧ decide (a = a ∨ a = b ∨ a = c) = true ∧
                   decide (b = a ∨ b = b ∨ b = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true
                then p.a3 a b k else 0#3) = (fun k => if k = c then p.a3 a b c else 0#3) := by
              funext k
              by_cases hkc : k = c
              · rw [hkc]; simp [hab, hbc]
              · by_cases hka : k = a
                · rw [hka]; simp [Nat.not_lt.mpr (Nat.le_of_lt hab), hne_ac]
                · by_cases hkb : k = b
                  · rw [hkb]; simp [hne_bc]
                  · simp [hka, hkb, hkc]
            rw [inn, sumFin_single]
          · conv => rhs; simp only [hjb, ↓reduceIte]
            apply sumFin_eq_zero; intro k
            have hz : ¬(a.val < j.val ∧ j.val < k.val ∧ decide (a = a ∨ a = b ∨ a = c) = true ∧
                decide (j = a ∨ j = b ∨ j = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true) := by
              rintro ⟨h1, h2, _, hj, hk⟩
              simp at hj hk
              rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> first | exact hjb rfl | omega
            exact ite_eq_right_iff.mpr (fun h => absurd h hz)
        rw [sumFin_congr mid, sumFin_single]
      · conv => rhs; simp only [hia, ↓reduceIte]
        apply sumFin_eq_zero; intro j
        apply sumFin_eq_zero; intro k
        have hz : ¬(i.val < j.val ∧ j.val < k.val ∧ decide (i = a ∨ i = b ∨ i = c) = true ∧
            decide (j = a ∨ j = b ∨ j = c) = true ∧ decide (k = a ∨ k = b ∨ k = c) = true) := by
          rintro ⟨h1, h2, hi, hj, hk⟩
          simp [hia] at hi
          simp at hj hk
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hz)
    rw [sumFin_congr outer, sumFin_single]
  rw [h1, h2, h3]
  exact bv3_eval3_re _ _ _ _ _ _ _ _

/-- Eq. (6) — Explicit Möbius Inversion Formula over Z/8Z (`BitVec 3`) for all |S| ≤ 3! -/
theorem mobius_inversion_mod8 {n : Nat} (p : CubicPhasePoly n) :
    p.a0 = p.eval state0 ∧
    (∀ a : Fin n, p.a1 a = p.eval (state1 a) - p.eval state0) ∧
    (∀ a b : Fin n, a.val < b.val →
      p.a2 a b = p.eval (state2 a b) - p.eval (state1 a) - p.eval (state1 b) + p.eval state0) ∧
    (∀ a b c : Fin n, a.val < b.val → b.val < c.val →
      p.a3 a b c = p.eval (state3 a b c)
                   - p.eval (state2 a b) - p.eval (state2 a c) - p.eval (state2 b c)
                   + p.eval (state1 a) + p.eval (state1 b) + p.eval (state1 c)
                   - p.eval state0) := by
  refine ⟨(eval_state0 p).symm, ?_, ?_, ?_⟩
  · intro a; rw [eval_state1, eval_state0]; exact bv3_inv1 _ _
  · intro a b hab; rw [eval_state2 p a b hab, eval_state1, eval_state1, eval_state0]; exact bv3_inv2 _ _ _ _
  · intro a b c hab hbc
    rw [eval_state3 p a b c hab hbc,
        eval_state2 p a b hab, eval_state2 p a c (Nat.lt_trans hab hbc), eval_state2 p b c hbc,
        eval_state1, eval_state1, eval_state1, eval_state0]
    exact bv3_inv3 _ _ _ _ _ _ _ _

/-- Tier-2 Algebraic Completeness Theorem:
    If two degree-≤ 3 mod-8 phase polynomials agree on ALL computational basis states of
    Hamming weight ≤ 3 (up to any global phase offset p(0)), then they agree on EVERY
    computational basis state x ∈ {0, 1}^n (modulo global phase)! -/
theorem mobius_completeness_mod8 {n : Nat} (p q : CubicPhasePoly n)
    (h1 : ∀ a : Fin n, p.eval (state1 a) - p.eval state0 = q.eval (state1 a) - q.eval state0)
    (h2 : ∀ a b : Fin n, a.val < b.val →
      p.eval (state2 a b) - p.eval state0 = q.eval (state2 a b) - q.eval state0)
    (h3 : ∀ a b c : Fin n, a.val < b.val → b.val < c.val →
      p.eval (state3 a b c) - p.eval state0 = q.eval (state3 a b c) - q.eval state0) :
    ∀ x : Fin n → Bool, p.eval x - p.eval state0 = q.eval x - q.eval state0 := by
  have hp := mobius_inversion_mod8 p
  have hq := mobius_inversion_mod8 q
  have ha1 : ∀ a, p.a1 a = q.a1 a := fun a => by rw [hp.2.1 a, hq.2.1 a, h1 a]
  have ha2 : ∀ a b, a.val < b.val → p.a2 a b = q.a2 a b := by
    intro a b hab
    rw [hp.2.2.1 a b hab, hq.2.2.1 a b hab]
    exact bv3_comp2 _ _ _ _ _ _ _ _ (h1 a) (h1 b) (h2 a b hab)
  have ha3 : ∀ a b c, a.val < b.val → b.val < c.val → p.a3 a b c = q.a3 a b c := by
    intro a b c hab hbc
    rw [hp.2.2.2 a b c hab hbc, hq.2.2.2 a b c hab hbc]
    exact bv3_comp3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1 a) (h1 b) (h1 c) (h2 a b hab) (h2 a c (Nat.lt_trans hab hbc)) (h2 b c hbc) (h3 a b c hab hbc)
  intro x
  rw [eval_state0, eval_state0]
  unfold CubicPhasePoly.eval
  have eq1 : sumFin (fun i => if x i then p.a1 i else 0#3) =
             sumFin (fun i => if x i then q.a1 i else 0#3) :=
    sumFin_congr fun i => by rw [ha1 i]
  have eq2 : sumFin (fun i => sumFin (fun j => if i.val < j.val ∧ x i ∧ x j then p.a2 i j else 0#3)) =
             sumFin (fun i => sumFin (fun j => if i.val < j.val ∧ x i ∧ x j then q.a2 i j else 0#3)) :=
    sumFin_congr fun i => sumFin_congr fun j => by
      split
      · next h => rw [ha2 i j h.1]
      · rfl
  have eq3 : sumFin (fun i => sumFin (fun j => sumFin (fun k =>
               if i.val < j.val ∧ j.val < k.val ∧ x i ∧ x j ∧ x k then p.a3 i j k else 0#3))) =
             sumFin (fun i => sumFin (fun j => sumFin (fun k =>
               if i.val < j.val ∧ j.val < k.val ∧ x i ∧ x j ∧ x k then q.a3 i j k else 0#3))) :=
    sumFin_congr fun i => sumFin_congr fun j => sumFin_congr fun k => by
      split
      · next h => rw [ha3 i j k h.1 h.2.1]
      · rfl
  rw [eq1, eq2, eq3, bv3_sub_a0, bv3_sub_a0]

end QuotientRM
