/-
  Proposition 1 Formalization (Pure Lean 4.36.0 Core — Zero Mathlib, Zero `sorry`, Zero `native_decide`):
    1. Generalized Top-(2r-1) Exact Dominance Theorem for Arbitrary 2r-Coset 2D Quotient RM Codewords (∀ r ≥ 2)
       - Specializes to Top-5 Dominance (r = 3, RM24/RM16) and Top-7 Dominance (r = 4, RM32/RM24).
    2. Exact 8-Coset 2D-RM32 Balanced-Split Minimax Bound (strict τ = -1: (-1, 2); neutral/uphill τ = +2: (0, 2))
       - Kernel-verified over all valid discrete active 8-weight multisets without `ofReduceBool`.
    3. Depth-4 Monien Avoidance Tree for Disjoint 4-Tuples (Soundness, Worst-Case Query Steps & Size Bounds).
-/

namespace QuotientRM.Ext

/-! ## Part 1: Generalized Top-(2r-1) Exact Dominance Theorem (∀ r ≥ 2) -/

def listXor {d : Nat} : List (BitVec d) → BitVec d
  | [] => 0#d
  | x :: xs => x ^^^ listXor xs

def listWeight {d : Nat} (w : BitVec d → Int) : List (BitVec d) → Int
  | [] => 0
  | x :: xs => w x + listWeight w xs

theorem bv_xor_comm {d : Nat} (a b : BitVec d) : a ^^^ b = b ^^^ a := by
  ext i hi
  simp only [BitVec.getElem_xor]
  exact Bool.xor_comm _ _

theorem bv_xor_assoc {d : Nat} (a b c : BitVec d) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  ext i hi
  simp only [BitVec.getElem_xor]
  exact Bool.xor_assoc _ _ _

theorem bv_xor_self_zero {d : Nat} (a : BitVec d) : a ^^^ a = 0#d := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_zero]
  cases a[i] <;> rfl

theorem bv_xor_zero_left {d : Nat} (a : BitVec d) : 0#d ^^^ a = a := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_zero]
  cases a[i] <;> rfl

theorem bv_xor_cancel_left {d : Nat} (a b : BitVec d) : a ^^^ (a ^^^ b) = b := by
  rw [← bv_xor_assoc, bv_xor_self_zero, bv_xor_zero_left]

theorem listXor_erase {d : Nat} (L : List (BitVec d)) (x : BitVec d) (hx : x ∈ L) :
    listXor (L.erase x) = listXor L ^^^ x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase, listXor]
      rw [bv_xor_comm (y ^^^ listXor ys) y, bv_xor_cancel_left]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      simp [List.erase, hbeq, listXor, ih hx', bv_xor_assoc]

theorem listWeight_erase {d : Nat} (w : BitVec d → Int) (L : List (BitVec d)) (x : BitVec d) (hx : x ∈ L) :
    listWeight w (L.erase x) + w x = listWeight w L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase, listWeight]
      omega
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      simp [List.erase, hbeq, listWeight]
      have h := ih hx'
      omega

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] (L : List α) (x : α) (hx : x ∈ L) :
    (L.erase x).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      simp [List.erase, hbeq]
      have h := ih hx'
      omega

theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] {L : List α} (hnd : L.Nodup) (x : α) :
    (L.erase x).Nodup := by
  induction L with
  | nil => exact hnd
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxy : y = x
    · subst hxy; simp [List.erase]; exact hnd.2
    · have hbeq : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hbeq, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_of_mem_erase hmem)

/-- **Generalized Top-(2r-1) Candidate Construction & Dominance Theorem (∀ r ≥ 2).** -/
theorem generalized_top_2r_minus_1_dominance {d : Nat} (r : Nat) (hr : r ≥ 2)
    (w : BitVec d → Int) (hw : ∀ c, -4 ≤ w c ∧ w c ≤ 4)
    (top : List (BitVec d)) (hnd : top.Nodup) (hlen : top.length = 2 * r - 1) :
    ∃ cand : List (BitVec d),
      cand.Nodup ∧
      (cand.length = 2 * r ∨ cand.length = 2 * r - 2) ∧
      listXor cand = 0#d ∧
      listWeight w cand ≤ listWeight w top + 4 := by
  let x := listXor top
  by_cases hx : x ∈ top
  · refine ⟨top.erase x, nodup_erase hnd x, Or.inr ?_, ?_, ?_⟩
    · have hl := length_erase_of_mem top x hx
      omega
    · rw [listXor_erase top x hx]
      exact bv_xor_self_zero x
    · have hwe := listWeight_erase w top x hx
      have hwx := (hw x).1
      omega
  · refine ⟨x :: top, List.nodup_cons.mpr ⟨hx, hnd⟩, Or.inl ?_, ?_, ?_⟩
    · simp [hlen]; omega
    · simp [listXor]
      rfl
    · simp [listWeight]
      have hwx := (hw x).2
      omega

theorem empty_coset_lower_bound (sumTop : Int) (sumActive : Int) (sumEmpty : Int)
    (e : Nat) (he : e ≥ 1)
    (hact : sumTop ≤ sumActive + 3 * ((e - 1 : Nat) : Int))
    (hemp : sumEmpty = 4 * (e : Int)) :
    sumTop + 4 ≤ sumActive + sumEmpty := by
  omega

theorem top5_dominance_from_general {d : Nat} (w : BitVec d → Int)
    (hw : ∀ c, -4 ≤ w c ∧ w c ≤ 4)
    (top : List (BitVec d)) (hnd : top.Nodup) (hlen : top.length = 5) :
    ∃ cand : List (BitVec d),
      cand.Nodup ∧ (cand.length = 6 ∨ cand.length = 4) ∧
      listXor cand = 0#d ∧ listWeight w cand ≤ listWeight w top + 4 :=
  generalized_top_2r_minus_1_dominance 3 (by omega) w hw top hnd hlen

theorem top7_dominance_from_general {d : Nat} (w : BitVec d → Int)
    (hw : ∀ c, -4 ≤ w c ∧ w c ≤ 4)
    (top : List (BitVec d)) (hnd : top.Nodup) (hlen : top.length = 7) :
    ∃ cand : List (BitVec d),
      cand.Nodup ∧ (cand.length = 8 ∨ cand.length = 6) ∧
      listXor cand = 0#d ∧ listWeight w cand ≤ listWeight w top + 4 :=
  generalized_top_2r_minus_1_dominance 4 (by omega) w hw top hnd hlen

/-! ## Part 2: Exact 8-Coset 2D-RM32 Balanced-Split Minimax Theorem (Kernel-Verified!) -/

def hasSplit44Nat (a0 a1 a2 a3 a4 a5 a6 a7 uHalf uMax : Nat) : Bool :=
  let tot := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
  let ok (s : Nat) : Bool :=
    let t := tot - s
    (s ≤ uHalf && t ≤ uMax) || (t ≤ uHalf && s ≤ uMax)
  ok (a0+a1+a2+a3) || ok (a0+a1+a2+a4) || ok (a0+a1+a2+a5) || ok (a0+a1+a2+a6) || ok (a0+a1+a2+a7) ||
  ok (a0+a1+a3+a4) || ok (a0+a1+a3+a5) || ok (a0+a1+a3+a6) || ok (a0+a1+a3+a7) ||
  ok (a0+a1+a4+a5) || ok (a0+a1+a4+a6) || ok (a0+a1+a4+a7) ||
  ok (a0+a1+a5+a6) || ok (a0+a1+a5+a7) || ok (a0+a1+a6+a7) ||
  ok (a0+a2+a3+a4) || ok (a0+a2+a3+a5) || ok (a0+a2+a3+a6) || ok (a0+a2+a3+a7) ||
  ok (a0+a2+a4+a5) || ok (a0+a2+a4+a6) || ok (a0+a2+a4+a7) ||
  ok (a0+a2+a5+a6) || ok (a0+a2+a5+a7) || ok (a0+a2+a6+a7) ||
  ok (a0+a3+a4+a5) || ok (a0+a3+a4+a6) || ok (a0+a3+a4+a7) ||
  ok (a0+a3+a5+a6) || ok (a0+a3+a5+a7) || ok (a0+a3+a6+a7) ||
  ok (a0+a4+a5+a6) || ok (a0+a4+a5+a7) || ok (a0+a4+a6+a7) || ok (a0+a5+a6+a7)

def evenU : List Nat := [0, 2, 4, 6]
def oddU  : List Nat := [1, 3, 5, 7]

def allNondecEven : Nat → Nat → List Nat → (List Nat → Bool) → Bool
  | 0, _, acc, f => f acc
  | k + 1, lb, acc, f =>
    evenU.all fun x => if lb ≤ x then allNondecEven k x (x :: acc) f else true

def checkSplitNat (uTau uHalf uMax : Nat) : List Nat → Bool
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    if a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 ≤ uTau then
      hasSplit44Nat a0 a1 a2 a3 a4 a5 a6 a7 uHalf uMax
    else true
  | _ => false

def allValid8ChecksNat (uTau uHalf uMax : Nat) : Bool :=
  let allEven := allNondecEven 8 0 [] (checkSplitNat uTau uHalf uMax)
  let oneOdd := oddU.all fun ow =>
    allNondecEven 7 0 [ow] (checkSplitNat uTau uHalf uMax)
  allEven && oneOdd

theorem rm32_balanced_split_strict : allValid8ChecksNat 31 15 18 = true := by decide

theorem rm32_balanced_split_uphill : allValid8ChecksNat 34 16 18 = true := by decide

/-! ## Part 3: Depth-4 Monien Avoidance Tree for Disjoint 4-Tuples -/

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Quad.mem (q : Quad) (x : Nat) : Prop :=
  x = q.a ∨ x = q.b ∨ x = q.c ∨ x = q.d

def Quad.memB (q : Quad) (x : Nat) : Bool :=
  x == q.a || x == q.b || x == q.c || x == q.d

theorem Quad.memB_iff (q : Quad) (x : Nat) : q.memB x = true ↔ q.mem x := by
  simp [Quad.memB, Quad.mem, Bool.or_eq_true, beq_iff_eq, or_assoc]

def Quad.disjoint (p q : Quad) : Prop :=
  ¬q.mem p.a ∧ ¬q.mem p.b ∧ ¬q.mem p.c ∧ ¬q.mem p.d

inductive AvoidTree4 where
  | empty : AvoidTree4
  | node (rep : Quad) (w : Int) (c0 c1 c2 c3 : AvoidTree4) : AvoidTree4

def AvoidTree4.query (t : AvoidTree4) (q : Quad) : Option (Quad × Int) :=
  match t with
  | .empty => none
  | .node rep w c0 c1 c2 c3 =>
    if q.memB rep.a then c0.query q
    else if q.memB rep.b then c1.query q
    else if q.memB rep.c then c2.query q
    else if q.memB rep.d then c3.query q
    else some (rep, w)

def AvoidTree4.querySteps (t : AvoidTree4) (q : Quad) : Nat :=
  match t with
  | .empty => 1
  | .node rep _ c0 c1 c2 c3 =>
    if q.memB rep.a then 1 + c0.querySteps q
    else if q.memB rep.b then 1 + c1.querySteps q
    else if q.memB rep.c then 1 + c2.querySteps q
    else if q.memB rep.d then 1 + c3.querySteps q
    else 1

def AvoidTree4.depth : AvoidTree4 → Nat
  | .empty => 0
  | .node _ _ c0 c1 c2 c3 =>
    1 + max (max c0.depth c1.depth) (max c2.depth c3.depth)

def AvoidTree4.size : AvoidTree4 → Nat
  | .empty => 0
  | .node _ _ c0 c1 c2 c3 => 1 + c0.size + c1.size + c2.size + c3.size

theorem AvoidTree4.query_sound (t : AvoidTree4) (q : Quad) {rep : Quad} {w : Int}
    (h : t.query q = some (rep, w)) : rep.disjoint q := by
  induction t with
  | empty => simp [AvoidTree4.query] at h
  | node r rw c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [AvoidTree4.query] at h
    split at h
    · exact ih0 h
    · split at h
      · exact ih1 h
      · split at h
        · exact ih2 h
        · split at h
          · exact ih3 h
          · injection h with hpair
            have hr : r = rep := congrArg Prod.fst hpair
            subst hr
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro hm; exact ‹¬(q.memB r.a = true)› ((Quad.memB_iff q r.a).mpr hm)
            · intro hm; exact ‹¬(q.memB r.b = true)› ((Quad.memB_iff q r.b).mpr hm)
            · intro hm; exact ‹¬(q.memB r.c = true)› ((Quad.memB_iff q r.c).mpr hm)
            · intro hm; exact ‹¬(q.memB r.d = true)› ((Quad.memB_iff q r.d).mpr hm)

theorem AvoidTree4.querySteps_le (t : AvoidTree4) (q : Quad) :
    t.querySteps q ≤ t.depth + 1 := by
  induction t with
  | empty => simp [AvoidTree4.querySteps, AvoidTree4.depth]
  | node r _ c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [AvoidTree4.querySteps, AvoidTree4.depth]
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · omega

theorem AvoidTree4.size_bound (t : AvoidTree4) :
    3 * t.size + 1 ≤ 4 ^ t.depth := by
  induction t with
  | empty => simp [AvoidTree4.size, AvoidTree4.depth]
  | node _ _ c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [AvoidTree4.size, AvoidTree4.depth]
    let m := max (max c0.depth c1.depth) (max c2.depth c3.depth)
    have h0 : 4 ^ c0.depth ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 4 ^ c1.depth ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 ^ c2.depth ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 4 ^ c3.depth ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 4 ^ (1 + m) = 4 * 4 ^ m := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    change 3 * (1 + c0.size + c1.size + c2.size + c3.size) + 1 ≤ 4 ^ (1 + m)
    omega

theorem AvoidTree4.depth4_bounds (t : AvoidTree4) (hd : t.depth ≤ 5) (q : Quad) :
    t.querySteps q ≤ 6 ∧ t.size ≤ 341 := by
  have hq := t.querySteps_le q
  have hs := t.size_bound
  have hpow : 4 ^ t.depth ≤ 4 ^ 5 := Nat.pow_le_pow_right (by omega) hd
  constructor <;> omega

end QuotientRM.Ext
