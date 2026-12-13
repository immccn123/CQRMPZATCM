/-
  Lemma 2: Online Weight-Ordered Monien Depth-3 Avoidance-Tree Buckets
  Paper: "Coset-Quotient Reed-Muller Projection for Zero-Ancilla T-Count Minimization"

  Models `AvoidNode`, `insert_avoid`, and `query_avoid` from `src/quotient_rm24.rs`
  and proves:
    (1) Worst-case node count ≤ 40 per bucket (`avoidTree_nodeCount_le_40`),
    (2) Worst-case query visits ≤ 4 (`avoidTree_queryVisits_le_4`),
    (3) Worst-case insert visits ≤ 40 (`avoidTree_insertVisits_le_40`),
    (4) Exact soundness, completeness, and minimum-weight optimality for any
        non-decreasing weight-ordered insertion stream (`avoidTree_exact_optimal`).

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero custom axioms.
-/

namespace QuotientRM

/-- A 3-element triple of active coset indices. -/
structure Triple (α : Type) where
  e0 : α
  e1 : α
  e2 : α
  deriving DecidableEq, Repr

def Triple.mem [DecidableEq α] (x : α) (t : Triple α) : Prop :=
  x = t.e0 ∨ x = t.e1 ∨ x = t.e2

instance [DecidableEq α] (x : α) (t : Triple α) : Decidable (Triple.mem x t) :=
  inferInstanceAs (Decidable (x = t.e0 ∨ x = t.e1 ∨ x = t.e2))

def Triple.disjoint [DecidableEq α] (a b : Triple α) : Prop :=
  ¬a.mem b.e0 ∧ ¬a.mem b.e1 ∧ ¬a.mem b.e2

instance [DecidableEq α] (a b : Triple α) : Decidable (Triple.disjoint a b) :=
  inferInstanceAs (Decidable (¬a.mem b.e0 ∧ ¬a.mem b.e1 ∧ ¬a.mem b.e2))

theorem Triple.disjoint_symm [DecidableEq α] {a b : Triple α} :
    a.disjoint b → b.disjoint a := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  intro ⟨h0, h1, h2⟩
  unfold Triple.disjoint Triple.mem at *
  simp only [] at *
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases h with rfl | rfl | rfl <;>
    first | exact h0 (Or.inl rfl) | exact h0 (Or.inr (Or.inl rfl)) | exact h0 (Or.inr (Or.inr rfl))
          | exact h1 (Or.inl rfl) | exact h1 (Or.inr (Or.inl rfl)) | exact h1 (Or.inr (Or.inr rfl))
          | exact h2 (Or.inl rfl) | exact h2 (Or.inr (Or.inl rfl)) | exact h2 (Or.inr (Or.inr rfl))

def Triple.avoids [DecidableEq α] (t : Triple α) (A : List α) : Prop :=
  ∀ x ∈ A, ¬t.mem x

/-- Ternary Monien Avoidance Tree (exact functional model of `AvoidNode` in `src/quotient_rm24.rs`). -/
inductive AvoidTree (α : Type) where
  | empty : AvoidTree α
  | node (rep : Triple α) (c0 c1 c2 : AvoidTree α) : AvoidTree α

/-- Remaining depth budget `rem` starts at 3 at the root (depth 0 -> rem 3, ..., depth 3 -> rem 0). -/
def AvoidTree.insert [DecidableEq α] : Nat → AvoidTree α → Triple α → AvoidTree α
  | _, .empty, t => .node t .empty .empty .empty
  | 0, .node r c0 c1 c2, _ => .node r c0 c1 c2
  | rem + 1, .node r c0 c1 c2, t =>
      let c0' := if ¬t.mem r.e0 then AvoidTree.insert rem c0 t else c0
      let c1' := if ¬t.mem r.e1 then AvoidTree.insert rem c1 t else c1
      let c2' := if ¬t.mem r.e2 then AvoidTree.insert rem c2 t else c2
      .node r c0' c1' c2'

def AvoidTree.query [DecidableEq α] : AvoidTree α → Triple α → Option (Triple α)
  | .empty, _ => none
  | .node r c0 c1 c2, q =>
      if q.mem r.e0 then AvoidTree.query c0 q
      else if q.mem r.e1 then AvoidTree.query c1 q
      else if q.mem r.e2 then AvoidTree.query c2 q
      else some r

/-- Build a bucket by inserting a stream of triples from left to right (non-decreasing weight order). -/
def AvoidTree.buildStream [DecidableEq α] (ts : List (Triple α)) : AvoidTree α :=
  ts.foldl (fun tr t => AvoidTree.insert 3 tr t) .empty

/-! ### Part 1: Deterministic O(1) Complexity Bounds (Nodes ≤ 40, Query ≤ 4, Insert ≤ 40) -/

def AvoidTree.nodeCount : AvoidTree α → Nat
  | .empty => 0
  | .node _ c0 c1 c2 => 1 + c0.nodeCount + c1.nodeCount + c2.nodeCount

def AvoidTree.depth : AvoidTree α → Nat
  | .empty => 0
  | .node _ c0 c1 c2 => 1 + max c0.depth (max c1.depth c2.depth)

def AvoidTree.queryVisits [DecidableEq α] : AvoidTree α → Triple α → Nat
  | .empty, _ => 0
  | .node r c0 c1 c2, q =>
      if q.mem r.e0 then 1 + c0.queryVisits q
      else if q.mem r.e1 then 1 + c1.queryVisits q
      else if q.mem r.e2 then 1 + c2.queryVisits q
      else 1

def AvoidTree.insertVisits [DecidableEq α] : Nat → AvoidTree α → Triple α → Nat
  | _, .empty, _ => 1
  | 0, .node _ _ _ _, _ => 1
  | rem + 1, .node r c0 c1 c2, t =>
      1 +
      (if ¬t.mem r.e0 then AvoidTree.insertVisits rem c0 t else 0) +
      (if ¬t.mem r.e1 then AvoidTree.insertVisits rem c1 t else 0) +
      (if ¬t.mem r.e2 then AvoidTree.insertVisits rem c2 t else 0)

def maxNodes : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 3 * maxNodes k

theorem maxNodes_3 : maxNodes 3 = 40 := rfl

theorem insert_depth_le [DecidableEq α] :
    ∀ (rem : Nat) (tr : AvoidTree α) (t : Triple α),
      tr.depth ≤ rem + 1 → (AvoidTree.insert rem tr t).depth ≤ rem + 1
  | _, .empty, _, _ => by simp [AvoidTree.insert, AvoidTree.depth]
  | 0, .node _ _ _ _, _, h => h
  | rem + 1, .node r c0 c1 c2, t, h => by
      simp only [AvoidTree.depth] at h
      have h0 : c0.depth ≤ rem + 1 := by omega
      have h1 : c1.depth ≤ rem + 1 := by omega
      have h2 : c2.depth ≤ rem + 1 := by omega
      simp only [AvoidTree.insert, AvoidTree.depth]
      have ih0 : (if ¬t.mem r.e0 then AvoidTree.insert rem c0 t else c0).depth ≤ rem + 1 := by
        split
        · exact insert_depth_le rem c0 t h0
        · exact h0
      have ih1 : (if ¬t.mem r.e1 then AvoidTree.insert rem c1 t else c1).depth ≤ rem + 1 := by
        split
        · exact insert_depth_le rem c1 t h1
        · exact h1
      have ih2 : (if ¬t.mem r.e2 then AvoidTree.insert rem c2 t else c2).depth ≤ rem + 1 := by
        split
        · exact insert_depth_le rem c2 t h2
        · exact h2
      omega

theorem nodeCount_le_maxNodes :
    ∀ (rem : Nat) (tr : AvoidTree α), tr.depth ≤ rem + 1 → tr.nodeCount ≤ maxNodes rem
  | _, .empty, _ => by simp [AvoidTree.nodeCount]
  | 0, .node _ c0 c1 c2, h => by
      simp only [AvoidTree.depth] at h
      have h0 : c0.depth = 0 := by omega
      have h1 : c1.depth = 0 := by omega
      have h2 : c2.depth = 0 := by omega
      cases c0 <;> cases c1 <;> cases c2 <;> simp [AvoidTree.depth, AvoidTree.nodeCount, maxNodes] at h0 h1 h2 ⊢
  | rem + 1, .node _ c0 c1 c2, h => by
      simp only [AvoidTree.depth] at h
      have ih0 := nodeCount_le_maxNodes rem c0 (by omega)
      have ih1 := nodeCount_le_maxNodes rem c1 (by omega)
      have ih2 := nodeCount_le_maxNodes rem c2 (by omega)
      simp only [AvoidTree.nodeCount, maxNodes]
      omega

theorem queryVisits_le_depth [DecidableEq α] :
    ∀ (tr : AvoidTree α) (q : Triple α), tr.queryVisits q ≤ tr.depth
  | .empty, _ => by simp [AvoidTree.queryVisits, AvoidTree.depth]
  | .node r c0 c1 c2, q => by
      simp only [AvoidTree.queryVisits, AvoidTree.depth]
      split
      · have := queryVisits_le_depth c0 q; omega
      · split
        · have := queryVisits_le_depth c1 q; omega
        · split
          · have := queryVisits_le_depth c2 q; omega
          · omega

theorem insertVisits_le_maxNodes [DecidableEq α] :
    ∀ (rem : Nat) (tr : AvoidTree α) (t : Triple α),
      AvoidTree.insertVisits rem tr t ≤ maxNodes rem
  | _, .empty, _ => by
      cases ‹Nat› <;> simp [AvoidTree.insertVisits, maxNodes]
      all_goals omega
  | 0, .node _ _ _ _, _ => by simp [AvoidTree.insertVisits, maxNodes]
  | rem + 1, .node r c0 c1 c2, t => by
      simp only [AvoidTree.insertVisits, maxNodes]
      have h0 := insertVisits_le_maxNodes rem c0 t
      have h1 := insertVisits_le_maxNodes rem c1 t
      have h2 := insertVisits_le_maxNodes rem c2 t
      split <;> split <;> split <;> omega

theorem buildStream_depth_le_4 [DecidableEq α] (ts : List (Triple α)) :
    (AvoidTree.buildStream ts).depth ≤ 4 := by
  unfold AvoidTree.buildStream
  suffices ∀ (acc : AvoidTree α) (xs : List (Triple α)),
      acc.depth ≤ 4 → (xs.foldl (fun tr t => AvoidTree.insert 3 tr t) acc).depth ≤ 4 by
    exact this .empty ts (by simp [AvoidTree.depth])
  intro acc xs
  induction xs generalizing acc with
  | nil => intro h; exact h
  | cons x xs ih =>
      intro h
      exact ih (AvoidTree.insert 3 acc x) (insert_depth_le 3 acc x h)

/-- Lemma 2(i): Query visits at most 4 nodes in worst-case deterministic O(1) time. -/
theorem avoidTree_queryVisits_le_4 [DecidableEq α] (ts : List (Triple α)) (q : Triple α) :
    (AvoidTree.buildStream ts).queryVisits q ≤ 4 :=
  Nat.le_trans (queryVisits_le_depth _ q) (buildStream_depth_le_4 ts)

/-- Lemma 2(ii): Each bucket stores at most 40 nodes (O(1) space) and every insert visits ≤ 40 nodes. -/
theorem avoidTree_nodeCount_le_40 [DecidableEq α] (ts : List (Triple α)) :
    (AvoidTree.buildStream ts).nodeCount ≤ 40 :=
  nodeCount_le_maxNodes 3 (AvoidTree.buildStream ts) (buildStream_depth_le_4 ts)

theorem avoidTree_insertVisits_le_40 [DecidableEq α] (tr : AvoidTree α) (t : Triple α) :
    AvoidTree.insertVisits 3 tr t ≤ 40 :=
  insertVisits_le_maxNodes 3 tr t

/-! ### Part 2: Exact Soundness, Completeness, and Minimum-Weight Optimality -/

/-- Exact subtree invariant at remaining depth `rem` with ancestor forbidden list `A`
    after inserting stream `ts` in non-decreasing weight order. -/
def ValidAt [DecidableEq α] (w : Triple α → Int) :
    Nat → List α → List (Triple α) → AvoidTree α → Prop
  | _, A, ts, .empty => ∀ t ∈ ts, ¬t.avoids A
  | 0, A, ts, .node r _ _ _ =>
      r ∈ ts ∧ r.avoids A ∧ (∀ t ∈ ts, t.avoids A → w r ≤ w t)
  | rem' + 1, A, ts, .node r c0 c1 c2 =>
      r ∈ ts ∧ r.avoids A ∧ (∀ t ∈ ts, t.avoids A → w r ≤ w t) ∧
      ValidAt w rem' (r.e0 :: A) ts c0 ∧
      ValidAt w rem' (r.e1 :: A) ts c1 ∧
      ValidAt w rem' (r.e2 :: A) ts c2

/-- Helper: appending a triple `t` that does NOT avoid `B` preserves `ValidAt` unchanged. -/
theorem validAt_append_nonavoid [DecidableEq α] (w : Triple α → Int) (t : Triple α) :
    ∀ (k : Nat) (B : List α) (ts : List (Triple α)) (sub : AvoidTree α),
      ValidAt w k B ts sub → ¬t.avoids B → ValidAt w k B (ts ++ [t]) sub
  | _, B, ts, .empty, hsub, hnot => by
      simp only [ValidAt] at hsub ⊢
      intro u hu huAv
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hsub u hu huAv
      · exact hnot huAv
  | 0, B, ts, .node rr s0 s1 s2, hsub, hnot => by
      rcases hsub with ⟨hrm, hra, hrmin⟩
      refine ⟨List.mem_append_left [t] hrm, hra, ?_⟩
      intro u hu huAv
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hrmin u hu huAv
      · exact False.elim (hnot huAv)
  | k + 1, B, ts, .node rr s0 s1 s2, hsub, hnot => by
      rcases hsub with ⟨hrm, hra, hrmin, hs0, hs1, hs2⟩
      have liftNot : ∀ e, ¬t.avoids (e :: B) :=
        fun e h => hnot (fun x hx => h x (List.mem_cons_of_mem e hx))
      refine ⟨List.mem_append_left [t] hrm, hra, ?_,
        validAt_append_nonavoid w t k _ ts s0 hs0 (liftNot _),
        validAt_append_nonavoid w t k _ ts s1 hs1 (liftNot _),
        validAt_append_nonavoid w t k _ ts s2 hs2 (liftNot _)⟩
      intro u hu huAv
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hrmin u hu huAv
      · exact False.elim (hnot huAv)

theorem validAt_insert [DecidableEq α] (w : Triple α → Int) :
    ∀ (rem : Nat) (A : List α) (ts : List (Triple α)) (tr : AvoidTree α) (t : Triple α),
      ValidAt w rem A ts tr →
      (∀ u ∈ ts, w u ≤ w t) →
      t.avoids A →
      ValidAt w rem A (ts ++ [t]) (AvoidTree.insert rem tr t)
  | 0, A, ts, .empty, t, hV, _, hAv => by
      simp only [AvoidTree.insert, ValidAt]
      refine ⟨by simp, hAv, ?_⟩
      intro u hu huAv
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact False.elim (hV u hu huAv)
      · exact Int.le_refl _
  | rem' + 1, A, ts, .empty, t, hV, _, hAv => by
      simp only [AvoidTree.insert, ValidAt]
      refine ⟨by simp, hAv, ?_, ?_, ?_, ?_⟩
      · intro u hu huAv
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact False.elim (hV u hu huAv)
        · exact Int.le_refl _
      · intro u hu huAv
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hV u hu (fun x hx => huAv x (List.mem_cons_of_mem _ hx))
        · exact huAv _ List.mem_cons_self (Or.inl rfl)
      · intro u hu huAv
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hV u hu (fun x hx => huAv x (List.mem_cons_of_mem _ hx))
        · exact huAv _ List.mem_cons_self (Or.inr (Or.inl rfl))
      · intro u hu huAv
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hV u hu (fun x hx => huAv x (List.mem_cons_of_mem _ hx))
        · exact huAv _ List.mem_cons_self (Or.inr (Or.inr rfl))
  | 0, A, ts, .node r c0 c1 c2, t, hV, hMono, _ => by
      rcases hV with ⟨hrMem, hrAv, hrMin⟩
      simp only [AvoidTree.insert, ValidAt]
      refine ⟨List.mem_append_left [t] hrMem, hrAv, ?_⟩
      intro u hu huAv
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hrMin u hu huAv
      · exact hMono r hrMem
  | rem' + 1, A, ts, .node r c0 c1 c2, t, hV, hMono, hAv => by
      rcases hV with ⟨hrMem, hrAv, hrMin, hc0, hc1, hc2⟩
      simp only [AvoidTree.insert, ValidAt]
      refine ⟨List.mem_append_left [t] hrMem, hrAv, ?_, ?_, ?_, ?_⟩
      · intro u hu huAv
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hrMin u hu huAv
        · exact hMono r hrMem
      · by_cases hm : ¬t.mem r.e0
        · simp only [hm]
          have hAv' : t.avoids (r.e0 :: A) := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hm; exact hAv x hx
          exact validAt_insert w rem' (r.e0 :: A) ts c0 t hc0 hMono hAv'
        · simp only [hm]
          exact validAt_append_nonavoid w t rem' (r.e0 :: A) ts c0 hc0 (fun h => hm (h r.e0 List.mem_cons_self))
      · by_cases hm : ¬t.mem r.e1
        · simp only [hm]
          have hAv' : t.avoids (r.e1 :: A) := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hm; exact hAv x hx
          exact validAt_insert w rem' (r.e1 :: A) ts c1 t hc1 hMono hAv'
        · simp only [hm]
          exact validAt_append_nonavoid w t rem' (r.e1 :: A) ts c1 hc1 (fun h => hm (h r.e1 List.mem_cons_self))
      · by_cases hm : ¬t.mem r.e2
        · simp only [hm]
          have hAv' : t.avoids (r.e2 :: A) := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hm; exact hAv x hx
          exact validAt_insert w rem' (r.e2 :: A) ts c2 t hc2 hMono hAv'
        · simp only [hm]
          exact validAt_append_nonavoid w t rem' (r.e2 :: A) ts c2 hc2 (fun h => hm (h r.e2 List.mem_cons_self))

/-- Build invariant over a weight-sorted stream `ts` (`List.Pairwise (fun a b => w a ≤ w b)`). -/
theorem validAt_buildStream [DecidableEq α] (w : Triple α → Int) (ts : List (Triple α))
    (hSorted : List.Pairwise (fun a b => w a ≤ w b) ts) :
    ValidAt w 3 [] ts (AvoidTree.buildStream ts) := by
  unfold AvoidTree.buildStream
  suffices ∀ (pref suff : List (Triple α)) (acc : AvoidTree α),
      ValidAt w 3 [] pref acc →
      List.Pairwise (fun a b => w a ≤ w b) (pref ++ suff) →
      ValidAt w 3 [] (pref ++ suff) (suff.foldl (fun tr t => AvoidTree.insert 3 tr t) acc) by
    simpa using this [] ts .empty (by intro t ht; cases ht) hSorted
  intro pref suff
  induction suff generalizing pref with
  | nil =>
      intro acc hV _
      simpa using hV
  | cons x xs ih =>
      intro acc hV hP
      have hMono : ∀ u ∈ pref, w u ≤ w x := by
        have hp' := List.pairwise_append.mp hP
        intro u hu
        exact hp'.2.2 u hu x List.mem_cons_self
      have hV' : ValidAt w 3 [] (pref ++ [x]) (AvoidTree.insert 3 acc x) :=
        validAt_insert w 3 [] pref acc x hV hMono (fun _ h => by cases h)
      have hEq : (pref ++ [x]) ++ xs = pref ++ (x :: xs) := by simp
      rw [← hEq] at hP ⊢
      exact ih (pref ++ [x]) (AvoidTree.insert 3 acc x) hV' hP

/-- Helper: if `A` has `d` distinct elements all inside the 3-element set `q` (`d + rem = 3`),
    then `rem = 0` forces every element of `q` to belong to `A`! -/
theorem nodup_sub_triple_full [DecidableEq α] (q : Triple α) (A : List α)
    (hNodup : A.Nodup) (hSub : ∀ x ∈ A, q.mem x) (hLen : A.length ≥ 3) :
    q.e0 ∈ A ∧ q.e1 ∈ A ∧ q.e2 ∈ A := by
  -- Any list with Nodup and elements in {q.e0, q.e1, q.e2} has length ≤ |{q.e0, q.e1, q.e2}| ≤ 3.
  -- If one of q.e0, q.e1, q.e2 were missing, all elements of A would lie in a 2-element list,
  -- forcing A.length ≤ 2, contradicting hLen ≥ 3.
  have sub_len_le : ∀ (L M : List α), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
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
          have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
        have := ih (M.erase a) hnd.2 hsub'
        simp only [List.length_cons]
        omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : q.e0 ∈ A
    · exact h0
    · have h2 : A.length ≤ [q.e1, q.e2].length := sub_len_le A [q.e1, q.e2] hNodup (fun x hx => by
        rcases hSub x hx with rfl | rfl | rfl
        · exact False.elim (h0 hx)
        · simp
        · simp)
      simp at h2; omega
  · by_cases h1 : q.e1 ∈ A
    · exact h1
    · have h2 : A.length ≤ [q.e0, q.e2].length := sub_len_le A [q.e0, q.e2] hNodup (fun x hx => by
        rcases hSub x hx with rfl | rfl | rfl
        · simp
        · exact False.elim (h1 hx)
        · simp)
      simp at h2; omega
  · by_cases h2_in : q.e2 ∈ A
    · exact h2_in
    · have h2 : A.length ≤ [q.e0, q.e1].length := sub_len_le A [q.e0, q.e1] hNodup (fun x hx => by
        rcases hSub x hx with rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (h2_in hx))
      simp at h2; omega

theorem query_validAt [DecidableEq α] (w : Triple α → Int) :
    ∀ (rem : Nat) (A : List α) (ts : List (Triple α)) (tr : AvoidTree α) (q : Triple α),
      ValidAt w rem A ts tr →
      A.Nodup →
      (∀ x ∈ A, q.mem x) →
      A.length + rem = 3 →
      match tr.query q with
      | none => ∀ t ∈ ts, ¬t.disjoint q
      | some r => r ∈ ts ∧ r.disjoint q ∧ ∀ t ∈ ts, t.disjoint q → w r ≤ w t
  | _, A, ts, .empty, q, hV, _, hSub, _ => by
      simp only [AvoidTree.query]
      simp only [ValidAt] at hV
      intro t ht hdisj
      apply hV t ht
      intro x hx
      rcases hSub x hx with rfl | rfl | rfl
      · exact hdisj.1
      · exact hdisj.2.1
      · exact hdisj.2.2
  | 0, A, ts, .node r c0 c1 c2, q, hV, hNodup, hSub, hSum => by
      rcases hV with ⟨hrMem, hrAv, hrMin⟩
      have hFull := nodup_sub_triple_full q A hNodup hSub (by omega)
      have h0 : ¬q.mem r.e0 := fun hm => by
        rcases hm with h | h | h
        · exact hrAv q.e0 hFull.1 (h ▸ Or.inl rfl)
        · exact hrAv q.e1 hFull.2.1 (h ▸ Or.inl rfl)
        · exact hrAv q.e2 hFull.2.2 (h ▸ Or.inl rfl)
      have h1 : ¬q.mem r.e1 := fun hm => by
        rcases hm with h | h | h
        · exact hrAv q.e0 hFull.1 (h ▸ Or.inr (Or.inl rfl))
        · exact hrAv q.e1 hFull.2.1 (h ▸ Or.inr (Or.inl rfl))
        · exact hrAv q.e2 hFull.2.2 (h ▸ Or.inr (Or.inl rfl))
      have h2 : ¬q.mem r.e2 := fun hm => by
        rcases hm with h | h | h
        · exact hrAv q.e0 hFull.1 (h ▸ Or.inr (Or.inr rfl))
        · exact hrAv q.e1 hFull.2.1 (h ▸ Or.inr (Or.inr rfl))
        · exact hrAv q.e2 hFull.2.2 (h ▸ Or.inr (Or.inr rfl))
      simp only [AvoidTree.query, h0, h1, h2, ↓reduceIte]
      refine ⟨hrMem, Triple.disjoint_symm ⟨h0, h1, h2⟩, ?_⟩
      intro t ht htDisj
      apply hrMin t ht
      intro x hx
      rcases hSub x hx with rfl | rfl | rfl
      · exact htDisj.1
      · exact htDisj.2.1
      · exact htDisj.2.2
  | rem' + 1, A, ts, .node r c0 c1 c2, q, hV, hNodup, hSub, hSum => by
      rcases hV with ⟨hrMem, hrAv, hrMin, hc0, hc1, hc2⟩
      simp only [AvoidTree.query]
      by_cases h0 : q.mem r.e0
      · simp only [h0, ↓reduceIte]
        have hr0_not : r.e0 ∉ A := fun h => hrAv r.e0 h (Or.inl rfl)
        exact query_validAt w rem' (r.e0 :: A) ts c0 q hc0
          (List.nodup_cons.mpr ⟨hr0_not, hNodup⟩)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h0; exact hSub x hx)
          (by simp; omega)
      · simp only [h0, ↓reduceIte]
        by_cases h1 : q.mem r.e1
        · simp only [h1, ↓reduceIte]
          have hr1_not : r.e1 ∉ A := fun h => hrAv r.e1 h (Or.inr (Or.inl rfl))
          exact query_validAt w rem' (r.e1 :: A) ts c1 q hc1
            (List.nodup_cons.mpr ⟨hr1_not, hNodup⟩)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h1; exact hSub x hx)
            (by simp; omega)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : q.mem r.e2
          · simp only [h2, ↓reduceIte]
            have hr2_not : r.e2 ∉ A := fun h => hrAv r.e2 h (Or.inr (Or.inr rfl))
            exact query_validAt w rem' (r.e2 :: A) ts c2 q hc2
              (List.nodup_cons.mpr ⟨hr2_not, hNodup⟩)
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h2; exact hSub x hx)
              (by simp; omega)
          · simp only [h2, ↓reduceIte]
            refine ⟨hrMem, Triple.disjoint_symm ⟨h0, h1, h2⟩, ?_⟩
            intro t ht htDisj
            apply hrMin t ht
            intro x hx
            rcases hSub x hx with rfl | rfl | rfl
            · exact htDisj.1
            · exact htDisj.2.1
            · exact htDisj.2.2

/-- Lemma 2 (Main Theorem): For ANY non-decreasing weight-ordered stream `ts` and query triple `q`,
    `AvoidTree.query (AvoidTree.buildStream ts) q` is sound, complete, and globally minimum-weight! -/
theorem avoidTree_exact_optimal [DecidableEq α] (w : Triple α → Int) (ts : List (Triple α))
    (hSorted : List.Pairwise (fun a b => w a ≤ w b) ts) (q : Triple α) :
    match (AvoidTree.buildStream ts).query q with
    | none => ∀ t ∈ ts, ¬t.disjoint q
    | some r => r ∈ ts ∧ r.disjoint q ∧ ∀ t ∈ ts, t.disjoint q → w r ≤ w t :=
  query_validAt w 3 [] ts (AvoidTree.buildStream ts) q
    (validAt_buildStream w ts hSorted) List.nodup_nil (fun _ h => by cases h) rfl

end QuotientRM
