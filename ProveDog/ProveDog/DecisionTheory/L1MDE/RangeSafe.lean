/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Defs.LinearOrder

/-!
# Cor-Safe (a), (b) and (c), the safe depth limits of range partitioning: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe. Of the three layers (definitions, statements, proofs), this is the proof layer. The one
definition, `cutDepth`, lives in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe`, and each of
the theorems below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RangeSafe`, which this module never imports. It imports the Defs
layers of this module and of MergeWalk (for `SafeDepth`), CountMap (for `CountMap` and `AtDepth`) and Labels; the proof
module of FindSubtree, for its frozen theorem `truncate_of_ancOrSelf` (cited by its full name: the Statements' `open`
line does not open FindSubtree's namespace); the proof module of Labels, for its frozen theorems `subtree_contiguous`,
`join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`, `eq_of_ancOrSelf_of_length_le` and
`strictLeft_not_nested`, cited, never re-proved; and exactly the Statements' five Mathlib files (no tactic file: every
tactic used here is Lean core's). No theorem of MergeWalk or CountMap is cited, so their proof modules are not imported.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/RangeSafe.lean`
(namespace `ProveDog.L1MDE.RangeSafe`, importing `IasCert.L1MDE.FindSubtree`), with `IasCert.L1MDE.Labels`,
`IasCert.L1MDE.CountMap`, `IasCert.L1MDE.MergeWalk` and `IasCert.L1MDE.FindSubtree` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.DecisionTheory.L1MDE.MergeWalk` and
`ProveDog.DecisionTheory.L1MDE.FindSubtree` (`join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest` and
`strictLeft_not_nested`, MergeWalk's at v4.32, are Labels' here). Every hypothesis is the statement's own. Where a proof
differs from the source's:
- `cutDepth` moved to the Defs layer; the source's header comment is this docstring; the source's fifteen
  `#print axioms` lines become one per Statements theorem (eighteen: `getD_eq`, `pairwise_idx` and `length_le_join`
  added).
- Private helpers (prefix `rangeSafe_`, suffix `_aux`): `rangeSafe_mem_cons_aux` and `rangeSafe_pairwise_cons_aux`
  (core's `List.mem_cons` and `List.pairwise_cons`, one way, as in FindSubtree); `rangeSafe_getElem_mem_aux` (core's
  `List.getElem_mem`) and `rangeSafe_pairwise_getElem_aux` (`List.pairwise_iff_getElem`, one way, by induction), as in
  Pavings; `rangeSafe_exists_getElem_aux` (`List.mem_iff_getElem`, one way, by induction); and
  `rangeSafe_getD_cons_zero_aux`, `rangeSafe_getD_cons_succ_aux` and `rangeSafe_getD_eq_aux` (`List.getD_eq_getElem` by
  induction, as Raise's `raise_getD_eq_aux`). They serve only the direct alternatives of the `first`s below.
- Tactics outside the imports are replaced: `by_contra` by `by_cases` (`part_eq_of_below`) and by a case split on
  `Nat.lt_or_ge` (`join_length_lt_left`, as Raise's `join_length_lt_left`).
- Order lemmas on `ℕ`: `le_total` (`safe_of_cutDepth_le`) becomes `Nat.lt_or_ge`; `le_trans` (`part_eq_of_below`),
  `lt_of_lt_of_le` (`cutDepth_le_D`), `le_of_eq` (`cutDepth_le_of_atDepth`) and `le_rfl` (`safe_cutDepth`) become
  `Nat.le_trans`, `Nat.lt_of_lt_of_le`, `Nat.le_of_eq` and `Nat.le_refl`.
- `cutDepth_le_of_safe` and `cutDepth_le_of_snapped` name the two index bounds `hi1`, `hi2` (as the source's
  `cutDepth_le_D` does) in place of inline `by omega` arguments; `safe_of_cutDepth_le` reads both labels' indices from
  one local `hmem`; `not_safe_of_lt` is a tactic proof of the source's term.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in: `getD_eq`
  (`List.getD_eq_getElem` and the two `simp` steps, now closed by `done`, against the helper); `le_cutDepth`
  (`Finset.le_sup (f := ...)` against the same after `unfold cutDepth`); `pairwise_idx` (`List.pairwise_iff_getElem`
  and `List.pairwise_iff_get` against the helper); `anc_between` (`Nat.eq_or_lt_of_le` against `Nat.lt_or_ge` with
  `Nat.le_antisymm`); `part_eq_of_below` (`rfl` against `simp` at `k = 0`; `Nat.not_succ_le_self` against `omega`);
  `safe_of_cutDepth_le` (`List.mem_iff_getElem` against the helper); `cutDepth_le_of_safe` (`Nat.not_lt`,
  `Nat.le_of_lt_succ` and `simp` against `Nat.lt_or_ge`, `omega` and the helper); `not_safe_of_lt` (`Nat.not_le`
  against `omega`); `cutDepth_le_of_snapped` (`Nat.succ_le_of_lt`, `Nat.not_le` and the `rw` chain, closed by `done`,
  against `Nat.lt_or_ge`, `omega` and `Eq.trans`); `safe_of_factor` (the `rw` chain, split over two lines and closed
  by `done`, against `congrArg`); `cutDepth_le_D` (`Nat.succ_le_of_lt` with `List.getElem_mem` against the helper and
  `omega`).
- `length_le_join`, `safe_iff`, `safe_of_no_boundary` and `safe_of_snapped` are the source's, unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.RangeSafe

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {part : Label → ℕ} {ls : List Label}

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved as in FindSubtree). -/
private theorem rangeSafe_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- Every entry of a list is a member of it (core's `List.getElem_mem`, re-proved as in Pavings). -/
private theorem rangeSafe_getElem_mem_aux {α : Type} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), l[i]'hi ∈ l
  | [], i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, 0, _ => List.Mem.head _
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by
      have h0 : (x :: xs).length = xs.length + 1 := rfl
      omega
    show xs[i]'hi' ∈ x :: xs
    exact List.Mem.tail _ (rangeSafe_getElem_mem_aux xs i hi')

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way, as in Pavings). -/
private theorem rangeSafe_pairwise_cons_aux {α : Type} {R : α → α → Prop} {a : α} {l : List α}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- `Pairwise`, read at two indices (`List.pairwise_iff_getElem`, one way, by induction, as in Pavings). -/
private theorem rangeSafe_pairwise_getElem_aux {α : Type} {R : α → α → Prop} : ∀ (l : List α), l.Pairwise R →
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → R (l[i]'hi) (l[j]'hj)
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, h, i, j, hi, hj, hij => by
    obtain ⟨h1, h2⟩ := rangeSafe_pairwise_cons_aux h
    have hl : (x :: xs).length = xs.length + 1 := rfl
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j =>
      have hj' : j < xs.length := by omega
      cases i with
      | zero =>
        show R x (xs[j]'hj')
        exact h1 _ (rangeSafe_getElem_mem_aux xs j hj')
      | succ i =>
        have hi' : i < xs.length := by omega
        show R (xs[i]'hi') (xs[j]'hj')
        exact rangeSafe_pairwise_getElem_aux xs h2 i j hi' hj' (by omega)

/-- Every member of a list sits at some index below the length (`List.mem_iff_getElem`, one way, by induction). -/
private theorem rangeSafe_exists_getElem_aux {α : Type} {e : α} :
    ∀ (l : List α), e ∈ l → ∃ (i : ℕ) (h : i < l.length), l[i]'h = e
  | [], he => by cases he
  | x :: xs, he => by
    have hl : (x :: xs).length = xs.length + 1 := rfl
    rcases rangeSafe_mem_cons_aux he with h | h
    · have h0 : 0 < (x :: xs).length := by omega
      refine ⟨0, h0, ?_⟩
      show x = e
      exact h.symm
    · obtain ⟨i, hi, hie⟩ := rangeSafe_exists_getElem_aux xs h
      have hi' : i + 1 < (x :: xs).length := by omega
      refine ⟨i + 1, hi', ?_⟩
      show xs[i]'hi = e
      exact hie

/-- The entry at index `0` of `a :: l` is `a` (as Raise's `raise_getD_cons_zero_aux`). -/
private theorem rangeSafe_getD_cons_zero_aux (a : Label) (l : List Label) : (a :: l).getD 0 [] = a := by
  first
  | rfl
  | (simp; done)

/-- The entry at index `i + 1` of `a :: l` is the entry at index `i` of `l` (as Raise's `raise_getD_cons_succ_aux`). -/
private theorem rangeSafe_getD_cons_succ_aux (a : Label) (l : List Label) (i : ℕ) :
    (a :: l).getD (i + 1) [] = l.getD i [] := by
  first
  | rfl
  | (simp; done)

/-- Below the length, `ts.getD i []` is the entry `ts[i]` (the direct proof of `getD_eq`, as Raise's
`raise_getD_eq_aux`). -/
private theorem rangeSafe_getD_eq_aux : ∀ (ts : List Label) (i : ℕ) (hi : i < ts.length), ts.getD i [] = ts[i]
  | [], i, hi => by
    exfalso
    have h' : i < 0 := hi
    omega
  | a :: l, 0, _ => by
    rw [rangeSafe_getD_cons_zero_aux]
    all_goals first | rfl | (simp; done)
  | a :: l, i + 1, hi => by
    have ih := rangeSafe_getD_eq_aux l i (by
      have h' : i + 1 < l.length + 1 := hi
      omega)
    rw [rangeSafe_getD_cons_succ_aux, ih]
    all_goals first | rfl | (simp; done)

/-! ### The theorems of the Statements layer, in its order -/

/-- For `i < ls.length`, `ls.getD i []` is the entry `ls[i]`. -/
theorem getD_eq {i : ℕ} (h : i < ls.length) : ls.getD i [] = ls[i] := by
  first
  | exact List.getD_eq_getElem _ h
  | (simp [h]; done)
  | (simp [List.getD, h]; done)
  | exact rangeSafe_getD_eq_aux ls i h

theorem le_cutDepth {i : ℕ} (hi : i + 1 < ls.length)
    (hp : part (ls[i]'(by omega)) ≠ part ls[i + 1]) :
    (join (ls[i]'(by omega)) ls[i + 1]).length + 1 ≤ cutDepth part ls := by
  have e1 : ls.getD i [] = ls[i]'(by omega) := getD_eq (by omega)
  have e2 : ls.getD (i + 1) [] = ls[i + 1] := getD_eq hi
  have hmem : i ∈ (Finset.range (ls.length - 1)).filter
      fun i => part (ls.getD i []) ≠ part (ls.getD (i + 1) []) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    show part (ls.getD i []) ≠ part (ls.getD (i + 1) [])
    rw [e1, e2]
    exact hp
  have h : (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1 ≤ cutDepth part ls := by
    first
    | exact Finset.le_sup (f := fun i => (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1) hmem
    | (unfold cutDepth
       exact Finset.le_sup (f := fun i => (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1) hmem)
  rw [e1, e2] at h
  exact h

/-- If `ls.Pairwise IsStrictLeftOf`, then `ls[i]` is strictly left of `ls[j]` for all indices `i < j` below `ls.length`.
-/
theorem pairwise_idx (hs : ls.Pairwise IsStrictLeftOf) :
    ∀ (i j : ℕ) (hi : i < ls.length) (hj : j < ls.length), i < j → IsStrictLeftOf ls[i] ls[j] := by
  intro i j hi hj hij
  first
  | exact List.pairwise_iff_getElem.1 hs i j hi hj hij
  | exact List.pairwise_iff_get.1 hs ⟨i, hi⟩ ⟨j, hj⟩ hij
  | exact rangeSafe_pairwise_getElem_aux ls hs i j hi hj hij

/-- Between two labels below `u`, every label of the sorted list is below `u` (`Labels.subtree_contiguous`). -/
theorem anc_between (hs : ls.Pairwise IsStrictLeftOf) {u : Label} {a b j : ℕ} (hb : b < ls.length)
    (haj : a ≤ j) (hjb : j ≤ b) (ha' : AncOrSelf u (ls[a]'(by omega))) (hb' : AncOrSelf u ls[b]) :
    AncOrSelf u (ls[j]'(by omega)) := by
  first
  | (rcases Nat.eq_or_lt_of_le haj with rfl | haj'
     · exact ha'
     rcases Nat.eq_or_lt_of_le hjb with rfl | hjb'
     · exact hb'
     exact subtree_contiguous (pairwise_idx hs) haj' hjb' hb ha' hb')
  | (rcases Nat.lt_or_ge a j with haj' | hja
     · rcases Nat.lt_or_ge j b with hjb' | hbj
       · exact subtree_contiguous (pairwise_idx hs) haj' hjb' hb ha' hb'
       · obtain rfl : j = b := Nat.le_antisymm hjb hbj
         exact hb'
     · obtain rfl : a = j := Nat.le_antisymm haj hja
       exact ha')

/-- A common ancestor-or-self of two labels is no deeper than their join. -/
theorem length_le_join {u x y : Label} (hx : AncOrSelf u x) (hy : AncOrSelf u y) : u.length ≤ (join x y).length :=
  (join_greatest hx hy).1

/-- Walking right from `ls[a]` under a node of depth at least `delta`, no boundary is crossed. -/
theorem part_eq_of_below (hs : ls.Pairwise IsStrictLeftOf) {δ : ℕ} (hδ : cutDepth part ls ≤ δ) {u : Label}
    (hu : δ ≤ u.length) {a : ℕ} (ha : a < ls.length) (hua : AncOrSelf u (ls[a]'ha)) :
    ∀ k : ℕ, ∀ hk : a + k < ls.length, AncOrSelf u (ls[a + k]'hk) → part (ls[a]'ha) = part (ls[a + k]'hk) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    first
    | rfl
    | (simp; done)
  | succ k ih =>
    intro hk hu'
    have hk' : a + k < ls.length := by omega
    have huk : AncOrSelf u (ls[a + k]'hk') := anc_between hs hk (by omega) (by omega) hua hu'
    rw [ih hk' huk]
    by_cases hne : part (ls[a + k]'hk') = part (ls[a + (k + 1)]'hk)
    · exact hne
    · exfalso
      have hc : (join (ls[a + k]'hk') (ls[a + k + 1]'(by omega))).length + 1 ≤ cutDepth part ls :=
        le_cutDepth (by omega) hne
      have hj : u.length ≤ (join (ls[a + k]'hk') (ls[a + k + 1]'(by omega))).length := length_le_join huk hu'
      have hlt := Nat.le_trans (Nat.le_trans hc (Nat.le_trans hδ hu)) hj
      first
      | exact absurd hlt (Nat.not_succ_le_self _)
      | omega

/-- **Cor-Safe (b), if.** Every depth limit at least `cutDepth` is safe. -/
theorem safe_of_cutDepth_le (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap}
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} (hδ : cutDepth part ls ≤ δ) : SafeDepth part δ c := by
  have hmem : ∀ l ∈ c.support, ∃ (i : ℕ) (h : i < ls.length), ls[i]'h = l := by
    intro l hl
    first
    | exact List.mem_iff_getElem.1 ((hsupp l).1 hl)
    | exact rangeSafe_exists_getElem_aux ls ((hsupp l).1 hl)
  intro u hu l₁ hl₁ l₂ hl₂ h₁ h₂
  obtain ⟨a, ha, rfl⟩ := hmem l₁ hl₁
  obtain ⟨b, hb, rfl⟩ := hmem l₂ hl₂
  rcases Nat.lt_or_ge a b with hab | hba
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    exact part_eq_of_below hs hδ hu ha h₁ k hb h₂
  · obtain ⟨k, rfl⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
    exact (part_eq_of_below hs hδ hu hb h₂ k ha h₁).symm

/-- **Cor-Safe (b), only if.** A safe depth limit is at least `cutDepth`: the join across a boundary holds labels of
two partitions. -/
theorem cutDepth_le_of_safe {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ}
    (hsafe : SafeDepth part δ c) : cutDepth part ls ≤ δ := by
  unfold cutDepth
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hil, hp⟩ := hi
  have hi1 : i < ls.length := by omega
  have hi2 : i + 1 < ls.length := by omega
  have e1 : ls.getD i [] = ls[i]'hi1 := getD_eq hi1
  have e2 : ls.getD (i + 1) [] = ls[i + 1]'hi2 := getD_eq hi2
  show (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1 ≤ δ
  rw [e1, e2] at hp ⊢
  first
  | (refine Nat.not_lt.1 fun hlt => hp ?_
     exact hsafe _ (Nat.le_of_lt_succ hlt) _ ((hsupp _).2 (by simp)) _ ((hsupp _).2 (by simp))
       (join_ancOrSelf_left _ _) (join_ancOrSelf_right _ _))
  | (rcases Nat.lt_or_ge δ ((join (ls[i]'hi1) (ls[i + 1]'hi2)).length + 1) with hlt | hge
     · exfalso
       have hd : δ ≤ (join (ls[i]'hi1) (ls[i + 1]'hi2)).length := by omega
       exact hp (hsafe _ hd _ ((hsupp _).2 (rangeSafe_getElem_mem_aux ls i hi1)) _
         ((hsupp _).2 (rangeSafe_getElem_mem_aux ls (i + 1) hi2)) (join_ancOrSelf_left _ _)
         (join_ancOrSelf_right _ _))
     · exact hge)

/-- **Cor-Safe (b).** For range partitioning (any partitioner, read along the sorted list), `delta` is safe exactly
when it exceeds the depth of every boundary's deepest common ancestor. -/
theorem safe_iff (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} :
    SafeDepth part δ c ↔ cutDepth part ls ≤ δ :=
  ⟨cutDepth_le_of_safe hsupp, safe_of_cutDepth_le hs hsupp⟩

/-- `1 + max_i |c_i|` is safe ... -/
theorem safe_cutDepth (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) :
    SafeDepth part (cutDepth part ls) c :=
  safe_of_cutDepth_le hs hsupp (Nat.le_refl _)

/-- ... and no shallower depth limit is. -/
theorem not_safe_of_lt {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} (hδ : δ < cutDepth part ls) :
    ¬ SafeDepth part δ c := by
  intro h
  have h' := cutDepth_le_of_safe hsupp h
  first
  | exact absurd h' (Nat.not_le.2 hδ)
  | omega

/-- With one run (no boundary), every depth limit is safe. -/
theorem safe_of_no_boundary (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    (h1 : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) = part ls[i + 1]) (δ : ℕ) :
    SafeDepth part δ c := by
  apply safe_of_cutDepth_le hs hsupp
  unfold cutDepth
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hil, hp⟩ := hi
  have e1 : ls.getD i [] = ls[i]'(by omega) := getD_eq (by omega)
  have e2 : ls.getD (i + 1) [] = ls[i + 1]'(by omega) := getD_eq (by omega)
  rw [e1, e2] at hp
  exact absurd (h1 i (by omega)) hp

/-- **Cor-Safe (c).** If every boundary falls between the blocks of two different depth-`delta_0` nodes, then
`1 + max_i |c_i| <= delta_0`. -/
theorem cutDepth_le_of_snapped {δ₀ : ℕ}
    (hsnap : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) ≠ part ls[i + 1] →
      truncate δ₀ (ls[i]'(by omega)) ≠ truncate δ₀ ls[i + 1]) :
    cutDepth part ls ≤ δ₀ := by
  unfold cutDepth
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hil, hp⟩ := hi
  have hi1 : i < ls.length := by omega
  have hi2 : i + 1 < ls.length := by omega
  have e1 : ls.getD i [] = ls[i]'hi1 := getD_eq hi1
  have e2 : ls.getD (i + 1) [] = ls[i + 1]'hi2 := getD_eq hi2
  show (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1 ≤ δ₀
  rw [e1, e2] at hp ⊢
  first
  | (refine Nat.succ_le_of_lt (Nat.not_le.1 fun hle => hsnap i (by omega) hp ?_)
     rw [ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hle (join_ancOrSelf_left _ _),
       ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hle (join_ancOrSelf_right _ _)]
     done)
  | (rcases Nat.lt_or_ge (join (ls[i]'hi1) (ls[i + 1]'hi2)).length δ₀ with hlt | hle
     · omega
     · exfalso
       refine hsnap i hi2 hp ?_
       have t1 := ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hle
         (join_ancOrSelf_left (ls[i]'hi1) (ls[i + 1]'hi2))
       have t2 := ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hle
         (join_ancOrSelf_right (ls[i]'hi1) (ls[i + 1]'hi2))
       exact t1.trans t2.symm)

/-- **Cor-Safe (a), general form.** A partitioner that reads only the depth-`delta` ancestor of each stored label makes
`delta` safe. -/
theorem safe_of_factor {c : CountMap} {δ : ℕ} (g : Label → ℕ) (hpart : ∀ l ∈ c.support, part l = g (truncate δ l)) :
    SafeDepth part δ c := by
  intro u hu l₁ hl₁ l₂ hl₂ h₁ h₂
  first
  | (rw [hpart l₁ hl₁, hpart l₂ hl₂, ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hu h₁,
       ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hu h₂]
     done)
  | (have t₁ := ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hu h₁
     have t₂ := ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf hu h₂
     exact (hpart l₁ hl₁).trans ((congrArg g (t₁.trans t₂.symm)).trans (hpart l₂ hl₂).symm))

/-! ### Cor-Safe (c) as safety, and the bound by the depth `D` -/

/-- **Cor-Safe (c), safety.** If every boundary falls between the blocks of two different depth-`delta_0` nodes, then
`delta_0` is safe (through (b): `cutDepth <= delta_0`). -/
theorem safe_of_snapped (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    {δ₀ : ℕ}
    (hsnap : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) ≠ part ls[i + 1] →
      truncate δ₀ (ls[i]'(by omega)) ≠ truncate δ₀ ls[i + 1]) :
    SafeDepth part δ₀ c :=
  safe_of_cutDepth_le hs hsupp (cutDepth_le_of_snapped hsnap)

/-- The join of two labels in strictly left-right order lies strictly above the first: `|join a b| < |a|` (were it
as deep as `a`, it would be `a`, and `a` would lie above `b`). -/
theorem join_length_lt_left {a b : Label} (h : IsStrictLeftOf a b) : (join a b).length < a.length := by
  rcases Nat.lt_or_ge (join a b).length a.length with hlt | hle
  · exact hlt
  · exfalso
    have heq : join a b = a := eq_of_ancOrSelf_of_length_le (join_ancOrSelf_left a b) hle
    have hab : AncOrSelf a b := by
      rw [← heq]
      exact join_ancOrSelf_right a b
    exact (strictLeft_not_nested h).1 hab

/-- **The depth bound.** For sorted labels of depth at most `D`, `1 + max_i |c_i| <= D`: each boundary's deepest
common ancestor `c_i` lies strictly above the labels across it. -/
theorem cutDepth_le_D (hs : ls.Pairwise IsStrictLeftOf) {D : ℕ} (hD : ∀ l ∈ ls, l.length ≤ D) :
    cutDepth part ls ≤ D := by
  unfold cutDepth
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hil, -⟩ := hi
  have hi1 : i < ls.length := by omega
  have hi2 : i + 1 < ls.length := by omega
  have e1 : ls.getD i [] = ls[i]'hi1 := getD_eq hi1
  have e2 : ls.getD (i + 1) [] = ls[i + 1]'hi2 := getD_eq hi2
  show (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1 ≤ D
  rw [e1, e2]
  first
  | exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
      (join_length_lt_left (pairwise_idx hs i (i + 1) hi1 hi2 (by omega)))
      (hD _ (List.getElem_mem hi1)))
  | (have hlt := join_length_lt_left (pairwise_idx hs i (i + 1) hi1 hi2 (by omega))
     have hle := hD _ (rangeSafe_getElem_mem_aux ls i hi1)
     omega)

/-- **Cor-Safe (b) at depth `D`.** When the sorted labels are the support of a count map at depth `D`, the least safe
depth limit `1 + max_i |c_i|` is at most `D`: Thm-Exact's hypothesis `delta <= D` holds at it. -/
theorem cutDepth_le_of_atDepth (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap}
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {D : ℕ} (hc : AtDepth D c) : cutDepth part ls ≤ D :=
  cutDepth_le_D hs fun l hl => Nat.le_of_eq (hc l ((hsupp l).2 hl))

end ProveDog.DecisionTheory.L1MDE.RangeSafe

#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.getD_eq
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.le_cutDepth
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.pairwise_idx
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.anc_between
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.length_le_join
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.part_eq_of_below
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_of_cutDepth_le
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.cutDepth_le_of_safe
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_iff
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_cutDepth
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.not_safe_of_lt
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_of_no_boundary
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.cutDepth_le_of_snapped
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_of_factor
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_of_snapped
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.join_length_lt_left
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.cutDepth_le_D
#print axioms ProveDog.DecisionTheory.L1MDE.RangeSafe.cutDepth_le_of_atDepth
