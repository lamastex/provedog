/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations

/-!
# Lem-Merge, the merge walk and the raising: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk,
minus its generic label lemmas. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`SafeDepth`, `localCounts`, `Alone`, `raise`, `Heavy`, `ConsecHeavy`, `overlapsLast`, `walk`, `WalkInv`,
`emitted`, `mergeOutput`, `walkD`, `WalkInvD`, `raiseD`, `emittedD`, `driverAtoms`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeWalk`,
which this module never imports. It imports the Defs layers of this module and of ThresholdPaving, CountMap and
Labels, the proof modules of ThresholdPaving, CountMap and Labels (for their frozen theorems `leaf_unique`,
`mass_le_mass_truncate`, `parent_truncate`, `mass_eq_apply_of_depth`, `mass_eq_sum`, `mass_add`, `truncate_of_le`,
`truncate_length`, `truncate_of_common`, `ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`,
`ancOrSelf_truncate`, `ancOrSelf_comparable`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`,
`join_eq_of_ancOrSelf`, `strictLeft_not_nested`, `strictLeft_of_ext_right`, `strictLeft_of_ext_left`,
`leftRight_trans`, `ancOrSelf_between` and `pairwise_or_of_mem`, cited, never re-proved), and exactly the Mathlib
files of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/MergeWalk.lean`
(namespace `IasCert.L1MDE.MergeWalk`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap` and
`IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`
and `ProveDog.RegularPaving.ThresholdPaving`. Every hypothesis is the statement's own. Where a proof differs from the
source's:
- The source's generic label lemmas (`ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_comparable`,
  `ancOrSelf_truncate`, `ancOrSelf_iff_suffix`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`,
  `join_eq_of_ancOrSelf`, `strictLeft_not_nested`, `not_nested_total`, `strictLeft_of_ext_right`,
  `strictLeft_of_ext_left`, `pairwise_or_of_mem`) and its instance `Decidable (AncOrSelf a x)` are not here: they moved
  to Labels, and the proofs below cite them. The definitions moved to the Defs layer.
- Private helpers (suffix `_aux`): `merge_truncate_zero_aux` (`truncate 0 l = []`, the source's inline `simp [truncate]`
  kept first, a direct proof from `truncate_length` second; `raised_spec`); the list facts `merge_mem_cons_aux`,
  `merge_mem_head_aux`, `merge_mem_tail_aux`, `merge_mem_singleton_aux`, `merge_pairwise_cons_aux`,
  `merge_pairwise_cons_mk_aux`, `merge_pairwise_singleton_aux` and `merge_pairwise_pair_aux`, which stand for the
  source's `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.mem_singleton` and `List.pairwise_cons`
  (whose argument kinds moved between the Lean pins) and for its `simp` / `simpa` on singleton and pair lists
  (`walk_spec`, `walkD_spec`, `pairHeavy_of_consec`, `lem_merge`, `local_walk_props`); and `merge_overlapsLast_false_aux`,
  `merge_overlapsLast_of_not_aux`, which stand for the source's `simpa [overlapsLast]` (`walk_spec`, `walkD_spec`).
- Tactics outside the imports are replaced: `by_contra` and `push_neg` (`exists_of_mass_pos`, `mass_localCounts`,
  `atom_unique`, `raised_spec`, `walk_spec`, `safeDepth_of_roots`) by `by_cases`, `Nat.eq_zero_or_pos` and
  `Nat.lt_or_ge`; `conv_rhs` (`mass_localCounts`) by a `calc`; `split_ifs` (`local_walk_props`) by
  `Finsupp.filter_apply_pos`; `left` / `right` (`raised_spec`) by `refine Or.inl ?_` / `refine Or.inr ?_`.
- Order lemmas: `not_lt` (`output_eq_leaves`, `raised_spec`) and `not_le` (`walk_spec`) become `omega` or
  `Nat.lt_or_ge`; `lt_of_lt_of_le` (`walk_spec`, `walkD_spec`, `lem_merge`), `le_trans` (`safeDepth_of_roots`) and
  `le_refl` (`raise_props`, `raiseD_props`) become their `Nat.` forms.
- `simpa using` a hypothesis whose type is the goal's up to unfolding `Option.toList` and `++` (`walk_spec`,
  `walkD_spec`, `lem_merge`, `local_walk_props`) becomes a type ascription.
- `raised_spec` (b) states its subset step as a `have` instead of a `rw` with a `?_` hole; `pairHeavy_of_consec` is
  proved by `induction` on the list instead of by the equation compiler (the statement is unchanged);
  `heavy_symm` is a tactic proof of the source's term.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `exists_of_mass_pos` (`simp` closings, `if_neg`, `omega`), `mass_localCounts` (`Finsupp.filter_add_filter_not`,
  then the deprecated `Finsupp.filter_pos_add_filter_neg`, then `Finsupp.ext`; `Finsupp.support_filter` against
  `Finset.mem_filter`), `raise_props` and `raiseD_props` (`dif_pos`), `mass_eq_of_sub` (`simp` against `if_pos`),
  `raised_eq_leaves` (image membership against `Set.mem_image_of_mem`), `consecHeavy_tail` (`h.2` against
  `And.right`), `walk_spec` and `walkD_spec` (the walk's equations by `simp only` against `rfl` / `if_pos` /
  `if_neg`; `trivial` against `True.intro`), `pairHeavy_of_consec` (`hch.1` against `And.left`),
  `mem_support_localCounts` (`rw` against `Finset.mem_filter`), `local_walk_props` (`Finsupp.filter_apply_pos`
  against `Finsupp.filter_apply` with `simp`), and the helpers `merge_truncate_zero_aux`, `merge_pairwise_cons_aux`,
  `merge_pairwise_cons_mk_aux` and the two `overlapsLast` helpers.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeWalk

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step). -/
private theorem merge_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem merge_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem merge_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem merge_mem_tail_aux {α : Type} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem merge_mem_singleton_aux {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  rcases merge_mem_cons_aux h with h1 | h1
  · exact h1
  · cases h1

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem merge_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem merge_pairwise_cons_mk_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.2 ⟨h1, h2⟩

/-- A singleton is strictly left-right sorted. -/
private theorem merge_pairwise_singleton_aux (w : Label) : [w].Pairwise IsStrictLeftOf :=
  merge_pairwise_cons_mk_aux (fun _ ha => by cases ha) List.Pairwise.nil

/-- A pair in strictly left-right order is strictly left-right sorted. -/
private theorem merge_pairwise_pair_aux {e0 w : Label} (h : IsStrictLeftOf e0 w) :
    [e0, w].Pairwise IsStrictLeftOf := by
  refine merge_pairwise_cons_mk_aux (fun a ha => ?_) (merge_pairwise_singleton_aux w)
  rw [merge_mem_singleton_aux ha]
  exact h

/-- If `A` does not overlap the last emitted subtree `e0`, then `A` does not contain `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem merge_overlapsLast_false_aux {e0 A : Label} (h : overlapsLast (some e0) A = false) :
    ¬ AncOrSelf A e0 := by
  intro hA
  have h3 : overlapsLast (some e0) A = true := by
    show decide (AncOrSelf A e0) = true
    first
    | exact decide_eq_true hA
    | (simp [hA]; done)
  rw [h3] at h
  cases h

/-- If `A` does not contain `e0`, then `A` does not overlap the last emitted subtree `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem merge_overlapsLast_of_not_aux {e0 A : Label} (h : ¬ AncOrSelf A e0) :
    overlapsLast (some e0) A = false := by
  show decide (AncOrSelf A e0) = false
  first
  | exact decide_eq_false h
  | (simp [h]; done)

/-! ### Ancestor-or-self -/

/-- A node holding a point has a stored label at or below it. -/
theorem exists_of_mass_pos {u : Label} (h : 0 < mass c u) : ∃ l ∈ c.support, truncate u.length l = u := by
  by_cases hex : ∃ l ∈ c.support, truncate u.length l = u
  · exact hex
  · exfalso
    rw [mass_eq_sum] at h
    have hz : (c.sum fun l n => if truncate u.length l = u then n else 0) = 0 := by
      have hc0 : (c.sum fun l n => if truncate u.length l = u then n else 0) = c.sum fun _ _ => 0 := by
        apply Finsupp.sum_congr
        intro l hl
        have hne : ¬ truncate u.length l = u := fun he => hex ⟨l, hl, he⟩
        first
        | (simp [hne]; done)
        | (show (if truncate u.length l = u then c l else 0) = 0
           rw [if_neg hne])
      rw [hc0]
      first
      | (simp; done)
      | (unfold Finsupp.sum; simp)
    first
    | omega
    | (rw [hz] at h
       exact Nat.lt_irrefl 0 h)

/-! ### The specification's last step -/

/-- **The output is the nonempty leaves of `s*`** (the last step of Lem-Merge). If every node of `W` has (b)
`#(w) <= cap` and (c) `w` is the root or `#(parent w) > cap`, and every stored label lies below some node of `W`,
then every node of `W` is a leaf of `s*`, and every leaf of `s*` holding a point is in `W`. -/
theorem output_eq_leaves (hc : AtDepth D c) {W : Set Label}
    (hb : ∀ w ∈ W, mass c w ≤ cap) (hcp : ∀ w ∈ W, w = [] ∨ cap < mass c (parent w))
    (hcover : ∀ l ∈ c.support, ∃ w ∈ W, truncate w.length l = w) :
    (∀ w ∈ W, IsLeaf cap c w) ∧ (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ W) := by
  have hleaf : ∀ w ∈ W, IsLeaf cap c w := by
    intro w hw
    refine ⟨fun h' => ?_, hcp w hw⟩
    have h1 : cap < mass c w := h'
    have h2 := hb w hw
    omega
  refine ⟨hleaf, fun u hu hpos => ?_⟩
  obtain ⟨l, hl, hul⟩ := exists_of_mass_pos hpos
  obtain ⟨w, hw, hwl⟩ := hcover l hl
  have e := leaf_unique hc hu (hleaf w hw) hul hwl
  rw [e]
  exact hw

/-! ### Distributed execution under a safe depth limit -/

/-- **Local counts are global counts.** Under a safe `delta`, a node of depth `>= delta` holding the stored label
`l₀` has the same count in the local count map of `l₀`'s partition as in the global count map. -/
theorem mass_localCounts {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c) {u : Label}
    (hu : δ ≤ u.length) {l₀ : Label} (hl₀ : l₀ ∈ c.support) (hul₀ : AncOrSelf u l₀) :
    mass (localCounts part (part l₀) c) u = mass c u := by
  unfold localCounts
  have hsplit : c.filter (fun l => part l = part l₀) + c.filter (fun l => ¬ part l = part l₀) = c := by
    first
    | exact Finsupp.filter_add_filter_not c (fun l => part l = part l₀)
    | exact Finsupp.filter_pos_add_filter_neg c (fun l => part l = part l₀)
    | (apply Finsupp.ext
       intro l
       rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
       by_cases h : part l = part l₀
       · simp [h]
       · simp [h])
  have hneg : mass (c.filter fun l => ¬ part l = part l₀) u = 0 := by
    rcases Nat.eq_zero_or_pos (mass (c.filter fun l => ¬ part l = part l₀) u) with h0 | hpos
    · exact h0
    · exfalso
      obtain ⟨l, hl, hlu⟩ := exists_of_mass_pos hpos
      have hl' : l ∈ c.support ∧ ¬ part l = part l₀ := by
        first
        | (rw [Finsupp.support_filter, Finset.mem_filter] at hl
           exact hl)
        | exact Finset.mem_filter.1 hl
      exact hl'.2 (hsafe u hu l hl'.1 l₀ hl₀ (ancOrSelf_of_truncate_eq hlu) hul₀)
  calc mass (c.filter fun l => part l = part l₀) u
      = mass (c.filter fun l => part l = part l₀) u + mass (c.filter fun l => ¬ part l = part l₀) u := by
        rw [hneg, Nat.add_zero]
    _ = mass (c.filter (fun l => part l = part l₀) + c.filter (fun l => ¬ part l = part l₀)) u :=
        (mass_add _ _ u).symm
    _ = mass c u := by rw [hsplit]

/-- **Local outputs of different partitions are not nested** (the roots collected at MergeEstimator L314 form an
antichain). Two nodes of depth `>= delta`, holding stored labels of different partitions, are never nested. -/
theorem local_outputs_not_nested {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c) {w w' l l' : Label}
    (hw : δ ≤ w.length) (hw' : δ ≤ w'.length) (hl : l ∈ c.support) (hwl : AncOrSelf w l)
    (hl' : l' ∈ c.support) (hw'l' : AncOrSelf w' l') (hp : part l ≠ part l') :
    ¬ AncOrSelf w w' ∧ ¬ AncOrSelf w' w := by
  constructor
  · intro h
    exact hp (hsafe w hw l hl l' hl' hwl (ancOrSelf_trans h hw'l'))
  · intro h
    exact hp (hsafe w' hw' l hl l' hl' (ancOrSelf_trans h hwl) hw'l')

/-- **The atoms partition the nonempty sample.** In a family of pairwise non-nested nodes, a label lies below at
most one of them. -/
theorem atom_unique {W : Set Label} (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ AncOrSelf w w')
    {l w w' : Label} (hw : w ∈ W) (hw' : w' ∈ W) (h : AncOrSelf w l) (h' : AncOrSelf w' l) : w = w' := by
  by_cases hne : w = w'
  · exact hne
  · exfalso
    rcases ancOrSelf_comparable h h' with hc | hc
    · exact hW w hw w' hw' hne hc
    · exact hW w' hw' w hw (Ne.symm hne) hc

/-! ### Part 2a: raising the emitted subtrees -/

/-- In a non-nested family `E`, for `e ∈ E`, `raise E e` is `truncate k e` for some `k ≤ e.length` with
`Alone E e (truncate k e)`, and `Alone E e (truncate j e)` fails for every `j < k`. -/
theorem raise_props {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e') {e : Label}
    (he : e ∈ E) : ∃ k, k ≤ e.length ∧ raise E e = truncate k e ∧ Alone E e (truncate k e) ∧
      ∀ j < k, ¬ Alone E e (truncate j e) := by
  classical
  have hself : Alone E e (truncate e.length e) := by
    rw [truncate_of_le (p := e) (Nat.le_refl _)]
    intro e' he' hne
    exact hE e he e' he' (Ne.symm hne)
  have h : ∃ k, Alone E e (truncate k e) := ⟨e.length, hself⟩
  refine ⟨Nat.find h, Nat.find_min' h hself, ?_, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
  unfold raise
  first
  | exact dif_pos h
  | (rw [dif_pos h]; done)
  | (simp only [dif_pos h]; done)

/-- If every stored label below `r` is below `e`, and `e` is below `r`, they hold the same points. -/
theorem mass_eq_of_sub {r e : Label} (hre : AncOrSelf r e)
    (hsub : ∀ l ∈ c.support, AncOrSelf r l → AncOrSelf e l) : mass c r = mass c e := by
  rw [mass_eq_sum, mass_eq_sum]
  apply Finsupp.sum_congr
  intro l hl
  have hiff : truncate r.length l = r ↔ truncate e.length l = e :=
    ⟨fun h => (hsub l hl (ancOrSelf_of_truncate_eq h)).2,
      fun h => (ancOrSelf_trans hre (ancOrSelf_of_truncate_eq h)).2⟩
  by_cases h : truncate e.length l = e
  · first
    | (simp [h, hiff.2 h]; done)
    | (show (if truncate r.length l = r then c l else 0) = (if truncate e.length l = e then c l else 0)
       rw [if_pos (hiff.2 h), if_pos h])
  · have h' : ¬ truncate r.length l = r := fun hr => h (hiff.1 hr)
    first
    | (simp [h, h']; done)
    | (show (if truncate r.length l = r then c l else 0) = (if truncate e.length l = e then c l else 0)
       rw [if_neg h', if_neg h])

/-- **The raised set satisfies Lem-Merge's (b), (c) and coverage.** -/
theorem raised_spec (hc : AtDepth D c) {E : Set Label}
    (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcap : ∀ e ∈ E, mass c e ≤ cap)
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) :
    (∀ e ∈ E, mass c (raise E e) ≤ cap) ∧
    (∀ e ∈ E, raise E e = [] ∨ cap < mass c (parent (raise E e))) ∧
    (∀ l ∈ c.support, ∃ e ∈ E, truncate (raise E e).length l = raise E e) := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun l hl => ?_⟩
  · -- (b): the raised node holds exactly the points of `e`
    obtain ⟨k, -, hr, halone, -⟩ := raise_props hE he
    rw [hr]
    have hre := ancOrSelf_truncate k e
    have hsub : ∀ l ∈ c.support, AncOrSelf (truncate k e) l → AncOrSelf e l := by
      intro l hl hrl
      obtain ⟨e', he', he'l⟩ := hcover l hl
      by_cases hee : e' = e
      · rw [← hee]
        exact he'l
      · rcases ancOrSelf_comparable hrl he'l with h1 | h1
        · exact absurd h1 (halone e' he' hee)
        · exfalso
          have he'e := ancOrSelf_trans h1 hre
          have hh := hheavy e' he' e he hee e' (ancOrSelf_refl e') he'e
          have hcp := hcap e' he'
          omega
    rw [mass_eq_of_sub hre hsub]
    exact hcap e he
  · -- (c): the parent of the raised node overlaps another emitted subtree, so it holds more than `cap` points
    obtain ⟨k, hk, hr, -, hmin⟩ := raise_props hE he
    rw [hr]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · refine Or.inl ?_
      rw [h0]
      exact merge_truncate_zero_aux e
    · refine Or.inr ?_
      have hnot := hmin (k - 1) (by omega)
      have hex : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate (k - 1) e) e' := by
        by_cases hx : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate (k - 1) e) e'
        · exact hx
        · exfalso
          apply hnot
          intro e' he' hne' hanc
          exact hx ⟨e', he', hne', hanc⟩
      obtain ⟨e', he', hne, hu⟩ := hex
      rw [parent_truncate hpos hk]
      exact hheavy e' he' e he hne _ hu (ancOrSelf_truncate (k - 1) e)
  · -- coverage: the raised node contains `e`
    obtain ⟨e, he, hel⟩ := hcover l hl
    obtain ⟨k, -, hr, -, -⟩ := raise_props hE he
    refine ⟨e, he, ?_⟩
    rw [hr]
    exact (ancOrSelf_trans (ancOrSelf_truncate k e) hel).2

/-- **Lem-Merge from the walk's properties.** If the emitted set `E` is non-nested, each emitted subtree holds at
most `cap` points and at least one, `E` covers every stored label, and every common ancestor of two distinct
emitted subtrees holds more than `cap` points, then the raised outputs are exactly the leaves of `s*` holding
points. -/
theorem raised_eq_leaves (hc : AtDepth D c) {E : Set Label}
    (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcap : ∀ e ∈ E, mass c e ≤ cap)
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) :
    (∀ w ∈ raise E '' E, IsLeaf cap c w) ∧ (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ raise E '' E) := by
  obtain ⟨hb, hcp, hcov⟩ := raised_spec hc hE hcap hheavy hcover
  refine output_eq_leaves hc ?_ ?_ ?_
  · rintro w ⟨e, he, rfl⟩
    exact hb e he
  · rintro w ⟨e, he, rfl⟩
    exact hcp e he
  · intro l hl
    obtain ⟨e, he, h⟩ := hcov l hl
    first
    | exact ⟨raise E e, ⟨e, he, rfl⟩, h⟩
    | exact ⟨raise E e, Set.mem_image_of_mem (raise E) he, h⟩

/-! ### Part 2b: the walk `W(0)` (Scala `maximalCountSubtreeGeneration`, depth limit `0`) -/

/-- `#` decreases down the tree, in ancestor-or-self form. -/
theorem mass_mono (hc : AtDepth D c) {u v : Label} (h : AncOrSelf u v) : mass c v ≤ mass c u := by
  have e := mass_le_mass_truncate hc u.length v
  rwa [h.2] at e

/-- `Heavy cap c` is symmetric: `Heavy cap c a b` gives `Heavy cap c b a`. -/
theorem heavy_symm {a b : Label} (h : Heavy cap c a b) : Heavy cap c b a := by
  intro u hb ha
  exact h u ha hb

/-- If consecutive members of `a :: t` are `Heavy` (`ConsecHeavy cap c`), so are those of `t`. -/
theorem consecHeavy_tail {a : Label} {t : List Label} (h : ConsecHeavy cap c (a :: t)) : ConsecHeavy cap c t := by
  cases t with
  | nil =>
    first
    | trivial
    | exact True.intro
  | cons b l =>
    first
    | exact h.2
    | exact And.right h

/-- **The walk's properties** (Lem-Merge (a) and the bookkeeping): from an invariant state, the emitted list,
preceded by the last emitted subtree, is strictly left-right sorted with heavy consecutive pairs; every emitted
subtree holds at most `cap` points and at least one; and the current subtree and all remaining atoms lie below
emitted subtrees. -/
theorem walk_spec (hc : AtDepth D c) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInv cap c e w rest →
      (∀ o ∈ walk cap c e w rest, mass c o ≤ cap ∧ 0 < mass c o) ∧
      (e.toList ++ walk cap c e w rest).Pairwise IsStrictLeftOf ∧
      ConsecHeavy cap c (e.toList ++ walk cap c e w rest) ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walk cap c e w rest, AncOrSelf o y) := by
  induction rest with
  | nil =>
    intro e w hinv
    have hw : walk cap c e w [] = [w] := by
      first
      | (simp only [walk]; done)
      | rfl
    rw [hw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      rw [merge_mem_singleton_aux ho]
      exact ⟨hinv.cap_w, hinv.pos_w⟩
    · cases e with
      | none =>
        show [w].Pairwise IsStrictLeftOf
        exact merge_pairwise_singleton_aux w
      | some e0 =>
        have hl := (hinv.last e0 rfl).1
        show [e0, w].Pairwise IsStrictLeftOf
        exact merge_pairwise_pair_aux hl
    · cases e with
      | none =>
        show ConsecHeavy cap c [w]
        first
        | trivial
        | exact True.intro
      | some e0 =>
        show ConsecHeavy cap c [e0, w]
        exact ⟨(hinv.last e0 rfl).2, True.intro⟩
    · intro y hy
      refine ⟨w, merge_mem_head_aux w [], ?_⟩
      rw [merge_mem_singleton_aux hy]
      exact ancOrSelf_refl w
  | cons x rest ih =>
    intro e w hinv
    have hrest := merge_pairwise_cons_aux hinv.rest_sorted
    have hAw := join_ancOrSelf_left w x
    have hAx := join_ancOrSelf_right w x
    by_cases hcond : mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false
    · -- EXTEND to `join w x`
      have hwalk : walk cap c e w (x :: rest) = walk cap c e (join w x) rest := by
        first
        | (simp only [walk, if_pos hcond]; done)
        | (show (if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walk cap c e (join w x) rest else w :: walk cap c (some w) x rest) = _
           exact if_pos hcond)
      rw [hwalk]
      have hinv' : WalkInv cap c e (join w x) rest :=
        { cap_w := hcond.1
          pos_w := Nat.lt_of_lt_of_le hinv.pos_w (mass_mono hc hAw)
          rest_right := fun y hy => by
            by_cases hAy : AncOrSelf (join w x) y
            · exact Or.inl hAy
            · exact Or.inr (strictLeft_of_ext_right hAx (hrest.1 y hy) hAy)
          rest_sorted := hrest.2
          rest_cap := fun y hy => hinv.rest_cap y (merge_mem_tail_aux _ hy)
          rest_pos := fun y hy => hinv.rest_pos y (merge_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            obtain ⟨hlt, hhv⟩ := hinv.last e0 he0
            have h2 := hcond.2
            rw [he0] at h2
            have hov : ¬ AncOrSelf (join w x) e0 := merge_overlapsLast_false_aux h2
            exact ⟨strictLeft_of_ext_left hlt hAw hov, fun u hu0 huA => hhv u hu0 (ancOrSelf_trans huA hAw)⟩ }
      obtain ⟨h1, h2, h3, h4⟩ := ih e (join w x) hinv'
      refine ⟨h1, h2, h3, ?_⟩
      intro y hy
      obtain ⟨o, ho, hoA⟩ := h4 (join w x) (merge_mem_head_aux _ _)
      rcases merge_mem_cons_aux hy with hyw | hy'
      · rw [hyw]
        exact ⟨o, ho, ancOrSelf_trans hoA hAw⟩
      · rcases merge_mem_cons_aux hy' with hyx | hy''
        · rw [hyx]
          exact ⟨o, ho, ancOrSelf_trans hoA hAx⟩
        · exact h4 y (merge_mem_tail_aux _ hy'')
    · -- EMIT `w`, start again at `x`
      have hwalk : walk cap c e w (x :: rest) = w :: walk cap c (some w) x rest := by
        first
        | (simp only [walk, if_neg hcond]; done)
        | (show (if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walk cap c e (join w x) rest else w :: walk cap c (some w) x rest) = _
           exact if_neg hcond)
      rw [hwalk]
      have hwx : IsStrictLeftOf w x := by
        rcases hinv.rest_right x (merge_mem_head_aux _ _) with h | h
        · exfalso
          apply hcond
          rw [join_eq_of_ancOrSelf h]
          refine ⟨hinv.cap_w, ?_⟩
          cases e with
          | none => rfl
          | some e0 =>
            exact merge_overlapsLast_of_not_aux (strictLeft_not_nested (hinv.last e0 rfl).1).2
        · exact h
      have hheavy : Heavy cap c w x := by
        intro u huw hux
        have huA := join_greatest huw hux
        rcases Nat.lt_or_ge cap (mass c (join w x)) with hm | hm
        · exact Nat.lt_of_lt_of_le hm (mass_mono hc huA)
        · -- `#(join w x) <= cap`: the extension was refused because `join w x` contains the last emitted subtree
          cases e with
          | none => exact (hcond ⟨hm, rfl⟩).elim
          | some e0 =>
            have hAe : AncOrSelf (join w x) e0 := by
              by_cases hA : AncOrSelf (join w x) e0
              · exact hA
              · exact (hcond ⟨hm, merge_overlapsLast_of_not_aux hA⟩).elim
            exact (hinv.last e0 rfl).2 u (ancOrSelf_trans huA hAe) huw
      have hinv' : WalkInv cap c (some w) x rest :=
        { cap_w := hinv.rest_cap x (merge_mem_head_aux _ _)
          pos_w := hinv.rest_pos x (merge_mem_head_aux _ _)
          rest_right := fun y hy => Or.inr (hrest.1 y hy)
          rest_sorted := hrest.2
          rest_cap := fun y hy => hinv.rest_cap y (merge_mem_tail_aux _ hy)
          rest_pos := fun y hy => hinv.rest_pos y (merge_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hw0 : e0 = w := (Option.some.inj he0).symm
            rw [hw0]
            exact ⟨hwx, hheavy⟩ }
      obtain ⟨h1, h2, h3, h4⟩ := ih (some w) x hinv'
      have h2' : (w :: walk cap c (some w) x rest).Pairwise IsStrictLeftOf := h2
      have h3' : ConsecHeavy cap c (w :: walk cap c (some w) x rest) := h3
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro o ho
        rcases merge_mem_cons_aux ho with how | ho'
        · rw [how]
          exact ⟨hinv.cap_w, hinv.pos_w⟩
        · exact h1 o ho'
      · cases e with
        | none => exact h2'
        | some e0 =>
          have hlt := (hinv.last e0 rfl).1
          show (e0 :: w :: walk cap c (some w) x rest).Pairwise IsStrictLeftOf
          refine merge_pairwise_cons_mk_aux (fun o ho => ?_) h2'
          rcases merge_mem_cons_aux ho with hoe | ho'
          · rw [hoe]
            exact hlt
          · exact leftRight_trans hlt ((merge_pairwise_cons_aux h2').1 o ho')
      · cases e with
        | none => exact h3'
        | some e0 =>
          show ConsecHeavy cap c (e0 :: w :: walk cap c (some w) x rest)
          exact ⟨(hinv.last e0 rfl).2, h3'⟩
      · intro y hy
        rcases merge_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨w, merge_mem_head_aux _ _, ancOrSelf_refl w⟩
        · obtain ⟨o, ho, hoy⟩ := h4 y hy'
          exact ⟨o, merge_mem_tail_aux _ ho, hoy⟩

/-- **Contiguity lifts (a) to all pairs.** In a strictly left-right sorted list whose consecutive members are
`Heavy`, every two distinct members are `Heavy`. -/
theorem pairHeavy_of_consec : ∀ (l : List Label), l.Pairwise IsStrictLeftOf → ConsecHeavy cap c l →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Heavy cap c a b := by
  intro l
  induction l with
  | nil =>
    intro _ _ a ha
    cases ha
  | cons h t ih =>
    intro hp hch
    obtain ⟨hht, hpt⟩ := merge_pairwise_cons_aux hp
    have ih' := ih hpt (consecHeavy_tail hch)
    have hhead : ∀ b ∈ t, Heavy cap c h b := by
      intro b hb
      cases t with
      | nil => cases hb
      | cons a' t' =>
        have hha' : Heavy cap c h a' := by
          first
          | exact hch.1
          | exact And.left hch
        rcases merge_mem_cons_aux hb with hba | hb'
        · rw [hba]
          exact hha'
        · intro u huh hub
          have hpt' := merge_pairwise_cons_aux hpt
          exact hha' u huh (ancOrSelf_between (hht a' (merge_mem_head_aux _ _)) (hpt'.1 b hb') huh hub)
    intro a ha b hb hab
    rcases merge_mem_cons_aux ha with hah | ha'
    · rcases merge_mem_cons_aux hb with hbh | hb'
      · exact absurd (hah.trans hbh.symm) hab
      · rw [hah]
        exact hhead b hb'
    · rcases merge_mem_cons_aux hb with hbh | hb'
      · rw [hbh]
        exact heavy_symm (hhead a ha')
      · exact ih' a ha' b hb' hab

/-- **Lem-Merge (the driver walk `W(0)`).** Over atoms listed in strictly left-right order, each holding at most
`cap` points and at least one, and together covering every stored label, the merge's output is exactly the set of
leaves of `s*` that hold points. -/
theorem lem_merge (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hcapA : ∀ x ∈ x0 :: rest, mass c x ≤ cap) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ w ∈ mergeOutput cap c x0 rest, IsLeaf cap c w) ∧
    (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ mergeOutput cap c x0 rest) ∧
    (∀ w ∈ mergeOutput cap c x0 rest, 0 < mass c w) := by
  have hpw := merge_pairwise_cons_aux hsort
  have hinv : WalkInv cap c none x0 rest :=
    { cap_w := hcapA x0 (merge_mem_head_aux _ _)
      pos_w := hposA x0 (merge_mem_head_aux _ _)
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      rest_cap := fun y hy => hcapA y (merge_mem_tail_aux _ hy)
      rest_pos := fun y hy => hposA y (merge_mem_tail_aux _ hy)
      last := fun e0 he0 => by cases he0 }
  obtain ⟨h1, h2, h3, h4⟩ := walk_spec hc rest none x0 hinv
  have h2' : (walk cap c none x0 rest).Pairwise IsStrictLeftOf := h2
  have h3' : ConsecHeavy cap c (walk cap c none x0 rest) := h3
  have hE : ∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' → ¬ AncOrSelf e e' := by
    intro e he e' he' hne
    rcases pairwise_or_of_mem _ h2' e e' he he' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  have hcapE : ∀ e ∈ emitted cap c x0 rest, mass c e ≤ cap := fun e he => (h1 e he).1
  have hheavy : ∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' →
      ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u :=
    fun e he e' he' hne => pairHeavy_of_consec _ h2' h3' e he e' he' hne
  have hcover : ∀ l ∈ c.support, ∃ e ∈ emitted cap c x0 rest, AncOrSelf e l := by
    intro l hl
    obtain ⟨x, hx, hxl⟩ := hcovA l hl
    obtain ⟨o, ho, hox⟩ := h4 x hx
    exact ⟨o, ho, ancOrSelf_trans hox hxl⟩
  obtain ⟨hA, hB⟩ := raised_eq_leaves hc hE hcapE hheavy hcover
  refine ⟨hA, hB, ?_⟩
  rintro w ⟨e, he, rfl⟩
  obtain ⟨k, -, hr, -, -⟩ := raise_props hE he
  rw [hr]
  exact Nat.lt_of_lt_of_le (h1 e he).2 (mass_mono hc (ancOrSelf_truncate k e))

/-! ### Part 3: the local walks `W(delta)` and the driver's atoms -/

/-- **The local walk's properties**: sorted output, each emitted subtree within `cap`, nonempty and of depth
`>= delta`, and coverage. -/
theorem walkD_spec (hc : AtDepth D c) (δ : ℕ) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvD δ cap c e w rest →
      (∀ o ∈ walkD δ cap c e w rest, mass c o ≤ cap ∧ 0 < mass c o ∧ δ ≤ o.length) ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walkD δ cap c e w rest, AncOrSelf o y) := by
  induction rest with
  | nil =>
    intro e w hinv
    have hw : walkD δ cap c e w [] = [w] := by
      first
      | (simp only [walkD]; done)
      | rfl
    rw [hw]
    refine ⟨?_, ?_, ?_⟩
    · intro o ho
      rw [merge_mem_singleton_aux ho]
      exact ⟨hinv.cap_w, hinv.pos_w, hinv.depth_w⟩
    · cases e with
      | none =>
        show [w].Pairwise IsStrictLeftOf
        exact merge_pairwise_singleton_aux w
      | some e0 =>
        have hl := hinv.last e0 rfl
        show [e0, w].Pairwise IsStrictLeftOf
        exact merge_pairwise_pair_aux hl
    · intro y hy
      refine ⟨w, merge_mem_head_aux w [], ?_⟩
      rw [merge_mem_singleton_aux hy]
      exact ancOrSelf_refl w
  | cons x rest ih =>
    intro e w hinv
    have hrest := merge_pairwise_cons_aux hinv.rest_sorted
    have hAw := join_ancOrSelf_left w x
    have hAx := join_ancOrSelf_right w x
    by_cases hcond : δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false
    · have hwalk : walkD δ cap c e w (x :: rest) = walkD δ cap c e (join w x) rest := by
        first
        | (simp only [walkD, if_pos hcond]; done)
        | (show (if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walkD δ cap c e (join w x) rest else w :: walkD δ cap c (some w) x rest) = _
           exact if_pos hcond)
      rw [hwalk]
      have hinv' : WalkInvD δ cap c e (join w x) rest :=
        { cap_w := hcond.2.1
          pos_w := Nat.lt_of_lt_of_le hinv.pos_w (mass_mono hc hAw)
          depth_w := hcond.1
          rest_right := fun y hy => by
            by_cases hAy : AncOrSelf (join w x) y
            · exact Or.inl hAy
            · exact Or.inr (strictLeft_of_ext_right hAx (hrest.1 y hy) hAy)
          rest_sorted := hrest.2
          rest_cap := fun y hy => hinv.rest_cap y (merge_mem_tail_aux _ hy)
          rest_pos := fun y hy => hinv.rest_pos y (merge_mem_tail_aux _ hy)
          rest_depth := fun y hy => hinv.rest_depth y (merge_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hlt := hinv.last e0 he0
            have h2 := hcond.2.2
            rw [he0] at h2
            exact strictLeft_of_ext_left hlt hAw (merge_overlapsLast_false_aux h2) }
      obtain ⟨h1, h2, h4⟩ := ih e (join w x) hinv'
      refine ⟨h1, h2, ?_⟩
      intro y hy
      obtain ⟨o, ho, hoA⟩ := h4 (join w x) (merge_mem_head_aux _ _)
      rcases merge_mem_cons_aux hy with hyw | hy'
      · rw [hyw]
        exact ⟨o, ho, ancOrSelf_trans hoA hAw⟩
      · rcases merge_mem_cons_aux hy' with hyx | hy''
        · rw [hyx]
          exact ⟨o, ho, ancOrSelf_trans hoA hAx⟩
        · exact h4 y (merge_mem_tail_aux _ hy'')
    · have hwalk : walkD δ cap c e w (x :: rest) = w :: walkD δ cap c (some w) x rest := by
        first
        | (simp only [walkD, if_neg hcond]; done)
        | (show (if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walkD δ cap c e (join w x) rest else w :: walkD δ cap c (some w) x rest) = _
           exact if_neg hcond)
      rw [hwalk]
      have hwx : IsStrictLeftOf w x := by
        rcases hinv.rest_right x (merge_mem_head_aux _ _) with h | h
        · exfalso
          apply hcond
          rw [join_eq_of_ancOrSelf h]
          refine ⟨hinv.depth_w, hinv.cap_w, ?_⟩
          cases e with
          | none => rfl
          | some e0 =>
            exact merge_overlapsLast_of_not_aux (strictLeft_not_nested (hinv.last e0 rfl)).2
        · exact h
      have hinv' : WalkInvD δ cap c (some w) x rest :=
        { cap_w := hinv.rest_cap x (merge_mem_head_aux _ _)
          pos_w := hinv.rest_pos x (merge_mem_head_aux _ _)
          depth_w := hinv.rest_depth x (merge_mem_head_aux _ _)
          rest_right := fun y hy => Or.inr (hrest.1 y hy)
          rest_sorted := hrest.2
          rest_cap := fun y hy => hinv.rest_cap y (merge_mem_tail_aux _ hy)
          rest_pos := fun y hy => hinv.rest_pos y (merge_mem_tail_aux _ hy)
          rest_depth := fun y hy => hinv.rest_depth y (merge_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hw0 : e0 = w := (Option.some.inj he0).symm
            rw [hw0]
            exact hwx }
      obtain ⟨h1, h2, h4⟩ := ih (some w) x hinv'
      have h2' : (w :: walkD δ cap c (some w) x rest).Pairwise IsStrictLeftOf := h2
      refine ⟨?_, ?_, ?_⟩
      · intro o ho
        rcases merge_mem_cons_aux ho with how | ho'
        · rw [how]
          exact ⟨hinv.cap_w, hinv.pos_w, hinv.depth_w⟩
        · exact h1 o ho'
      · cases e with
        | none => exact h2'
        | some e0 =>
          have hlt := hinv.last e0 rfl
          show (e0 :: w :: walkD δ cap c (some w) x rest).Pairwise IsStrictLeftOf
          refine merge_pairwise_cons_mk_aux (fun o ho => ?_) h2'
          rcases merge_mem_cons_aux ho with hoe | ho'
          · rw [hoe]
            exact hlt
          · exact leftRight_trans hlt ((merge_pairwise_cons_aux h2').1 o ho')
      · intro y hy
        rcases merge_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨w, merge_mem_head_aux _ _, ancOrSelf_refl w⟩
        · obtain ⟨o, ho, hoy⟩ := h4 y hy'
          exact ⟨o, merge_mem_tail_aux _ ho, hoy⟩

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` is `truncate k e` for some `k` with
`δ ≤ k ≤ e.length` and `Alone E e (truncate k e)`. -/
theorem raiseD_props {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) :
    ∃ k, δ ≤ k ∧ k ≤ e.length ∧ raiseD δ E e = truncate k e ∧ Alone E e (truncate k e) := by
  classical
  have hself : δ ≤ e.length ∧ Alone E e (truncate e.length e) := by
    refine ⟨hδ, ?_⟩
    rw [truncate_of_le (p := e) (Nat.le_refl _)]
    intro e' he' hne
    exact hE e he e' he' (Ne.symm hne)
  have h : ∃ k, δ ≤ k ∧ Alone E e (truncate k e) := ⟨e.length, hself⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec h
  refine ⟨Nat.find h, hk1, Nat.find_min' h hself, ?_, hk2⟩
  unfold raiseD
  first
  | exact dif_pos h
  | (rw [dif_pos h]; done)
  | (simp only [dif_pos h]; done)

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` is an ancestor-or-self of `e`. -/
theorem raiseD_anc {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) : AncOrSelf (raiseD δ E e) e := by
  obtain ⟨k, -, -, hr, -⟩ := raiseD_props hE he hδ
  rw [hr]
  exact ancOrSelf_truncate k e

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` has depth at least `δ`. -/
theorem raiseD_depth {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) : δ ≤ (raiseD δ E e).length := by
  obtain ⟨k, hk1, hk2, hr, -⟩ := raiseD_props hE he hδ
  rw [hr, truncate_length]
  omega

/-- Raising within a partition keeps the partition's points. -/
theorem mass_raiseD {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) :
    mass c (raiseD δ E e) = mass c e := by
  obtain ⟨k, -, -, hr, halone⟩ := raiseD_props hE he hδ
  rw [hr]
  have hre := ancOrSelf_truncate k e
  refine mass_eq_of_sub hre (fun l hl hrl => ?_)
  obtain ⟨e', he', he'l⟩ := hcover l hl
  by_cases hee : e' = e
  · rw [← hee]
    exact he'l
  · rcases ancOrSelf_comparable hrl he'l with h1 | h1
    · exact absurd h1 (halone e' he' hee)
    · exact absurd (ancOrSelf_trans h1 hre) (hE e' he' e he hee)

/-- Distinct raised outputs of one partition are not nested. -/
theorem raiseD_not_nested {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e e' : Label} (he : e ∈ E) (he' : e' ∈ E) (hδ : δ ≤ e.length) (hδ' : δ ≤ e'.length) (hne : e ≠ e') :
    ¬ AncOrSelf (raiseD δ E e) (raiseD δ E e') := by
  intro h
  obtain ⟨k, -, -, hr, halone⟩ := raiseD_props hE he hδ
  have h' : AncOrSelf (raiseD δ E e) e' := ancOrSelf_trans h (raiseD_anc hE he' hδ')
  rw [hr] at h'
  exact halone e' he' (Ne.symm hne) h'

/-- `l` is a stored label of the local count map `localCounts part p c` exactly when it is a stored label of `c` and
`part l = p`. -/
theorem mem_support_localCounts {part : Label → ℕ} {p : ℕ} {l : Label} :
    l ∈ (localCounts part p c).support ↔ l ∈ c.support ∧ part l = p := by
  unfold localCounts
  first
  | (rw [Finsupp.support_filter, Finset.mem_filter]; done)
  | exact Finset.mem_filter

/-- If `c` is a count map at depth `D`, so is every local count map `localCounts part p c`. -/
theorem atDepth_localCounts (hc : AtDepth D c) (part : Label → ℕ) (p : ℕ) :
    AtDepth D (localCounts part p c) := by
  intro l hl
  exact hc l (mem_support_localCounts.1 hl).1

/-- **A partition's local walk** over its stored labels in strictly left-right order (under (G), `delta <= D`):
its emitted subtrees are non-nested, each within `cap` locally, nonempty and of depth `>= delta`, and they cover
the partition's stored labels. -/
theorem local_walk_props (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) :
    (∀ e ∈ emittedD δ cap (localCounts part p c) x0 rest, ∀ e' ∈ emittedD δ cap (localCounts part p c) x0 rest,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ emittedD δ cap (localCounts part p c) x0 rest,
      mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ emittedD δ cap (localCounts part p c) x0 rest, AncOrSelf e l) := by
  have hcl := atDepth_localCounts hc part p
  have hatom : ∀ x ∈ x0 :: rest,
      mass (localCounts part p c) x ≤ cap ∧ 0 < mass (localCounts part p c) x ∧ δ ≤ x.length := by
    intro x hx
    have hxs := (hlist x).2 hx
    have hlen : x.length = D := hcl x hxs
    rw [mass_eq_apply_of_depth hcl hlen]
    refine ⟨?_, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hxs), by omega⟩
    have hxc : x ∈ c.support ∧ part x = p := mem_support_localCounts.1 hxs
    have hfx : (localCounts part p c) x = c x := by
      unfold localCounts
      first
      | exact Finsupp.filter_apply_pos _ _ hxc.2
      | (rw [Finsupp.filter_apply]; simp [hxc.2]; done)
      | (rw [Finsupp.filter_apply, if_pos hxc.2])
    rw [hfx]
    exact hG x hlen
  have hpw := merge_pairwise_cons_aux hsort
  have hinv : WalkInvD δ cap (localCounts part p c) none x0 rest :=
    { cap_w := (hatom x0 (merge_mem_head_aux _ _)).1
      pos_w := (hatom x0 (merge_mem_head_aux _ _)).2.1
      depth_w := (hatom x0 (merge_mem_head_aux _ _)).2.2
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      rest_cap := fun y hy => (hatom y (merge_mem_tail_aux _ hy)).1
      rest_pos := fun y hy => (hatom y (merge_mem_tail_aux _ hy)).2.1
      rest_depth := fun y hy => (hatom y (merge_mem_tail_aux _ hy)).2.2
      last := fun e0 he0 => by cases he0 }
  obtain ⟨h1, h2, h4⟩ := walkD_spec hcl δ rest none x0 hinv
  have h2' : (walkD δ cap (localCounts part p c) none x0 rest).Pairwise IsStrictLeftOf := h2
  refine ⟨?_, h1, ?_⟩
  · intro e he e' he' hne
    rcases pairwise_or_of_mem _ h2' e e' he he' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  · intro l hl
    exact h4 l ((hlist l).1 hl)

section Driver

variable {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
  (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
  (hloc : ∀ p, ∀ e ∈ E p,
    mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
  (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
include hE hloc hcovL

/-- **Every driver atom holds at most `cap` points and at least one, globally** (local count = global count under
a safe `delta`). -/
theorem driver_atom_props (hsafe : SafeDepth part δ c) {y : Label} (hy : y ∈ driverAtoms δ E) :
    mass c y ≤ cap ∧ 0 < mass c y := by
  obtain ⟨p, e, he, rfl⟩ := hy
  obtain ⟨hcap, hpos, hδ⟩ := hloc p e he
  have hmeq := mass_raiseD (hE p) (hcovL p) he hδ
  obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
  rw [mem_support_localCounts] at hl
  have hry : AncOrSelf (raiseD δ (E p) e) l :=
    ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
  have hglob := mass_localCounts hsafe (raiseD_depth (hE p) he hδ) hl.1 hry
  rw [hl.2] at hglob
  rw [← hglob, hmeq]
  exact ⟨hcap, hpos⟩

/-- **The driver atoms cover every stored label.** -/
theorem driver_atoms_cover : ∀ l ∈ c.support, ∃ y ∈ driverAtoms δ E, AncOrSelf y l := by
  intro l hl
  have hlp : l ∈ (localCounts part (part l) c).support := mem_support_localCounts.2 ⟨hl, rfl⟩
  obtain ⟨e, he, hel⟩ := hcovL (part l) l hlp
  have hδ := (hloc (part l) e he).2.2
  exact ⟨raiseD δ (E (part l)) e, ⟨part l, e, he, rfl⟩, ancOrSelf_trans (raiseD_anc (hE _) he hδ) hel⟩

/-- **The driver atoms form an antichain** (so the driver's `leftRightOrd` sort, MergeEstimator L314, sorts an
antichain): within a partition by the raising, across partitions by safety. -/
theorem driver_atoms_antichain (hsafe : SafeDepth part δ c) {y y' : Label} (hy : y ∈ driverAtoms δ E)
    (hy' : y' ∈ driverAtoms δ E) (hne : y ≠ y') : ¬ AncOrSelf y y' := by
  obtain ⟨p, e, he, rfl⟩ := hy
  obtain ⟨p', e', he', rfl⟩ := hy'
  obtain ⟨-, hpos, hδ⟩ := hloc p e he
  obtain ⟨-, hpos', hδ'⟩ := hloc p' e' he'
  by_cases hpp : p = p'
  · subst hpp
    have hee : e ≠ e' := fun h => hne (by rw [h])
    exact raiseD_not_nested (hE _) he he' hδ hδ' hee
  · obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
    obtain ⟨l', hl', hle'⟩ := exists_of_mass_pos hpos'
    rw [mem_support_localCounts] at hl hl'
    have hyl := ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
    have hyl' := ancOrSelf_trans (raiseD_anc (hE p') he' hδ') (ancOrSelf_of_truncate_eq hle')
    have hpl : part l ≠ part l' := by
      rw [hl.2, hl'.2]
      exact hpp
    exact (local_outputs_not_nested hsafe (raiseD_depth (hE p) he hδ) (raiseD_depth (hE p') he' hδ')
      hl.1 hyl hl'.1 hyl' hpl).1

end Driver

/-! ### Subtree partitioning gives a safe depth limit -/

/-- **Subtree partitioning is safe.** Let `root l` be the subtree root above the stored label `l`, the roots
pairwise non-nested and of depth at most `delta`, and `part l = assign (root l)`. Then `SafeDepth part delta c`:
every node of depth `>= delta` has all its stored labels below one root, hence on one machine. -/
theorem safeDepth_of_roots {part : Label → ℕ} {δ : ℕ} {R : Set Label}
    (hR : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ¬ AncOrSelf r r') (hdepth : ∀ r ∈ R, r.length ≤ δ)
    (root : Label → Label) (hroot : ∀ l ∈ c.support, root l ∈ R ∧ AncOrSelf (root l) l)
    (assign : Label → ℕ) (hpart : ∀ l ∈ c.support, part l = assign (root l)) : SafeDepth part δ c := by
  intro u hu l₁ hl₁ l₂ hl₂ h₁ h₂
  obtain ⟨hr₁R, hr₁⟩ := hroot l₁ hl₁
  obtain ⟨hr₂R, hr₂⟩ := hroot l₂ hl₂
  -- each root is an ancestor-or-self of `u`, being an ancestor-or-self of a label below `u` and no deeper
  have hle₁ : (root l₁).length ≤ u.length := Nat.le_trans (hdepth _ hr₁R) hu
  have hle₂ : (root l₂).length ≤ u.length := Nat.le_trans (hdepth _ hr₂R) hu
  have hu₁ : AncOrSelf (root l₁) u := ⟨hle₁, truncate_of_common hr₁.2 h₁.2 hle₁⟩
  have hu₂ : AncOrSelf (root l₂) u := ⟨hle₂, truncate_of_common hr₂.2 h₂.2 hle₂⟩
  have heq : root l₁ = root l₂ := by
    by_cases hne : root l₁ = root l₂
    · exact hne
    · exfalso
      rcases ancOrSelf_comparable hu₁ hu₂ with h | h
      · exact hR _ hr₁R _ hr₂R hne h
      · exact hR _ hr₂R _ hr₁R (Ne.symm hne) h
  rw [hpart l₁ hl₁, hpart l₂ hl₂, heq]

end ProveDog.DecisionTheory.L1MDE.MergeWalk

#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.exists_of_mass_pos
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.output_eq_leaves
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_localCounts
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.local_outputs_not_nested
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.atom_unique
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raise_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_eq_of_sub
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raised_spec
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raised_eq_leaves
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_mono
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.heavy_symm
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.consecHeavy_tail
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.walk_spec
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.pairHeavy_of_consec
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.lem_merge
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.walkD_spec
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raiseD_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raiseD_anc
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raiseD_depth
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_raiseD
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.raiseD_not_nested
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.mem_support_localCounts
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.atDepth_localCounts
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.local_walk_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.driver_atom_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.driver_atoms_cover
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.driver_atoms_antichain
#print axioms ProveDog.DecisionTheory.L1MDE.MergeWalk.safeDepth_of_roots
