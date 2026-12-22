/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finsupp.Defs

/-!
# Lem-SEB and Thm-Exact: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Exact. Of the
three layers (definitions, statements, proofs), this is the proof layer. The definitions (`SEBStep`, `ReachIn`,
`BackStep`, `BackFrom`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact`, and each theorem
below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Exact`, which this module never imports. It imports the Defs layers of
Exact, MergeWalk, ThresholdPaving, CountMap and Labels; the proof modules of MergeWalk (for `output_eq_leaves`,
`lem_merge`, `mass_mono`, `driver_atom_props` and `driver_atoms_cover`), ThresholdPaving (for `mem_leavesOf`,
`mem_internalSet_iff`, `ancClosed_internalSet`, `internal_depth_lt`, `exists_leafOf`, `mass_le_mass_truncate`,
`card_leavesOf`, `card_internalSet_le`, `mem_leafSet`, `isLeafD_iff`, `mass_eq_apply_of_depth`, `mass_child_le`,
`truncate_length_cons`, `exists_cherry_below` and `ancClosed_erase_cherry`) and Labels (for `truncate_of_le`,
`truncate_truncate` and `ancOrSelf_refl`), cited under their frozen Statements names, never re-proved; and the Mathlib
files of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/Exact.lean` (namespace
`IasCert.L1MDE.Exact`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving` and
`IasCert.L1MDE.MergeWalk` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.MergeWalk`. The source's definitions are in
the Defs layers (`IsCherry` in ThresholdPaving's), and its generic paving lemmas `ancOrSelf_child`,
`exists_cherry_below` and `ancClosed_erase_cherry` moved to ThresholdPaving: the last two are cited from there, not
proved here. Every hypothesis is the statement's own. Where a proof differs from the source's:
- One private helper, `seb_ancClosed_insert_aux` (inserting a leaf keeps a split set ancestor-closed), holds the step
  the source wrote inline in `reach_inv` and again as the body of `ancClosed_insert_leaf`; both cite it.
- Tactics outside the imports are replaced: `by_contra` (`lem_seb`) by `by_cases`; `by_contra` and `push_neg`
  (`back_step_is_seb`) by a case split on `Nat.lt_or_ge`; `left` / `right` (the helper, `back_step_is_seb`) by `Or.inl`
  / `refine Or.inr ?_`.
- Order lemmas become their `Nat.` forms: `lt_of_lt_of_le` (`seb_step_exists`), `le_trans` (`reach_internal_heavier`,
  `back_inv`, `back_step_is_seb`), `le_of_eq` (`seb_last_split`, `back_step_is_seb`), `le_of_lt` (`back_step_is_seb`),
  `le_antisymm` (`seb_reverse_unique`).
- `not_or` (`seb_split_noninc`) gives way to two `have`s through `Finset.mem_insert`; `Finset.mem_insert_self`
  (`seb_last_split`, `seb_reverse_unique`) to `Finset.mem_insert.2 (Or.inl rfl)`; `simpa [truncate_length_cons]`
  (`seb_last_split`) and `simp only [truncate_length_cons]` (`back_step_is_seb`) to a typed `have` and
  `rw [truncate_length_cons]`.
- Where the source let unification through `Internal` fix an implicit, the implicit is named or the fact is typed:
  `internal_depth_lt (u := _)` (`seb_no_step_at_threshold`, `seb_step_exists`, `back_step_is_seb`),
  `hvint : cap < mass c v` (`seb_step_exists`), `hucap : cap < mass c u` (`back_step_is_seb`).
- The `(by omega)` argument of `min_eq_left` (the helper) gets its type, `(show j ≤ u.length - 1 by omega)`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `parent_eq_truncate` (`simp [parent, truncate]` against `rfl`; the `List.length_cons` / `Nat.add_sub_cancel` rewrite
  against a typed length, `rw [_, truncate_length_cons]` and `all_goals rfl`), the helper (`simp at hj` against
  `Nat.zero_le`; `min_eq_left` against `omega` on `min`), `reach_inv` (the empty-set `simp` steps against
  `Finset.notMem_empty`, an `intro` and `rfl`; `Finset.empty_subset`; `Finset.card_insert_of_notMem` against `simp`),
  `seb_step_exists` (`Finset.ssubset_iff_subset_ne`, `Finset.exists_of_ssubset` and `Finset.card_lt_card` against
  `HasSubset.Subset.ssubset_of_ne`, a case split closed by `ext`, and `Finset.card_strictMono`), `thm_exact_single`
  (`Nat.pos_of_ne_zero` against `omega`),
  `reach_internal_heavier` (`simp at hv` against `Finset.notMem_empty`), `seb_last_split` (`simp at hl` against
  `omega`; `Finset.erase_insert` against `ext`), `back_inv` (`Finset.Subset.refl` and `Finset.erase_subset` with
  `.trans` against `intro`), `back_step_is_seb` (`simp at hl` against `omega`; `Finset.insert_erase` against `ext`)
  and `reach_of_back` (`Finset.card_eq_zero` against `simpa`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Exact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {D cap mbar : ℕ} {c : CountMap}

/-- For every label `v`, `parent v = truncate (v.length - 1) v`. -/
theorem parent_eq_truncate (v : Label) : parent v = truncate (v.length - 1) v := by
  cases v with
  | nil =>
    first
    | (simp [parent, truncate]; done)
    | rfl
  | cons b w =>
    first
    | (show w = truncate ((b :: w).length - 1) (b :: w)
       rw [List.length_cons, Nat.add_sub_cancel]
       exact (truncate_length_cons b w).symm)
    | (have e : (b :: w).length - 1 = w.length := by
         show w.length + 1 - 1 = w.length
         omega
       rw [e, truncate_length_cons]
       all_goals rfl)

/-! ### Helper (private to this proof module) -/

/-- Splitting a leaf keeps the split set ancestor-closed (the source's step, inline in `reach_inv` and the body of
`ancClosed_insert_leaf`). -/
private theorem seb_ancClosed_insert_aux {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label}
    (hleaf : LeafOf (· ∈ S) u) : AncClosed (· ∈ insert u S) := by
  intro j v hv
  change v ∈ insert u S at hv
  show truncate j v ∈ insert u S
  rw [Finset.mem_insert] at hv ⊢
  rcases hv with hvu | hv
  · rw [hvu]
    by_cases hj : u.length ≤ j
    · exact Or.inl (truncate_of_le hj)
    · refine Or.inr ?_
      rcases hleaf.2 with h0 | hp
      · exfalso
        first
        | (rw [h0] at hj; simp at hj; done)
        | exact hj (by rw [h0]; exact Nat.zero_le j)
      · have hpj : truncate j (parent u) ∈ S := hI j (parent u) hp
        first
        | rwa [parent_eq_truncate, truncate_truncate, min_eq_left (show j ≤ u.length - 1 by omega)] at hpj
        | (have hmin : min j (u.length - 1) = j := by omega
           rwa [parent_eq_truncate, truncate_truncate, hmin] at hpj)
  · exact Or.inr (hI j v hv)

/-- **Splits stay in `S_#`.** Every reachable split set is ancestor-closed, lies inside `S_#`, and has one node per
step. -/
theorem reach_inv (hc : AtDepth D c) {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧ S.card = k := by
  induction hr with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j u hu
      first
      | (simp at hu; done)
      | exact absurd hu (Finset.notMem_empty u)
    · first
      | exact Finset.empty_subset _
      | (intro x hx
         simp at hx)
    · first
      | (simp; done)
      | rfl
  | @succ k S S' _ hstep ih =>
    obtain ⟨hI, hsub, hcard⟩ := ih
    obtain ⟨u, hu, -, hcap, hdep, -, rfl⟩ := hstep
    have hleaf := (mem_leavesOf hI).1 hu
    have hnot : u ∉ S := hleaf.1
    refine ⟨seb_ancClosed_insert_aux hI hleaf, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with hvu | hv
      · rw [hvu, mem_internalSet_iff hc]
        exact ⟨hcap, hdep⟩
      · exact hsub hv
    · first
      | (rw [Finset.card_insert_of_notMem hnot, hcard]; done)
      | (simp [hnot, hcard]; done)

/-- **At `s*` the chain stops**: every leaf of the threshold paving holds at most `cap` points. -/
theorem seb_no_step_at_threshold (hc : AtDepth D c) (hG : CondG D cap c) :
    ¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S' := by
  rintro ⟨S', u, hu, -, hcap, -⟩
  rw [mem_leavesOf (ancClosed_internalSet hc)] at hu
  have hnot : ¬ InternalD D cap c u := fun h => hu.1 ((mem_internalSet_iff hc).2 h)
  exact hnot ⟨hcap, internal_depth_lt (u := u) hc hG hcap⟩

/-- **The chain cannot stop early.** Below `S_#`, some leaf holds more than `cap` points, the leaf with the largest
count is splittable by (G), and the leaf cap is not reached. -/
theorem seb_step_exists (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S : Finset Label} (hI : AncClosed (· ∈ S)) (hsub : S ⊆ internalSet cap c D)
    (hne : S ≠ internalSet cap c D) : ∃ S', SEBStep D cap mbar c S S' := by
  have hss : S ⊂ internalSet cap c D := by
    first
    | exact Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
    | exact HasSubset.Subset.ssubset_of_ne hsub hne
  have hex : ∃ v ∈ internalSet cap c D, v ∉ S := by
    first
    | exact Finset.exists_of_ssubset hss
    | (by_cases h : ∃ v ∈ internalSet cap c D, v ∉ S
       · exact h
       · exfalso
         apply hne
         ext x
         constructor
         · intro hx
           exact hsub hx
         · intro hx
           by_cases hxS : x ∈ S
           · exact hxS
           · exact (h ⟨x, hx, hxS⟩).elim)
  obtain ⟨v, hvT, hvS⟩ := hex
  obtain ⟨k, -, hw⟩ := exists_leafOf hI hvS
  have hwL : truncate k v ∈ leavesOf S := (mem_leavesOf hI).2 hw
  obtain ⟨u, huL, hmax⟩ := Finset.exists_max_image (leavesOf S) (mass c) ⟨_, hwL⟩
  have hvint : cap < mass c v := ((mem_internalSet_iff hc).1 hvT).1
  have hwm : cap < mass c (truncate k v) := Nat.lt_of_lt_of_le hvint (mass_le_mass_truncate hc k v)
  have hum : cap < mass c u := Nat.lt_of_lt_of_le hwm (hmax _ hwL)
  have hcardL := card_leavesOf hI
  have hlt : S.card < (internalSet cap c D).card := by
    first
    | exact Finset.card_lt_card hss
    | exact Finset.card_strictMono hss
  have hT := card_internalSet_le cap c D
  exact ⟨insert u S, u, huL, hmax, hum, internal_depth_lt (u := u) hc hG hum, by omega, rfl⟩

/-- **Lem-SEB.** Assume (G) and `mbar > D * floor(n / (cap + 1))`. Every run of SEBTreeMC from the root, whatever
the tie-breaking, makes at most `|S_#|` splits, and a reachable state is terminal exactly when it is `S_#`: the
chain terminates in the threshold paving `s*`. -/
theorem lem_seb (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    k ≤ (internalSet cap c D).card ∧
      ((¬ ∃ S', SEBStep D cap mbar c S S') ↔ S = internalSet cap c D) := by
  obtain ⟨hI, hsub, hcard⟩ := reach_inv hc hr
  refine ⟨?_, ⟨fun hstop => ?_, fun hS => ?_⟩⟩
  · rw [← hcard]
    exact Finset.card_le_card hsub
  · by_cases hne : S = internalSet cap c D
    · exact hne
    · exfalso
      exact hstop (seb_step_exists hc hG hm hI hsub hne)
  · rw [hS]
    exact seb_no_step_at_threshold hc hG

/-- **Thm-Exact, combinatorial core.** Assume (G) and `mbar > D * floor(n / (cap + 1))`. Let `W` be the merge's
output, with Lem-Merge's (b) `#(w) <= cap`, (c) `w` the root or `#(parent w) > cap`, coverage of every stored label,
and every output node holding a point. Then for every run of SEBTreeMC that stops, `W` is exactly the set of leaves
of the terminal paving that hold points: the distributed merge and the single-machine chain give the same
histogram. -/
theorem thm_exact (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {W : Set Label} (hb : ∀ w ∈ W, mass c w ≤ cap) (hcp : ∀ w ∈ W, w = [] ∨ cap < mass c (parent w))
    (hcover : ∀ l ∈ c.support, ∃ w ∈ W, truncate w.length l = w) (hpos : ∀ w ∈ W, 0 < mass c w)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (u : Label) : u ∈ W ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  have hS := ((lem_seb hc hG hm hr).2).1 hstop
  obtain ⟨hleafW, hWleaf⟩ := output_eq_leaves hc hb hcp hcover
  rw [hS]
  show u ∈ W ↔ u ∈ leafSet D cap c ∧ 0 < mass c u
  rw [mem_leafSet hc, isLeafD_iff hc hG]
  exact ⟨fun hu => ⟨hleafW u hu, hpos u hu⟩, fun h => hWleaf u h.1 h.2⟩

/-- **Thm-Exact for the merge walk.** Assume (G) and `mbar > D * floor(n / (cap + 1))`. Run the walk `W(0)` and
raise (`MergeWalk.mergeOutput`) over atoms listed in strictly left-right order, each holding at most `cap` points
and at least one, together covering every stored label (on the driver: the local outputs, by
`MergeWalk.mass_localCounts` and `MergeWalk.local_outputs_not_nested` under a safe `delta`). Then the merge's
output is exactly the set of point-holding leaves of every terminal run of SEBTreeMC. -/
theorem thm_exact_merge (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hcapA : ∀ x ∈ x0 :: rest, mass c x ≤ cap) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (u : Label) : u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  obtain ⟨hA, hB, hpos⟩ := lem_merge hc x0 rest hsort hcapA hposA hcovA
  have hS := ((lem_seb hc hG hm hr).2).1 hstop
  rw [hS]
  show u ∈ mergeOutput cap c x0 rest ↔ u ∈ leafSet D cap c ∧ 0 < mass c u
  rw [mem_leafSet hc, isLeafD_iff hc hG]
  exact ⟨fun hu => ⟨hA u hu, hpos u hu⟩, fun h => hB u h.1 h.2⟩

/-- **Thm-Exact, one machine, with no hypothesis on the walk.** Assume (G) and `mbar > D * floor(n / (cap + 1))`.
List the stored labels in strictly left-right order (the Scala sorts them by `leftRightOrd`). The walk-and-raise
merge over them returns exactly the point-holding leaves of every terminal run of SEBTreeMC, whatever its
tie-breaking. -/
theorem thm_exact_single (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ c.support ↔ l ∈ x0 :: rest)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (u : Label) : u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf S ∧ 0 < mass c u :=
  thm_exact_merge hc hG hm x0 rest hsort
    (fun x hx => by
      have hxs := (hlist x).2 hx
      rw [mass_eq_apply_of_depth hc (hc x hxs)]
      exact hG x (hc x hxs))
    (fun x hx => by
      have hxs := (hlist x).2 hx
      rw [mass_eq_apply_of_depth hc (hc x hxs)]
      have hne : c x ≠ 0 := Finsupp.mem_support_iff.1 hxs
      first
      | exact Nat.pos_of_ne_zero hne
      | omega)
    (fun l hl => ⟨l, (hlist l).1 hl, ancOrSelf_refl l⟩) hr hstop u

/-- **Thm-Exact, distributed.** Assume (G), `mbar > D * floor(n / (cap + 1))`, and a SAFE depth limit `delta` for
the partitioner `part` (Dfn-Safe). Let `E p` be the emitted subtrees of partition `p`'s local walk: non-nested,
each within `cap` on the partition's count map, nonempty, of depth `>= delta`, covering the partition's stored
labels (`MergeWalk.local_walk_props` proves this for the local walk `W(delta)` over the partition's sorted labels;
`E p = ∅` for an empty partition). List the raised local outputs (`MergeWalk.driverAtoms`, an antichain by
`MergeWalk.driver_atoms_antichain`) in strictly left-right order and run the driver's walk `W(0)` over them.
Then the result is exactly the set of point-holding leaves of every terminal run of SEBTreeMC on one machine:
distributing does not change the estimator. -/
theorem thm_exact_distributed (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c) {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p,
      mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ E)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (u : Label) : u ∈ mergeOutput cap c y0 ys ↔ u ∈ leavesOf S ∧ 0 < mass c u :=
  thm_exact_merge hc hG hm y0 ys hsort
    (fun y hy => (driver_atom_props hE hloc hcovL hsafe ((hlist y).1 hy)).1)
    (fun y hy => (driver_atom_props hE hloc hcovL hsafe ((hlist y).1 hy)).2)
    (fun l hl => by
      obtain ⟨y, hy, hyl⟩ := driver_atoms_cover hE hloc hcovL l hl
      exact ⟨y, (hlist y).2 hy, hyl⟩)
    hr hstop u

/-! ### Split counts never increase along SEBTreeMC -/

/-- Splitting a leaf keeps the split set ancestor-closed. -/
theorem ancClosed_insert_leaf {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label} (hu : u ∈ leavesOf S) :
    AncClosed (· ∈ insert u S) :=
  seb_ancClosed_insert_aux hI ((mem_leavesOf hI).1 hu)

/-- **Monotonicity of the split counts.** If SEBTreeMC splits `u`, a leaf of `S` holding the largest count, then every
leaf of the next paving holds at most `#(u)` points; so the next split's count is at most `#(u)`, and along a run the
split counts are non-increasing (the "MC path under SEB, going back"). -/
theorem seb_split_noninc (hc : AtDepth D c) {S : Finset Label} (hI : AncClosed (· ∈ S)) {u u' : Label}
    (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u)
    (hu' : u' ∈ leavesOf (insert u S)) : mass c u' ≤ mass c u := by
  have hI' := ancClosed_insert_leaf hI hu
  have hleaf := (mem_leavesOf hI').1 hu'
  have hnot : u' ∉ insert u S := hleaf.1
  have hnu : u' ≠ u := fun h => hnot (Finset.mem_insert.2 (Or.inl h))
  have hnS : u' ∉ S := fun h => hnot (Finset.mem_insert.2 (Or.inr h))
  rcases hleaf.2 with h0 | hp
  · apply hmax
    rw [mem_leavesOf hI]
    exact ⟨hnS, Or.inl h0⟩
  · change parent u' ∈ insert u S at hp
    rw [Finset.mem_insert] at hp
    rcases hp with hpu | hpS
    · cases u' with
      | nil =>
        change [] = u at hpu
        exact absurd hpu hnu
      | cons b v =>
        change v = u at hpu
        rw [← hpu]
        exact mass_child_le hc b v
    · apply hmax
      rw [mem_leavesOf hI]
      exact ⟨hnS, Or.inr hpS⟩

/-! ### Backtracking retraces the run -/

/-- Along any run of SEBTreeMC, every split node is at least as heavy as every current leaf. -/
theorem reach_internal_heavier (hc : AtDepth D c) {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    ∀ v ∈ S, ∀ w ∈ leavesOf S, mass c w ≤ mass c v := by
  induction hr with
  | zero =>
    intro v hv
    first
    | (simp at hv; done)
    | exact absurd hv (Finset.notMem_empty v)
  | @succ k S S' hr' hstep ih =>
    obtain ⟨hI, -, -⟩ := reach_inv hc hr'
    obtain ⟨u, hu, hmax, -, -, -, rfl⟩ := hstep
    intro v hv w hw
    have hwu := seb_split_noninc hc hI hu hmax hw
    rw [Finset.mem_insert] at hv
    rcases hv with hvu | hv
    · rw [hvu]
      exact hwu
    · exact Nat.le_trans hwu (ih v hv u hu)

/-- **The last split is a least-count cherry.** If a run reaches `S` and then splits the max-count leaf `u`, then
`u` is a cherry of `insert u S` and no split node of `insert u S` holds fewer points; merging it gives back `S`. -/
theorem seb_last_split (hc : AtDepth D c) {k : ℕ} {S : Finset Label} {u : Label}
    (hr : ReachIn D cap mbar c k S) (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u) :
    IsCherry (insert u S) u ∧ (∀ v ∈ insert u S, mass c u ≤ mass c v) ∧ (insert u S).erase u = S := by
  obtain ⟨hI, -, -⟩ := reach_inv hc hr
  have hleaf := (mem_leavesOf hI).1 hu
  have hnotu : u ∉ S := hleaf.1
  have huS : u ∈ insert u S := Finset.mem_insert.2 (Or.inl rfl)
  have hchild : ∀ b : Bool, (b :: u) ∉ insert u S := by
    intro b h
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · have hl := congrArg List.length h
      first
      | (simp at hl; done)
      | (have hl' : u.length + 1 = u.length := hl
         omega)
    · have hb : truncate u.length (b :: u) ∈ S := hI u.length (b :: u) h
      rw [truncate_length_cons] at hb
      exact hnotu hb
  have herase : (insert u S).erase u = S := by
    first
    | exact Finset.erase_insert hnotu
    | (ext x
       rw [Finset.mem_erase, Finset.mem_insert]
       constructor
       · rintro ⟨hxu, hx | hx⟩
         · exact absurd hx hxu
         · exact hx
       · intro hx
         refine ⟨fun hxu => hnotu ?_, Or.inr hx⟩
         rw [← hxu]
         exact hx)
  refine ⟨⟨huS, hchild false, hchild true⟩, ?_, herase⟩
  intro v hv
  rw [Finset.mem_insert] at hv
  rcases hv with hvu | hv
  · exact Nat.le_of_eq (congrArg (mass c) hvu.symm)
  · exact reach_internal_heavier hc hr v hv u hu

/-- **Reversal.** When the split nodes hold distinct counts, the last split is the ONLY least-count cherry: so
backtracking by merging the least-count cherry undoes the run's splits one by one, in reverse order. -/
theorem seb_reverse_unique (hc : AtDepth D c) {k : ℕ} {S : Finset Label} {u : Label}
    (hr : ReachIn D cap mbar c k S) (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u)
    (hinj : ∀ v ∈ insert u S, ∀ v' ∈ insert u S, mass c v = mass c v' → v = v')
    {v : Label} (hv : IsCherry (insert u S) v) (hmin : ∀ v' ∈ insert u S, mass c v ≤ mass c v') : v = u := by
  have huS : u ∈ insert u S := Finset.mem_insert.2 (Or.inl rfl)
  obtain ⟨-, hmin_u, -⟩ := seb_last_split hc hr hu hmax
  have h1 := hmin u huS
  have h2 := hmin_u v hv.1
  exact hinj v hv.1 u huS (Nat.le_antisymm h1 h2)

/-! ### Lem-Backtrack: every backtrack path from `s*`, reversed, is a run of SEBTreeMC

Backtracking from the threshold paving merges, at each step, a cherry of least count, under ANY tie-breaking
(`BackStep`, `BackFrom`). Reversed, every such path is a run of SEBTreeMC (`back_step_is_seb`), and every state on
it is reachable by SEBTreeMC from the root (`reach_of_back`): the candidates the search backtracks to are states of
the chain. No tie rule is needed, because `SEBStep` leaves ties open. -/

/-- **Backtracking's invariant**, from `s*` (`T = S_#`): the split set stays ancestor-closed and inside `S_#`, and
every node already merged holds at most as many points as every node still split (the merges come in
non-decreasing count order). -/
theorem back_inv (hc : AtDepth D c) {S : Finset Label} (hb : BackFrom (internalSet cap c D) c S) :
    AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
      ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v := by
  induction hb with
  | start =>
    refine ⟨ancClosed_internalSet hc, ?_, fun w hw hwS => absurd hw hwS⟩
    first
    | exact Finset.Subset.refl _
    | (intro x hx
       exact hx)
  | @step S S' _ hstep ih =>
    obtain ⟨hI, hsub, hord⟩ := ih
    obtain ⟨u, hu, hmin, rfl⟩ := hstep
    refine ⟨ancClosed_erase_cherry hI hu, ?_, ?_⟩
    · first
      | exact (Finset.erase_subset u S).trans hsub
      | (intro x hx
         exact hsub (Finset.mem_erase.1 hx).2)
    · intro w hw hwS v hv
      rw [Finset.mem_erase] at hv
      by_cases hwu : w = u
      · -- the node just merged is no heavier than any node still split: there is a cherry below it
        rw [hwu]
        obtain ⟨x, hx, hvx⟩ := exists_cherry_below hv.2
        exact Nat.le_trans (hmin x hx) (mass_mono hc hvx)
      · have hwS' : w ∉ S := fun h => hwS (Finset.mem_erase.2 ⟨hwu, h⟩)
        exact hord w hw hwS' v hv.2

/-- **Each backtracking step, reversed, is a step of SEBTreeMC** (under (G) and `mbar > D * floor(n / (cap + 1))`):
the merged node is a leaf of the smaller paving holding the largest count, more than `cap` points, at depth `< D`,
with fewer than `mbar` leaves. -/
theorem back_step_is_seb (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S S' : Finset Label} (hb : BackFrom (internalSet cap c D) c S) (hstep : BackStep c S S') :
    SEBStep D cap mbar c S' S := by
  obtain ⟨hI, hsub, hord⟩ := back_inv hc hb
  obtain ⟨u, hu, hmin, rfl⟩ := hstep
  have hI' := ancClosed_erase_cherry hI hu
  have huT : InternalD D cap c u := (mem_internalSet_iff hc).1 (hsub hu.1)
  have hucap : cap < mass c u := huT.1
  have hnot : u ∉ S.erase u := fun h => (Finset.mem_erase.1 h).1 rfl
  have hleaf : u ∈ leavesOf (S.erase u) := by
    rw [mem_leavesOf hI']
    refine ⟨hnot, ?_⟩
    cases u with
    | nil => exact Or.inl rfl
    | cons b w =>
      refine Or.inr ?_
      have hw : truncate w.length (b :: w) ∈ S := hI w.length (b :: w) hu.1
      rw [truncate_length_cons] at hw
      show w ∈ S.erase (b :: w)
      refine Finset.mem_erase.2 ⟨fun h => ?_, hw⟩
      have hl := congrArg List.length h
      first
      | (simp at hl; done)
      | (have hl' : w.length = w.length + 1 := hl
         omega)
  have hins : S = insert u (S.erase u) := by
    first
    | exact (Finset.insert_erase hu.1).symm
    | (ext x
       rw [Finset.mem_insert, Finset.mem_erase]
       constructor
       · intro hx
         by_cases hxu : x = u
         · exact Or.inl hxu
         · exact Or.inr ⟨hxu, hx⟩
       · rintro (hxu | ⟨_, hx⟩)
         · rw [hxu]
           exact hu.1
         · exact hx)
  refine ⟨u, hleaf, ?_, hucap, huT.2, ?_, hins⟩
  · -- the merged node is the heaviest leaf
    intro v hv
    rw [mem_leavesOf hI'] at hv
    have hvS : v ∉ S.erase u := hv.1
    by_cases hvu : v = u
    · exact Nat.le_of_eq (congrArg (mass c) hvu)
    · have hvS' : v ∉ S := fun h => hvS (Finset.mem_erase.2 ⟨hvu, h⟩)
      by_cases hvT : v ∈ internalSet cap c D
      · exact hord v hvT hvS' u hu.1
      · -- not in `S_#`: under (G) it holds at most `cap` points
        have hvcap : mass c v ≤ cap := by
          rcases Nat.lt_or_ge cap (mass c v) with hgt | hle
          · exfalso
            exact hvT ((mem_internalSet_iff hc).2 ⟨hgt, internal_depth_lt (u := v) hc hG hgt⟩)
          · exact hle
        exact Nat.le_trans hvcap (Nat.le_of_lt hucap)
  · -- the leaf cap is not reached
    have hcardL := card_leavesOf hI'
    have hcardE := Finset.card_erase_of_mem hu.1
    have hcardS := Finset.card_le_card hsub
    have hT := card_internalSet_le cap c D
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨u, hu.1⟩
    omega

/-- **Lem-Backtrack.** Every state reached by backtracking from `s*`, under any tie-breaking, is reachable from the
root by SEBTreeMC, in as many steps as it has split nodes. -/
theorem reach_of_back (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar) :
    ∀ (n : ℕ) (S : Finset Label), S.card = n → BackFrom (internalSet cap c D) c S → ReachIn D cap mbar c n S
  | 0, S, hn, _ => by
    have hS : S = ∅ := by
      first
      | exact Finset.card_eq_zero.1 hn
      | simpa using hn
    rw [hS]
    exact ReachIn.zero
  | n + 1, S, hn, hb => by
    classical
    obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨x0, hx0, -⟩ := exists_cherry_below hv0
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (S.filter (IsCherry S)) (mass c)
      ⟨x0, Finset.mem_filter.2 ⟨hx0.1, hx0⟩⟩
    rw [Finset.mem_filter] at hu
    have hstep : BackStep c S (S.erase u) :=
      ⟨u, hu.2, fun v hv => hmin v (Finset.mem_filter.2 ⟨hv.1, hv⟩), rfl⟩
    have hcard : (S.erase u).card = n := by
      have he := Finset.card_erase_of_mem hu.1
      omega
    have ih := reach_of_back hc hG hm n (S.erase u) hcard (BackFrom.step hb hstep)
    exact ReachIn.succ ih (back_step_is_seb hc hG hm hb hstep)

end ProveDog.DecisionTheory.L1MDE.Exact

#print axioms ProveDog.DecisionTheory.L1MDE.Exact.parent_eq_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.reach_inv
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.seb_no_step_at_threshold
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.seb_step_exists
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.lem_seb
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.thm_exact
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.thm_exact_merge
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.thm_exact_single
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.thm_exact_distributed
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.ancClosed_insert_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.seb_split_noninc
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.reach_internal_heavier
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.seb_last_split
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.seb_reverse_unique
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.back_inv
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.back_step_is_seb
#print axioms ProveDog.DecisionTheory.L1MDE.Exact.reach_of_back
