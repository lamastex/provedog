/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Union
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB, SEBTreeMC reaches the threshold paving: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEB. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions (Dfn-SEB's count
criterion `CountCrit` and the priority `psiD` of the threshold section) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEB`, which
this module never imports. It imports the Defs layers of SEB, Exact, PQThreshold, ThresholdPaving, CountMap and Labels,
the proof modules of Exact (for its frozen `reach_inv`, with `SEBStep` and `ReachIn` from its Defs), PQThreshold (for
its frozen `splitRun_inv`, with `SplitRun` and `IsMaxLeaf` from its Defs) and ThresholdPaving (for its frozen
`exists_leafOf`, `mem_leavesOf`, `card_leavesOf`, `mem_internalSet_iff`, `mem_internalSet`, `ancClosed_internalD`,
`ancClosed_internalSet`, `internal_depth_lt` and `card_internalSet_le`) and Union (for its frozen `ancClosed_empty`), all
cited, never re-proved, and the Mathlib files of the Statements layer (no tactic file: every tactic used is core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/SEB.lean` (namespace `ProveDog.DecisionTheory.L1MDE.SEB`, unchanged), with
`IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact` and
`ProveDog.L1MDE.PQThreshold` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact` and
`ProveDog.DecisionTheory.L1MDE.PQThreshold`. The source's two definitions are not here: they are the Defs layer's. The
proofs are moved to Lean v4.36.0. Every hypothesis is the statement's own. Where a proof differs from the source's:
- The opens are the Statements layer's, so PQThreshold's `splitRun_inv` (opened by the source) is named in full
  (`sebRun_inv`).
- The source's `ProveDog.L1MDE.Union.ancClosed_empty` (`sebRun_inv`) is cited as the release's
  `ProveDog.RegularPaving.Union.ancClosed_empty`, by its full name.
- Two private helpers. `seb_psiD_of_lt_aux` and `seb_psiD_of_not_lt_aux` evaluate `psiD` at depth `< D` and at depth
  `>= D`; they hold the
  source's `if_pos` / `if_neg` rewrites, each by `first` over `unfold psiD` with `simp [h]`, `unfold psiD` with `split`,
  and a `show` of the unfolded `if` with the deprecated `if_pos` / `if_neg` last. `isMaxLeaf_psiD_iff` states its
  priority comparisons on `psiD` (the source's `have hle` and `show` restated them on the unfolded `if`) and rewrites
  with the two helpers.
- Tactics outside core are replaced: `by_contra` (`sebStep_iff_psiD`) by a case split on `Nat.lt_or_ge`, the
  conclusion becoming a `have`; `right` (`seb_stop_iff`) by `refine Or.inr ?_`.
- Order lemmas: `not_lt.1` (`exists_of_not_countCrit`, `countCrit_iff`, `seb_stop_iff`) becomes a case split on
  `Nat.lt_or_ge`; `lt_of_lt_of_le` (`seb_stop_iff`, `sebStep_iff_psiD`, `maxLeaf_mem_internalSet`) becomes
  `Nat.lt_of_lt_of_le`; `le_rfl` (`sebRun_card_le`, `lem_seb_noG`) becomes `Nat.le_refl`; `lt_of_le_of_lt`
  (`lem_seb_noG_threshold_bound`, a term proof in the source) becomes a `have` closed by `omega`. The two `by_cases`
  on the depths of `u` and `v` in `isMaxLeaf_psiD_iff` become case splits on `Nat.lt_or_ge`.
- Implicits are named where the source let a later argument fix them: `isMaxLeaf_psiD_iff (D := D) (c := c) (S := S)
  (u := u)` (`sebStep_iff_psiD`, `maxLeaf_mem_internalSet`), `internal_depth_lt (u := _)` (`seb_stop_iff`,
  `sebStep_iff_psiD`), `sebRun_inv (cap := cap)` (`lem_seb_noG`); a `by omega` argument is given its type
  (`show 0 < mbar by omega` in `lem_seb_noG_bound` and `lem_seb_noG_threshold`; the card bound in `seb_stopped` as a
  `have`). The `InternalD` pairs (`countCrit_iff`, `maxLeaf_mem_internalSet`) and the `S ⊂ S_{cap,D}` step
  (`seb_stopped`) are stated as `have`s.
- `sebRun_inv` states its subset step as a `have` proved by `intro` (the source's `fun v hv`), and its card step from
  `(∅ : Finset Label).card = 0` with `omega` (the source's `rw [hcard, Finset.card_empty, Nat.zero_add]`).
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `countCrit_iff` (`Finset.exists_of_ssubset` with `Finset.ssubset_iff_subset_ne`, against `Finset.not_subset` with
  `Finset.Subset.antisymm`), `seb_stopped` (`Finset.eq_of_subset_of_card_le` against
  `Finset.eq_of_superset_of_card_ge`; `Finset.ssubset_iff_subset_ne` against `Finset.ssubset_def`), `sebRun_inv`
  (`Finset.card_empty` against `rfl`; `Finset.notMem_empty` against `simp at h`), and the two `psiD` helpers.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEB

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Exact
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun IsMaxLeaf)

variable {D cap mbar : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- At depth `< D`, `ψ_D` is the count (the source's `if_pos` step). -/
private theorem seb_psiD_of_lt_aux {u : Label} (h : u.length < D) : psiD D c u = (mass c u : ℤ) := by
  first
  | (unfold psiD
     simp [h]
     done)
  | (unfold psiD
     split <;> (first | rfl | contradiction))
  | (show (if u.length < D then (mass c u : ℤ) else -1) = (mass c u : ℤ)
     rw [if_pos h])

/-- At depth `>= D`, `ψ_D` is `-1` (the source's `if_neg` step). -/
private theorem seb_psiD_of_not_lt_aux {u : Label} (h : ¬ u.length < D) : psiD D c u = -1 := by
  first
  | (unfold psiD
     simp [h]
     done)
  | (unfold psiD
     split <;> (first | rfl | contradiction))
  | (show (if u.length < D then (mass c u : ℤ) else -1) = -1
     rw [if_neg h])

/-! ### The count criterion, and the proof's steps without (G) -/

/-- When the count criterion fails, some splittable leaf holds more than `cap` points. -/
theorem exists_of_not_countCrit {S : Finset Label} (hcc : ¬ CountCrit D cap c S) :
    ∃ w ∈ leavesOf S, w.length < D ∧ cap < mass c w := by
  by_cases h : ∃ w ∈ leavesOf S, w.length < D ∧ cap < mass c w
  · exact h
  · exfalso
    apply hcc
    intro v hv hvD
    rcases Nat.lt_or_ge cap (mass c v) with hlt | hge
    · exact False.elim (h ⟨v, hv, hvD, hlt⟩)
    · exact hge

/-- **Lem-SEB's proof, "no early stop" (no (G)).** For an ancestor-closed split set `S ⊆ S_{cap,D}`, the count
criterion holds exactly when `S = S_{cap,D}`. Below `S_{cap,D}`, the leaf of `S` above an unsplit node of `S_{cap,D}`
lies in `S_{cap,D}`: it is splittable and holds more than `cap` points. At `S_{cap,D}`, a leaf of depth `< D` is
outside `S_{cap,D}`. -/
theorem countCrit_iff (hc : AtDepth D c) {S : Finset Label} (hI : AncClosed (· ∈ S))
    (hsub : S ⊆ internalSet cap c D) : CountCrit D cap c S ↔ S = internalSet cap c D := by
  constructor
  · intro hcc
    by_cases hne : S = internalSet cap c D
    · exact hne
    · have hex : ∃ v ∈ internalSet cap c D, v ∉ S := by
        first
        | exact Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        | exact Finset.not_subset.1 (fun h => hne (Finset.Subset.antisymm hsub h))
      obtain ⟨v, hvT, hvS⟩ := hex
      obtain ⟨j, -, hw⟩ := exists_leafOf hI hvS
      have hwT : InternalD D cap c (truncate j v) :=
        ancClosed_internalD hc j v ((mem_internalSet_iff hc).1 hvT)
      have h1 : cap < mass c (truncate j v) := hwT.1
      have h2 : mass c (truncate j v) ≤ cap := hcc (truncate j v) ((mem_leavesOf hI).2 hw) hwT.2
      exfalso
      omega
  · intro hS
    rw [hS]
    intro v hv hvD
    rw [mem_leavesOf (ancClosed_internalSet hc)] at hv
    rcases Nat.lt_or_ge cap (mass c v) with h | h
    · have hin : InternalD D cap c v := ⟨h, hvD⟩
      exact False.elim (hv.1 ((mem_internalSet_iff hc).2 hin))
    · exact h

/-- **Lem-SEB's proof, "exactly when" (no (G)).** Let `S` be a state of `k` splits, ancestor-closed inside
`S_{cap,D}`, with `k < mbar` (each split made with fewer than `mbar` leaves), at which the chain has stopped: by its
count criterion or by its leaf cap. It stopped by its count criterion iff `mbar > |S_{cap,D}|`, and then
`S = S_{cap,D}`; if `mbar <= |S_{cap,D}|`, the leaf cap stopped it after `mbar - 1` splits, strictly inside
`S_{cap,D}`. -/
theorem seb_stopped (hc : AtDepth D c) {k : ℕ} {S : Finset Label} (hI : AncClosed (· ∈ S))
    (hsub : S ⊆ internalSet cap c D) (hcard : S.card = k) (hk : k < mbar)
    (hstop : CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card) :
    (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
      (CountCrit D cap c S → S = internalSet cap c D) ∧
      (mbar ≤ (internalSet cap c D).card → k + 1 = mbar ∧ S ⊂ internalSet cap c D) := by
  have hiff := countCrit_iff hc hI hsub
  have hL := card_leavesOf hI
  refine ⟨⟨fun hcc => ?_, fun hlt => ?_⟩, hiff.1, fun hge => ?_⟩
  · have h2 : S.card = (internalSet cap c D).card := by rw [hiff.1 hcc]
    omega
  · rcases hstop with hcc | hm
    · exact hcc
    · have hle : (internalSet cap c D).card ≤ S.card := by omega
      have hST : S = internalSet cap c D := by
        first
        | exact Finset.eq_of_subset_of_card_le hsub hle
        | exact (Finset.eq_of_superset_of_card_ge hsub hle).symm
      exact hiff.2 hST
  · rcases hstop with hcc | hm
    · have h2 : S.card = (internalSet cap c D).card := by rw [hiff.1 hcc]
      exfalso
      omega
    · have hne : S ≠ internalSet cap c D := fun hS => by
        have h2 : S.card = (internalSet cap c D).card := by rw [hS]
        omega
      have hss : S ⊂ internalSet cap c D := by
        first
        | exact Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
        | exact Finset.ssubset_def.2 ⟨hsub, fun h => hne (Finset.Subset.antisymm hsub h)⟩
      exact ⟨by omega, hss⟩

/-! ### On Exact's chain -/

/-- Along every run of Exact's chain with leaf cap `mbar ≥ 1`, the number of splits stays below `mbar`: each split is
made with fewer than `mbar` leaves, one more than the splits before it. -/
theorem reach_lt_mbar (hc : AtDepth D c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) : k < mbar := by
  cases hr with
  | zero => exact hmbar
  | @succ j S0 S' hr0 hstep =>
    obtain ⟨hI, -, hcard⟩ := reach_inv hc hr0
    obtain ⟨_, -, -, -, -, hlt, -⟩ := hstep
    have hL := card_leavesOf hI
    omega

/-- **Lem-SEB on Exact's chain, "only when" and the terminal state, no (G).** On every run (any tie-breaking) with
leaf cap `mbar ≥ 1`, a state meeting the count criterion (so a stop by the count criterion) is `s*_D`, and then
`mbar > |S_{cap,D}|`. -/
theorem reach_countCrit (hc : AtDepth D c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) (hcc : CountCrit D cap c S) :
    S = internalSet cap c D ∧ (internalSet cap c D).card < mbar := by
  obtain ⟨hI, hsub, hcard⟩ := reach_inv hc hr
  have hS := (countCrit_iff hc hI hsub).1 hcc
  have hk := reach_lt_mbar hc hmbar hr
  have h2 : S.card = (internalSet cap c D).card := by rw [hS]
  exact ⟨hS, by omega⟩

/-- **Under (G), Exact's stop is Dfn-SEB's stop.** Exact's chain cannot step at `S` exactly when the count criterion
holds or the paving has `mbar` leaves: under (G) a leaf of largest count above `cap` is splittable. -/
theorem seb_stop_iff (hc : AtDepth D c) (hG : CondG D cap c) (S : Finset Label) :
    (¬ ∃ S', SEBStep D cap mbar c S S') ↔ CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card := by
  constructor
  · intro hstop
    by_cases hcc : CountCrit D cap c S
    · exact Or.inl hcc
    · refine Or.inr ?_
      obtain ⟨w, hwL, -, hwm⟩ := exists_of_not_countCrit hcc
      obtain ⟨u, huL, hmax⟩ := Finset.exists_max_image (leavesOf S) (mass c) ⟨w, hwL⟩
      have hum : cap < mass c u := Nat.lt_of_lt_of_le hwm (hmax w hwL)
      rcases Nat.lt_or_ge (leavesOf S).card mbar with hlt | hge
      · exact False.elim
          (hstop ⟨insert u S, u, huL, hmax, hum, internal_depth_lt (u := u) hc hG hum, hlt, rfl⟩)
      · exact hge
  · rintro (hcc | hm)
    · rintro ⟨_, u, hu, -, hcap, hdep, -, -⟩
      have h1 := hcc u hu hdep
      omega
    · rintro ⟨_, _, -, -, -, -, hlt, -⟩
      omega

/-- **Lem-SEB on Exact's chain, under (G).** Let a run (any tie-breaking) with leaf cap `mbar ≥ 1` stop at `S` after
`k` splits. It stopped by its count criterion iff `mbar > |S_{cap,D}|`, and then `S = s*_D` (`s*` under (G)); if
`mbar <= |S_{cap,D}|`, the leaf cap stopped it after `mbar - 1` splits, strictly inside `S_{cap,D}`. `Exact.lem_seb`
is the case `mbar > D * floor(n / (cap + 1))`. -/
theorem lem_seb_iff (hc : AtDepth D c) (hG : CondG D cap c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S') :
    (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
      (CountCrit D cap c S → S = internalSet cap c D) ∧
      (mbar ≤ (internalSet cap c D).card → k + 1 = mbar ∧ S ⊂ internalSet cap c D) := by
  obtain ⟨hI, hsub, hcard⟩ := reach_inv hc hr
  exact seb_stopped hc hI hsub hcard (reach_lt_mbar hc hmbar hr) ((seb_stop_iff hc hG S).1 hstop)

/-! ### Without (G): SEBTreeMC as the splitting queue of `ψ_D` -/

/-- **SEBTreeMC is the splitting queue of `ψ_D`** (the threshold section: "as long as a splittable leaf exists, a
splittable leaf of largest count is a leaf of largest `ψ_D`"), and conversely. -/
theorem isMaxLeaf_psiD_iff {S : Finset Label} {u : Label} (hex : ∃ w ∈ leavesOf S, w.length < D) :
    IsMaxLeaf (psiD D c) S u ↔
      u ∈ leavesOf S ∧ u.length < D ∧ ∀ v ∈ leavesOf S, v.length < D → mass c v ≤ mass c u := by
  obtain ⟨w, hwL, hwD⟩ := hex
  constructor
  · rintro ⟨hu, hmax⟩
    have huD : u.length < D := by
      have h1 : psiD D c w ≤ psiD D c u := hmax w hwL
      rcases Nat.lt_or_ge u.length D with huD | huD
      · exact huD
      · rw [seb_psiD_of_lt_aux (c := c) hwD,
          seb_psiD_of_not_lt_aux (c := c) (show ¬ u.length < D by omega)] at h1
        omega
    refine ⟨hu, huD, fun v hv hvD => ?_⟩
    have h1 : psiD D c v ≤ psiD D c u := hmax v hv
    rw [seb_psiD_of_lt_aux (c := c) hvD, seb_psiD_of_lt_aux (c := c) huD] at h1
    omega
  · rintro ⟨hu, huD, hmax⟩
    refine ⟨hu, fun v hv => ?_⟩
    show psiD D c v ≤ psiD D c u
    rw [seb_psiD_of_lt_aux (c := c) huD]
    rcases Nat.lt_or_ge v.length D with hvD | hvD
    · rw [seb_psiD_of_lt_aux (c := c) hvD]
      have h2 := hmax v hv hvD
      omega
    · rw [seb_psiD_of_not_lt_aux (c := c) (show ¬ v.length < D by omega)]
      omega

/-- **Under (G), Exact's step is the `ψ_D` queue's step.** While the count criterion fails, a step of Exact's chain
is exactly a split of a leaf of largest `ψ_D` with fewer than `mbar` leaves (any tie-breaking on both sides): under
(G) a leaf holding more than `cap` points is splittable, so a splittable leaf of largest count has the largest count
over all leaves. With `seb_stop_iff`, Exact's chain under (G) is Dfn-SEB's chain, step by step. -/
theorem sebStep_iff_psiD (hc : AtDepth D c) (hG : CondG D cap c) {S S' : Finset Label}
    (hcc : ¬ CountCrit D cap c S) :
    SEBStep D cap mbar c S S' ↔
      (leavesOf S).card < mbar ∧ ∃ u, IsMaxLeaf (psiD D c) S u ∧ S' = insert u S := by
  constructor
  · rintro ⟨u, hu, hmax, -, hdep, hlt, hS'⟩
    have hmx : IsMaxLeaf (psiD D c) S u :=
      (isMaxLeaf_psiD_iff (D := D) (c := c) (S := S) (u := u) ⟨u, hu, hdep⟩).2
        ⟨hu, hdep, fun v hv _ => hmax v hv⟩
    exact ⟨hlt, u, hmx, hS'⟩
  · rintro ⟨hlt, u, hu, hS'⟩
    obtain ⟨w, hwL, hwD, hwm⟩ := exists_of_not_countCrit hcc
    obtain ⟨huL, huD, hmax⟩ :=
      (isMaxLeaf_psiD_iff (D := D) (c := c) (S := S) (u := u) ⟨w, hwL, hwD⟩).1 hu
    have hum : cap < mass c u := Nat.lt_of_lt_of_le hwm (hmax w hwL hwD)
    have hall : ∀ v ∈ leavesOf S, mass c v ≤ mass c u := by
      intro v hv
      rcases Nat.lt_or_ge cap (mass c v) with hvm | hvm
      · exact hmax v hv (internal_depth_lt (u := v) hc hG hvm)
      · omega
    exact ⟨u, huL, hall, hum, huD, hlt, hS'⟩

/-- **"The split nodes lie in `S_{cap,D}`."** While the count criterion fails, a leaf of largest `ψ_D` is a splittable
leaf of largest count, so it holds more than `cap` points: it lies in `S_{cap,D}`. -/
theorem maxLeaf_mem_internalSet (hc : AtDepth D c) {S : Finset Label} {u : Label}
    (hu : IsMaxLeaf (psiD D c) S u) (hcc : ¬ CountCrit D cap c S) : u ∈ internalSet cap c D := by
  obtain ⟨w, hwL, hwD, hwm⟩ := exists_of_not_countCrit hcc
  obtain ⟨-, huD, hmax⟩ := (isMaxLeaf_psiD_iff (D := D) (c := c) (S := S) (u := u) ⟨w, hwL, hwD⟩).1 hu
  have h1 := hmax w hwL hwD
  have h3 : cap < mass c u := Nat.lt_of_lt_of_le hwm h1
  have hin : InternalD D cap c u := ⟨h3, huD⟩
  exact (mem_internalSet_iff hc).2 hin

/-- Along a run of the `ψ_D` queue from the root that splits only while the count criterion fails, every state is
ancestor-closed, lies inside `S_{cap,D}`, and has one split node per step. -/
theorem sebRun_inv (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x) (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j)) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ θ j ⊆ internalSet cap c D ∧ (θ j).card = j := by
  intro j hj
  obtain ⟨hI, hcard, hmem⟩ :=
    ProveDog.DecisionTheory.L1MDE.PQThreshold.splitRun_inv ProveDog.RegularPaving.Union.ancClosed_empty hrun j hj
  have h0 : (∅ : Finset Label).card = 0 := by
    first
    | exact Finset.card_empty
    | rfl
  have hsub : θ j ⊆ internalSet cap c D := by
    intro v hv
    rcases hmem v hv with h | ⟨i, hi, rfl⟩
    · first
      | exact absurd h (Finset.notMem_empty v)
      | (simp at h; done)
    · exact maxLeaf_mem_internalSet hc (hrun.2 i (by omega)).1 (hgo i (by omega))
  exact ⟨hI, hsub, by omega⟩

/-- **A run makes at most `|S_{cap,D}|` splits.** A run of the `ψ_D` queue from the root that splits only while the
count criterion fails has its `k` split nodes inside `S_{cap,D}`, so `k <= |S_{cap,D}|`: no such run goes on past
`|S_{cap,D}|` splits. -/
theorem sebRun_card_le (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x) (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j)) :
    k ≤ (internalSet cap c D).card := by
  obtain ⟨-, hsub, hcard⟩ := sebRun_inv hc hrun hgo k (Nat.le_refl k)
  have h := Finset.card_le_card hsub
  omega

/-- **Lem-SEB without (G).** Run SEBTreeMC with leaf cap `mbar ≥ 1` as the `ψ_D` queue from the root (any
tie-breaking), splitting while the count criterion fails and the paving has fewer than `mbar` leaves (`hgo`), and let
it stop after `k` splits (`hstop`: the count criterion holds or the paving has `mbar` leaves). It stops by its count
criterion iff `mbar > |S_{cap,D}|`, and its terminal state is then `s*_D`; if `mbar <= |S_{cap,D}|`, the leaf cap
stops it after `mbar - 1` splits, with its split set strictly inside `S_{cap,D}`. In every case it made at most
`|S_{cap,D}|` splits. -/
theorem lem_seb_noG (hc : AtDepth D c) (hmbar : 0 < mbar) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) :
    (CountCrit D cap c (θ k) ↔ (internalSet cap c D).card < mbar) ∧
      (CountCrit D cap c (θ k) → θ k = internalSet cap c D) ∧
      (mbar ≤ (internalSet cap c D).card → k + 1 = mbar ∧ θ k ⊂ internalSet cap c D) ∧
      k ≤ (internalSet cap c D).card := by
  have hinv := sebRun_inv (cap := cap) hc hrun (fun j hj => (hgo j hj).1)
  obtain ⟨hI, hsub, hcard⟩ := hinv k (Nat.le_refl k)
  have hk : k < mbar := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · obtain ⟨hI', -, hcard'⟩ := hinv (k - 1) (by omega)
      have hL := card_leavesOf hI'
      have hlt := (hgo (k - 1) (by omega)).2
      omega
  obtain ⟨h1, h2, h3⟩ := seb_stopped hc hI hsub hcard hk hstop
  have h4 := Finset.card_le_card hsub
  exact ⟨h1, h2, h3, by omega⟩

/-- **Lem-SEB without (G), "in particular".** With `mbar > D * floor(n / (cap + 1))`, every stopped run stops by its
count criterion, at `s*_D` (Lem-Threshold (i): `|S_{cap,D}| <= D * floor(n / (cap + 1))`). -/
theorem lem_seb_noG_bound (hc : AtDepth D c) (hm : D * (total c / (cap + 1)) < mbar) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) :
    CountCrit D cap c (θ k) ∧ θ k = internalSet cap c D := by
  have hT := card_internalSet_le cap c D
  obtain ⟨hiff, hS, -, -⟩ := lem_seb_noG hc (show 0 < mbar by omega) hrun hgo hstop
  have hcc := hiff.2 (show (internalSet cap c D).card < mbar by omega)
  exact ⟨hcc, hS hcc⟩

/-- **Lem-SEB, under (G) at `D`.** When `mbar > |S_{cap,D}|`, the terminal state is the threshold paving `s*`: its
split nodes are exactly the nodes holding more than `cap` points. -/
theorem lem_seb_noG_threshold (hc : AtDepth D c) (hG : CondG D cap c) (hT : (internalSet cap c D).card < mbar)
    {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) (u : Label) :
    u ∈ θ k ↔ Internal cap c u := by
  obtain ⟨hiff, hS, -, -⟩ := lem_seb_noG hc (show 0 < mbar by omega) hrun hgo hstop
  rw [hS (hiff.2 hT)]
  exact mem_internalSet hc hG

/-- **Lem-SEB, under (G) at `D`, "in particular".** With `mbar > D * floor(n / (cap + 1))`, the terminal state is
`s*` (Lem-Threshold (i): `|S_{cap,D}| <= D * floor(n / (cap + 1))`). -/
theorem lem_seb_noG_threshold_bound (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) (u : Label) :
    u ∈ θ k ↔ Internal cap c u := by
  have hT : (internalSet cap c D).card < mbar := by
    have h := card_internalSet_le cap c D
    omega
  exact lem_seb_noG_threshold hc hG hT hrun hgo hstop u

end ProveDog.DecisionTheory.L1MDE.SEB

#print axioms ProveDog.DecisionTheory.L1MDE.SEB.exists_of_not_countCrit
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.countCrit_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.seb_stopped
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.reach_lt_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.reach_countCrit
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.seb_stop_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.isMaxLeaf_psiD_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.sebStep_iff_psiD
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.maxLeaf_mem_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.sebRun_inv
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.sebRun_card_le
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG_bound
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG_threshold
#print axioms ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG_threshold_bound
