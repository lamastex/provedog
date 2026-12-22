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
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB, SEBTreeMC reaches the threshold paving: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEB (the three layers: definitions, statements, proofs). This is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers (this module's, and those of Exact, for `SEBStep` and `ReachIn`; of PQThreshold, for
`SplitRun` and `IsMaxLeaf`; of ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic file, so that each statement elaborates to the same term on both sides (with
`Mathlib.Data.Int.Order.Basic` for the order on `ℤ` at which `IsMaxLeaf` and `SplitRun` read the priority `psiD`).

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.SEB` (already at its home),
after the proofs. The namespace `ProveDog.DecisionTheory.L1MDE.SEB` and the names are unchanged, and so are the
statements. The namespaces opened move from `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving` and
`L1MDE.Exact` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.Exact`, and the selective open of
`ProveDog.L1MDE.PQThreshold` to `ProveDog.DecisionTheory.L1MDE.PQThreshold`, of which this layer opens only the
definitions `SplitRun` and `IsMaxLeaf`: the theorem `splitRun_inv`, which the source opened beside them, is used by the
proofs only, and this layer imports PQThreshold's Defs layer only.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEB

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Exact
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun IsMaxLeaf)

variable {D cap mbar : ℕ} {c : CountMap}

/-! ### The count criterion, and the proof's steps without (G) -/

/-- When the count criterion fails, some splittable leaf holds more than `cap` points. -/
theorem exists_of_not_countCrit {S : Finset Label} (hcc : ¬ CountCrit D cap c S) :
    ∃ w ∈ leavesOf S, w.length < D ∧ cap < mass c w := by
  sorry

/-- **Lem-SEB's proof, "no early stop" (no (G)).** For an ancestor-closed split set `S ⊆ S_{cap,D}`, the count
criterion holds exactly when `S = S_{cap,D}`. Below `S_{cap,D}`, the leaf of `S` above an unsplit node of `S_{cap,D}`
lies in `S_{cap,D}`: it is splittable and holds more than `cap` points. At `S_{cap,D}`, a leaf of depth `< D` is
outside `S_{cap,D}`. -/
theorem countCrit_iff (hc : AtDepth D c) {S : Finset Label} (hI : AncClosed (· ∈ S))
    (hsub : S ⊆ internalSet cap c D) : CountCrit D cap c S ↔ S = internalSet cap c D := by
  sorry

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
  sorry

/-! ### On Exact's chain -/

/-- Along every run of Exact's chain with leaf cap `mbar ≥ 1`, the number of splits stays below `mbar`: each split is
made with fewer than `mbar` leaves, one more than the splits before it. -/
theorem reach_lt_mbar (hc : AtDepth D c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) : k < mbar := by
  sorry

/-- **Lem-SEB on Exact's chain, "only when" and the terminal state, no (G).** On every run (any tie-breaking) with
leaf cap `mbar ≥ 1`, a state meeting the count criterion (so a stop by the count criterion) is `s*_D`, and then
`mbar > |S_{cap,D}|`. -/
theorem reach_countCrit (hc : AtDepth D c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) (hcc : CountCrit D cap c S) :
    S = internalSet cap c D ∧ (internalSet cap c D).card < mbar := by
  sorry

/-- **Under (G), Exact's stop is Dfn-SEB's stop.** Exact's chain cannot step at `S` exactly when the count criterion
holds or the paving has `mbar` leaves: under (G) a leaf of largest count above `cap` is splittable. -/
theorem seb_stop_iff (hc : AtDepth D c) (hG : CondG D cap c) (S : Finset Label) :
    (¬ ∃ S', SEBStep D cap mbar c S S') ↔ CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card := by
  sorry

/-- **Lem-SEB on Exact's chain, under (G).** Let a run (any tie-breaking) with leaf cap `mbar ≥ 1` stop at `S` after
`k` splits. It stopped by its count criterion iff `mbar > |S_{cap,D}|`, and then `S = s*_D` (`s*` under (G)); if
`mbar <= |S_{cap,D}|`, the leaf cap stopped it after `mbar - 1` splits, strictly inside `S_{cap,D}`. `Exact.lem_seb`
is the case `mbar > D * floor(n / (cap + 1))`. -/
theorem lem_seb_iff (hc : AtDepth D c) (hG : CondG D cap c) (hmbar : 0 < mbar) {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S') :
    (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
      (CountCrit D cap c S → S = internalSet cap c D) ∧
      (mbar ≤ (internalSet cap c D).card → k + 1 = mbar ∧ S ⊂ internalSet cap c D) := by
  sorry

/-! ### Without (G): SEBTreeMC as the splitting queue of `ψ_D` -/

/-- **SEBTreeMC is the splitting queue of `ψ_D`** (the threshold section: "as long as a splittable leaf exists, a
splittable leaf of largest count is a leaf of largest `ψ_D`"), and conversely. -/
theorem isMaxLeaf_psiD_iff {S : Finset Label} {u : Label} (hex : ∃ w ∈ leavesOf S, w.length < D) :
    IsMaxLeaf (psiD D c) S u ↔
      u ∈ leavesOf S ∧ u.length < D ∧ ∀ v ∈ leavesOf S, v.length < D → mass c v ≤ mass c u := by
  sorry

/-- **Under (G), Exact's step is the `ψ_D` queue's step.** While the count criterion fails, a step of Exact's chain
is exactly a split of a leaf of largest `ψ_D` with fewer than `mbar` leaves (any tie-breaking on both sides): under
(G) a leaf holding more than `cap` points is splittable, so a splittable leaf of largest count has the largest count
over all leaves. With `seb_stop_iff`, Exact's chain under (G) is Dfn-SEB's chain, step by step. -/
theorem sebStep_iff_psiD (hc : AtDepth D c) (hG : CondG D cap c) {S S' : Finset Label}
    (hcc : ¬ CountCrit D cap c S) :
    SEBStep D cap mbar c S S' ↔
      (leavesOf S).card < mbar ∧ ∃ u, IsMaxLeaf (psiD D c) S u ∧ S' = insert u S := by
  sorry

/-- **"The split nodes lie in `S_{cap,D}`."** While the count criterion fails, a leaf of largest `ψ_D` is a splittable
leaf of largest count, so it holds more than `cap` points: it lies in `S_{cap,D}`. -/
theorem maxLeaf_mem_internalSet (hc : AtDepth D c) {S : Finset Label} {u : Label}
    (hu : IsMaxLeaf (psiD D c) S u) (hcc : ¬ CountCrit D cap c S) : u ∈ internalSet cap c D := by
  sorry

/-- Along a run of the `ψ_D` queue from the root that splits only while the count criterion fails, every state is
ancestor-closed, lies inside `S_{cap,D}`, and has one split node per step. -/
theorem sebRun_inv (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x) (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j)) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ θ j ⊆ internalSet cap c D ∧ (θ j).card = j := by
  sorry

/-- **A run makes at most `|S_{cap,D}|` splits.** A run of the `ψ_D` queue from the root that splits only while the
count criterion fails has its `k` split nodes inside `S_{cap,D}`, so `k <= |S_{cap,D}|`: no such run goes on past
`|S_{cap,D}|` splits. -/
theorem sebRun_card_le (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x) (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j)) :
    k ≤ (internalSet cap c D).card := by
  sorry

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
  sorry

/-- **Lem-SEB without (G), "in particular".** With `mbar > D * floor(n / (cap + 1))`, every stopped run stops by its
count criterion, at `s*_D` (Lem-Threshold (i): `|S_{cap,D}| <= D * floor(n / (cap + 1))`). -/
theorem lem_seb_noG_bound (hc : AtDepth D c) (hm : D * (total c / (cap + 1)) < mbar) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) :
    CountCrit D cap c (θ k) ∧ θ k = internalSet cap c D := by
  sorry

/-- **Lem-SEB, under (G) at `D`.** When `mbar > |S_{cap,D}|`, the terminal state is the threshold paving `s*`: its
split nodes are exactly the nodes holding more than `cap` points. -/
theorem lem_seb_noG_threshold (hc : AtDepth D c) (hG : CondG D cap c) (hT : (internalSet cap c D).card < mbar)
    {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) (u : Label) :
    u ∈ θ k ↔ Internal cap c u := by
  sorry

/-- **Lem-SEB, under (G) at `D`, "in particular".** With `mbar > D * floor(n / (cap + 1))`, the terminal state is
`s*` (Lem-Threshold (i): `|S_{cap,D}| <= D * floor(n / (cap + 1))`). -/
theorem lem_seb_noG_threshold_bound (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar)
    (hstop : CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) (u : Label) :
    u ∈ θ k ↔ Internal cap c u := by
  sorry

end ProveDog.DecisionTheory.L1MDE.SEB
