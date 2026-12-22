/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.BottomUp
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Finset.Max

/-!
# The merge queue reaches the threshold paving: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, for
`completeSet`, `MergeQueue` and `Stopped`; PQThreshold's, for `PrioMonoOn` and `IsMinCherry`; ThresholdPaving's, for
`AncClosed` and `internalSet`; CountMap's, for `CountMap`, `AtDepth` and `mass`; Labels', for `Label`) and Mathlib,
never a proof module, and it is never imported together with the proof module. It is its own Lake target, outside
`lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its
Mathlib imports are the proof module's (it has no tactic file), so each statement elaborates here as it does there.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp` of the v4.32 development (namespace unchanged,
`ProveDog.DecisionTheory.L1MDE.BottomUp`). No theorem sits in the Defs layer, so all thirteen are here. The statements
are those of the v4.32 development, word for word: no statement names a declaration in full, so none changes. The
`variable` line and the `open` lines are part of the statements and are kept, at the new homes: Labels', CountMap's and
ThresholdPaving's namespaces are opened at `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and
`ProveDog.RegularPaving.ThresholdPaving` (the source opened ProveDog's v4.32 development modules `L1MDE.Labels`,
`L1MDE.CountMap` and `L1MDE.ThresholdPaving`); `IsCherry`, which the source opened from ProveDog's v4.32 development
module `L1MDE.Exact`, now sits in ThresholdPaving's Defs layer and comes through that opened namespace; and the
selective `open` of PQThreshold, at its new namespace `ProveDog.DecisionTheory.L1MDE.PQThreshold` (the source opened its
old namespace `ProveDog.L1MDE.PQThreshold`), names only the definitions among the source's names (`PrioMonoOn`,
`IsMinCherry`, `PruneRun`). The theorems the source also opened (Exact's `exists_cherry_below`, now ThresholdPaving's;
MergeWalk's `mass_mono`; PQThreshold's `pruneRun_inv` and `prune_reach`) live in the proof modules, which this layer
never imports, and no statement names them, so MergeWalk is neither imported nor opened here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.BottomUp

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (PrioMonoOn IsMinCherry PruneRun)

/-! ### The complete tree of depth `D` -/

/-- A label is an internal node of `s^c_D` exactly when its length is `< D`. -/
theorem mem_completeSet (D : ℕ) (u : Label) : u ∈ completeSet D ↔ u.length < D := by
  sorry

/-- `s^c_D` is a paving: its internal-node set is closed under taking ancestors. -/
theorem ancClosed_completeSet (D : ℕ) : AncClosed (· ∈ completeSet D) := by
  sorry

variable {D cap : ℕ} {c : CountMap}

/-- `S_{cap,D}` lies inside `s^c_D`: its nodes have depth `< D`. -/
theorem internalSet_subset_completeSet (hc : AtDepth D c) : internalSet cap c D ⊆ completeSet D := by
  sorry

/-- The count is a monotone priority on every set of nodes (PQThreshold's `PrioMonoOn`): a node holds at most the
points of each of its ancestors. -/
theorem prioMonoOn_mass (hc : AtDepth D c) (N : Finset Label) : PrioMonoOn N (mass c) := by
  sorry

/-! ### The merge queue -/

/-- `Stopped` is the queue's stop rule: no cherry of least count holds at most `cap` points, so no step is possible. -/
theorem stopped_iff_no_step {S : Finset Label} :
    Stopped cap c S ↔ ¬ ∃ v, IsMinCherry (mass c) S v ∧ mass c v ≤ cap := by
  sorry

/-- Along the merge queue, `|θ k| + k = |s^c_D|`: one node is merged per step. -/
theorem mergeQueue_card (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) : (θ k).card + k = (completeSet D).card := by
  sorry

/-- **Lem-BottomUp's proof, "every merged node lies in `N`".** A merged cherry holds at most `cap` points, so no node of
`S_{cap,D}` is ever merged: every state of the queue contains `S_{cap,D}`. -/
theorem internalSet_subset_state (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) : ∀ j ≤ k, internalSet cap c D ⊆ θ j := by
  sorry

/-- **Lem-BottomUp's proof, "the queue stops only when all of `N` is merged".** If every cherry of `S ⊆ s^c_D` holds
more than `cap` points, so does every node of `S`, since a cherry lies at or below it and counts decrease down the
tree: `S` lies inside `S_{cap,D}`. -/
theorem state_subset_internalSet (hc : AtDepth D c) {S : Finset Label} (hST : S ⊆ completeSet D)
    (hS : Stopped cap c S) : S ⊆ internalSet cap c D := by
  sorry

/-- Every subset of `S_{cap,D}` is stopped; in particular `s*_D` is. -/
theorem stopped_of_subset_internalSet (hc : AtDepth D c) {S : Finset Label} (hS : S ⊆ internalSet cap c D) :
    Stopped cap c S := by
  sorry

/-- **A run of the merge queue to `s*_D` exists**: prune the nodes of `N = s^c_D \ S_{cap,D}` by PQThreshold's
`prune_reach` at the threshold `cap` (`N` holds every node of `s^c_D` with count `< cap`, only nodes with count
`<= cap`, and every node of `s^c_D` below each of its elements). -/
theorem mergeQueue_exists (hc : AtDepth D c) :
    ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x ∧ θ k = internalSet cap c D := by
  sorry

/-- **Lem-BottomUp.** Fix a count map `c` at depth `D` and a count limit `cap`. Start from `s^c_D` and repeatedly merge
a cherry of least count, ties broken in any way, while that count is at most `cap`. Then a run that stops exists, every
run makes at most `|s^c_D|` merges, and the state of a run is stopped exactly when it is `s*_D`, the paving whose
internal nodes are `S_{cap,D}`: the queue stops at `s*_D`, whatever the ties. No (G). -/
theorem lem_bottomUp (hc : AtDepth D c) :
    (∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x ∧ Stopped cap c (θ k)) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x →
        k ≤ (completeSet D).card) ∧
      ∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x →
        (Stopped cap c (θ k) ↔ θ k = internalSet cap c D) := by
  sorry

/-- **Lem-BottomUp, the number of merges.** A stopped run makes exactly `|s^c_D| - |S_{cap,D}|` merges, one for each
node of `N`. -/
theorem lem_bottomUp_card (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) (hs : Stopped cap c (θ k)) :
    k + (internalSet cap c D).card = (completeSet D).card := by
  sorry

/-- **Lem-BottomUp's proof, "the queue stops exactly when all of `N` has been merged".** The merged nodes of a stopped
run are exactly the nodes of `N = {u : |u| < D, #(u) <= cap}`. -/
theorem merged_iff_of_stopped (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) (hs : Stopped cap c (θ k)) (v : Label) :
    (∃ i < k, x i = v) ↔ v ∈ completeSet D ∧ mass c v ≤ cap := by
  sorry

end ProveDog.DecisionTheory.L1MDE.BottomUp
