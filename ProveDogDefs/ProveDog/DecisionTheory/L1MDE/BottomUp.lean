/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Set.Finite.List

/-!
# The merge queue reaches the threshold paving: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.BottomUp`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp`). It holds no theorem.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp` of the v4.32 development (namespace unchanged,
`ProveDog.DecisionTheory.L1MDE.BottomUp`). The three definitions are moved here verbatim, in source order, with the
source's `noncomputable` mark: `completeSet` (the internal nodes of the complete tree of depth `D`, Mathlib's finite
set of the labels of length `< D`), `MergeQueue` (PQThreshold's pruning queue of the count from `completeSet D`, each
merged count at most `cap`) and `Stopped` (every cherry of the state holds more than `cap` points). No body uses a
theorem. The bodies name PQThreshold's `PruneRun`, opened at PQThreshold's new namespace
`ProveDog.DecisionTheory.L1MDE.PQThreshold` (the source opened its old namespace `ProveDog.L1MDE.PQThreshold`), and
`IsCherry`, which the source took from ProveDog's v4.32 development module `L1MDE.Exact`: it now sits in
ThresholdPaving's Defs layer and is reached through the opened namespace `ProveDog.RegularPaving.ThresholdPaving`.
Labels' and CountMap's namespaces are opened at their new homes, `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.CountMap`, in place of ProveDog's v4.32 development modules `L1MDE.Labels` and
`L1MDE.CountMap`. So this layer imports PQThreshold's, ThresholdPaving's, CountMap's and Labels' Defs layers, and one
narrow Mathlib file, the source's `Mathlib.Data.Set.Finite.List` (`List.finite_length_lt`, with `Set.Finite.toFinset`
through its imports).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.BottomUp

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (PruneRun)

/-! ### The complete tree of depth `D` -/

/-- The internal nodes of the complete tree of depth `D`, `s^c_D`: every label of length `< D` (Mathlib's finite set of
the lists of length `< D`). -/
noncomputable def completeSet (D : ℕ) : Finset Label := (List.finite_length_lt Bool D).toFinset

/-! ### The merge queue -/

/-- **The merge queue of Lem-BottomUp**, `k` steps from `s^c_D`: PQThreshold's pruning queue of the count from
`completeSet D` (`θ j` is the internal-node set after `j` merges, `x j` a cherry of least count of `θ j`, ties broken in
any way), each merged cherry holding at most `cap` points. -/
def MergeQueue (D cap : ℕ) (c : CountMap) (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label) : Prop :=
  PruneRun (mass c) (completeSet D) k θ x ∧ ∀ j < k, mass c (x j) ≤ cap

/-- The merge queue has stopped at `S`: every cherry of `S` holds more than `cap` points. -/
def Stopped (cap : ℕ) (c : CountMap) (S : Finset Label) : Prop := ∀ v, IsCherry S v → cap < mass c v

end ProveDog.DecisionTheory.L1MDE.BottomUp
