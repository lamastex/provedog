/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter

/-!
# Monotone priority queues are threshold rules: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold (beside Exact and MergeNoG; the three layers:
definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the
Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PQThreshold`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.PQThreshold` (namespace `ProveDog.L1MDE.PQThreshold`). The nine
definitions are moved here verbatim, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.PQThreshold`:
the priority classes `PrioMono`, `PrioMonoOn` and `PrioStrict`, the `k`-th values `IsKthLargest` and
`IsKthSmallestOn`, the splitting queue (`IsMaxLeaf`, `SplitRun`) and the pruning queue (`IsMinCherry`, `PruneRun`). No
definition body uses a theorem. The labels, split sets and cherries are Labels' and ThresholdPaving's
(`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...ThresholdPaving`), whose namespaces are opened in place of the v4.32
development's `L1MDE.Labels` and `L1MDE.ThresholdPaving`: `IsCherry`, which the source took from Exact, now sits in
ThresholdPaving's Defs layer, so no definition here uses Exact or Union, and this layer neither imports them nor opens
their namespaces. Its Mathlib files are the ones the bodies use (`Finset.card`, with `insert` and `Finset.erase`
through its imports, and `Finset.filter`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.PQThreshold

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

variable {α : Type*} [LinearOrder α] {ψ : Label → α}

/-! ### Priorities and the `k`-th value -/

/-- `ψ` is monotone: `ψ(uL), ψ(uR) ≤ ψ(u)` for every node `u`. -/
def PrioMono (ψ : Label → α) : Prop := ∀ (b : Bool) (u : Label), ψ (b :: u) ≤ ψ u

/-- `ψ` is monotone on `N`: `ψ(v) ≤ ψ(u)` whenever `v` lies at or below `u`, both in `N`. -/
def PrioMonoOn (N : Finset Label) (ψ : Label → α) : Prop := ∀ u ∈ N, ∀ v ∈ N, AncOrSelf u v → ψ v ≤ ψ u

/-- `ψ` is strict: monotone, and `ψ(uL), ψ(uR) < ψ(u)` whenever `ψ(u) > 0`. -/
def PrioStrict [Zero α] (ψ : Label → α) : Prop :=
  PrioMono ψ ∧ ∀ (b : Bool) (u : Label), 0 < ψ u → ψ (b :: u) < ψ u

/-- `t` is the `k`-th largest value of `ψ` over all nodes, counted with multiplicity: the nodes with `ψ > t` are
finitely many, fewer than `k`, and at least `k` nodes have `ψ ≥ t`. -/
def IsKthLargest (ψ : Label → α) (k : ℕ) (t : α) : Prop :=
  (∃ A : Finset Label, (∀ v, v ∈ A ↔ t < ψ v) ∧ A.card < k) ∧ ∃ B : Finset Label, k ≤ B.card ∧ ∀ v ∈ B, t ≤ ψ v

/-- `t` is the `k`-th smallest value of `ψ` on `T`, counted with multiplicity: fewer than `k` nodes of `T` have
`ψ < t`, and at least `k` have `ψ ≤ t`. -/
def IsKthSmallestOn (T : Finset Label) (ψ : Label → α) (k : ℕ) (t : α) : Prop :=
  (T.filter fun v => ψ v < t).card < k ∧ k ≤ (T.filter fun v => ψ v ≤ t).card

/-! ### (i) Splitting -/

/-- `u` is a leaf of `S` of largest priority: a leaf the splitting queue may split. -/
def IsMaxLeaf (ψ : Label → α) (S : Finset Label) (u : Label) : Prop :=
  u ∈ leavesOf S ∧ ∀ v ∈ leavesOf S, ψ v ≤ ψ u

/-- `k` steps of the splitting queue from the internal-node set `S` (from the root alone, `S = ∅`): `θ j` is the
internal-node set after `j` splits and `x j` the leaf split at step `j + 1`, a leaf of largest `ψ`, under any
tie-breaking. -/
def SplitRun (ψ : Label → α) (S : Finset Label) (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label) : Prop :=
  θ 0 = S ∧ ∀ j < k, IsMaxLeaf ψ (θ j) (x j) ∧ θ (j + 1) = insert (x j) (θ j)

/-! ### (ii) Pruning -/

/-- `u` is a cherry of `S` of smallest priority: a cherry the pruning queue may prune. -/
def IsMinCherry (ψ : Label → α) (S : Finset Label) (u : Label) : Prop :=
  IsCherry S u ∧ ∀ v, IsCherry S v → ψ u ≤ ψ v

/-- `k` prunes from the internal-node set `T` of a paving: `θ j` is the internal-node set after `j` prunes and `x j`
the cherry pruned at step `j + 1`, a cherry of smallest `ψ`, under any tie-breaking (`Exact.BackStep` and
`ProveDog.DecisionTheory.L1MDE.ArcPath.ArcStep` for a general priority). The pruned set after `k` prunes is
`T \ θ k`. -/
def PruneRun (ψ : Label → α) (T : Finset Label) (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label) : Prop :=
  θ 0 = T ∧ ∀ j < k, IsMinCherry ψ (θ j) (x j) ∧ θ (j + 1) = (θ j).erase (x j)

end ProveDog.DecisionTheory.L1MDE.PQThreshold
