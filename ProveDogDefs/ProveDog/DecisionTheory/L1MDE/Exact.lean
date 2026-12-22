/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card

/-!
# Lem-SEB and Thm-Exact: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Exact. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Exact`) and the proof
layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.Exact`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Exact`. The definitions are moved here verbatim, in source order,
into the namespace `ProveDog.DecisionTheory.L1MDE.Exact`: SEBTreeMC's step `SEBStep` and reachability `ReachIn`, and
backtracking's step `BackStep` and reachability `BackFrom`. No definition body uses a theorem of the module. The
source's definition `IsCherry` is not here: it moved into ThresholdPaving's Defs layer, as
`ProveDog.RegularPaving.ThresholdPaving.IsCherry`, where `BackStep` finds it. The labels, count maps and split sets are
Labels', CountMap's and ThresholdPaving's (`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...CountMap`,
`...ThresholdPaving`), whose namespaces are opened in place of the v4.32 development modules `L1MDE.Labels`,
`L1MDE.CountMap` and `L1MDE.ThresholdPaving`; no definition here uses MergeWalk, so this layer neither imports it nor
opens its namespace.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Exact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

/-- One step of SEBTreeMC on the split set `S`: split a leaf `u` holding the largest leaf count, when its count
exceeds `cap`, it is splittable (depth `< D`), and there are fewer than `mbar` leaves.
This takes the largest count over ALL leaves and then asks it to be splittable; the companion monograph's SEBTreeMC
splits a splittable leaf of largest count. The two agree under (G) (`CondG`), where no over-full leaf has depth `D`;
without (G) an over-full depth-`D` leaf of largest count blocks this step. Every theorem below that relates the step
to the companion monograph's chain (`lem_seb`, the `thm_exact` family, `back_step_is_seb`, `reach_of_back`) assumes
`hG`. -/
def SEBStep (D cap mbar : ℕ) (c : CountMap) (S S' : Finset Label) : Prop :=
  ∃ u ∈ leavesOf S, (∀ v ∈ leavesOf S, mass c v ≤ mass c u) ∧ cap < mass c u ∧ u.length < D ∧
    (leavesOf S).card < mbar ∧ S' = insert u S

/-- `S` is reached from the root paving (no splits) in `k` steps of SEBTreeMC. -/
inductive ReachIn (D cap mbar : ℕ) (c : CountMap) : ℕ → Finset Label → Prop
  | zero : ReachIn D cap mbar c 0 ∅
  | succ {k : ℕ} {S S' : Finset Label} :
      ReachIn D cap mbar c k S → SEBStep D cap mbar c S S' → ReachIn D cap mbar c (k + 1) S'

/-! ### Lem-Backtrack: every backtrack path from `s*`, reversed, is a run of SEBTreeMC

Backtracking from the threshold paving merges, at each step, a cherry of least count, under ANY tie-breaking
(`BackStep`, `BackFrom`). Reversed, every such path is a run of SEBTreeMC (`back_step_is_seb`), and every state on
it is reachable by SEBTreeMC from the root (`reach_of_back`): the candidates the search backtracks to are states of
the chain. No tie rule is needed, because `SEBStep` leaves ties open. -/

/-- One backtracking step: merge a cherry of least count (any one, under any tie-breaking). -/
def BackStep (c : CountMap) (S S' : Finset Label) : Prop :=
  ∃ u, IsCherry S u ∧ (∀ v, IsCherry S v → mass c u ≤ mass c v) ∧ S' = S.erase u

/-- `S` is reached by backtracking from `T`. -/
inductive BackFrom (T : Finset Label) (c : CountMap) : Finset Label → Prop
  | start : BackFrom T c T
  | step {S S' : Finset Label} : BackFrom T c S → BackStep c S S' → BackFrom T c S'

end ProveDog.DecisionTheory.L1MDE.Exact
