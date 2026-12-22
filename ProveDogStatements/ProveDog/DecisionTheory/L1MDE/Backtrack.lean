/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max

/-!
# Lem-Backtrack, as written: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. The module has no definition, so it has no Defs
layer of its own: this file imports only the Defs layers of Exact (`SEBStep`, `ReachIn`, `BackStep`, `BackFrom`),
OneDelta (`OnPath`), ThresholdPaving (`CondG`, `internalSet`, `AncClosed`), CountMap (`CountMap`, `AtDepth`, `total`,
`mass`) and Labels (`Label`), and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's (which imports no tactic file), so
that each statement elaborates to the same term on both sides. The `variable` line is part of the statements and is
kept.

Split from ProveDog's v4.32 development module `L1MDE.Backtrack`. The declarations move from the namespace of
ProveDog's v4.32 development module `L1MDE.Backtrack` to `ProveDog.DecisionTheory.L1MDE.Backtrack`; the statements
are unchanged. The namespaces opened move from ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`,
`L1MDE.ThresholdPaving`, `L1MDE.Exact` and `L1MDE.OneDelta` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`
and `ProveDog.DecisionTheory.L1MDE.OneDelta`. The source's open of ProveDog's v4.32 development module
`L1MDE.MergeWalk` is not here: no statement names a MergeWalk declaration, so this layer neither imports MergeWalk's
Defs nor opens its namespace. One docstring pointer moves: `exists_next` cites `ThresholdPaving.exists_cherry_below`,
the v4.32 development's `Exact.exists_cherry_below`, which moved into ThresholdPaving.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Backtrack

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.OneDelta

variable {D cap mbar : ℕ} {c : CountMap}

/-- Every state backtracked to from `s*` reaches `s*` by steps of SEBTreeMC: each backtrack step, reversed, is one. -/
theorem back_reaches_top (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S : Finset Label} (hb : BackFrom (internalSet cap c D) c S) :
    Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D) := by
  sorry

/-- Under (T), with `next` the tie-broken backtrack step (a backtrack step from every nonempty state backtracked to,
the root fixed), every iterate of `s*` is a state backtracked to from `s*`. -/
theorem backT_from (next : Finset Label → Finset Label)
    (hnext : ∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S))
    (hroot : next ∅ = ∅) :
    ∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D)) := by
  sorry

/-- **Restarts from earlier states stay on the path.** Round `r` starts at `start r`, the first at `s0`, and each round
`r + 1` restarts from an iterate of the start of SOME earlier round `i ≤ r` (a state an earlier call scored); then every
state any round scores, an iterate of its start, is an iterate of `s0`. `OneDelta.candidates_onPath` is the case
`i = r`. -/
theorem restart_onPath {S : Type*} (next : S → S) (s0 : S) (start : ℕ → S) (h0 : start 0 = s0)
    (hstep : ∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) :
    ∀ r j, OnPath next s0 (next^[j] (start r)) := by
  sorry

/-- **(ii)'s hypothesis is not vacuous**: a tie-broken step exists, taking a least-count cherry of every nonempty state
(`ThresholdPaving.exists_cherry_below`, then a least count among the cherries) and fixing the root. -/
theorem exists_next (D cap : ℕ) (c : CountMap) :
    ∃ next : Finset Label → Finset Label,
      (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) ∧ next ∅ = ∅ := by
  sorry

/-- **Lem-Backtrack**, as written. Assume (G) and `mbar > D * floor(n / (cap + 1))`, and backtrack from `s*` by
merging a cherry of least count at each step, ties broken in any way.
(i) Every state `S` backtracked to keeps the merge order (its split set is ancestor-closed inside `s*`, and every
merged node holds at most as many points as every node still split), is reached from the root by SEBTreeMC in `|S|`
steps, and reaches `s*` by SEBTreeMC steps; at `s*` SEBTreeMC stops. So every such state is a state of an SEBTreeMC
path that ends at `s*`.
(ii) Under (T), with `next` the tie-broken step (any deterministic tie-break): every state of the path `P` (an iterate
of `s*`) is a state backtracked to, so (i) holds for it; and a search whose round `r` starts at `start r`, the first at
`s*` and each later one at an iterate of the start of some earlier round (a restart from an earlier scored state),
scores only states of `P`, each one backtracked to. -/
theorem lem_backtrack (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar) :
    (∀ S : Finset Label, BackFrom (internalSet cap c D) c S →
        (AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
          ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v) ∧
        ReachIn D cap mbar c S.card S ∧
        Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D)) ∧
      (¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S') ∧
      (∀ next : Finset Label → Finset Label,
        (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) → next ∅ = ∅ →
          (∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D))) ∧
          ∀ start : ℕ → Finset Label, start 0 = internalSet cap c D →
            (∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) →
              ∀ r j, OnPath next (internalSet cap c D) (next^[j] (start r)) ∧
                BackFrom (internalSet cap c D) c (next^[j] (start r))) := by
  sorry

/-- Lem-Backtrack (i)'s two runs at the leaf cap `mbar = 1 + ceil(D n / cap)`, `cap >= 1` (`Pipeline.mbar_bound`). -/
theorem lem_backtrack_mbar (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap) {S : Finset Label}
    (hb : BackFrom (internalSet cap c D) c S) :
    ReachIn D cap (1 + (D * total c + cap - 1) / cap) c S.card S ∧
      Relation.ReflTransGen (SEBStep D cap (1 + (D * total c + cap - 1) / cap) c) S (internalSet cap c D) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Backtrack
