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
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finsupp.Defs

/-!
# Lem-SEB and Thm-Exact: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Exact. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only the Defs layers (this module's, and
those of MergeWalk, ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides. `reach_of_back`,
proved by recursion on `n` in the proof module, keeps its statement here with a `sorry` body.

Split from ProveDog's v4.32 development module `L1MDE.Exact`, after the proofs. The declarations move from the
namespace of the v4.32 development module `L1MDE.Exact` to `ProveDog.DecisionTheory.L1MDE.Exact`; the statements are
unchanged. The namespaces opened move from the v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`,
`L1MDE.ThresholdPaving` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.MergeWalk`. Not here, by the layering
move: the generic paving lemmas `ancOrSelf_child`, `exists_cherry_below` and `ancClosed_erase_cherry`, now stated,
with their statements unchanged, in ThresholdPaving (`ProveDogStatements.ProveDog.RegularPaving.ThresholdPaving`,
namespace `ProveDog.RegularPaving.ThresholdPaving`), whose Defs layer also holds `IsCherry`, named below through the
opened namespace.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Exact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {D cap mbar : ℕ} {c : CountMap}

/-- For every label `v`, `parent v = truncate (v.length - 1) v`. -/
theorem parent_eq_truncate (v : Label) : parent v = truncate (v.length - 1) v := by
  sorry

/-- **Splits stay in `S_#`.** Every reachable split set is ancestor-closed, lies inside `S_#`, and has one node per
step. -/
theorem reach_inv (hc : AtDepth D c) {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧ S.card = k := by
  sorry

/-- **At `s*` the chain stops**: every leaf of the threshold paving holds at most `cap` points. -/
theorem seb_no_step_at_threshold (hc : AtDepth D c) (hG : CondG D cap c) :
    ¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S' := by
  sorry

/-- **The chain cannot stop early.** Below `S_#`, some leaf holds more than `cap` points, the leaf with the largest
count is splittable by (G), and the leaf cap is not reached. -/
theorem seb_step_exists (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S : Finset Label} (hI : AncClosed (· ∈ S)) (hsub : S ⊆ internalSet cap c D)
    (hne : S ≠ internalSet cap c D) : ∃ S', SEBStep D cap mbar c S S' := by
  sorry

/-- **Lem-SEB.** Assume (G) and `mbar > D * floor(n / (cap + 1))`. Every run of SEBTreeMC from the root, whatever
the tie-breaking, makes at most `|S_#|` splits, and a reachable state is terminal exactly when it is `S_#`: the
chain terminates in the threshold paving `s*`. -/
theorem lem_seb (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    k ≤ (internalSet cap c D).card ∧
      ((¬ ∃ S', SEBStep D cap mbar c S S') ↔ S = internalSet cap c D) := by
  sorry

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
  sorry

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
  sorry

/-- **Thm-Exact, one machine, with no hypothesis on the walk.** Assume (G) and `mbar > D * floor(n / (cap + 1))`.
List the stored labels in strictly left-right order (the Scala sorts them by `leftRightOrd`). The walk-and-raise
merge over them returns exactly the point-holding leaves of every terminal run of SEBTreeMC, whatever its
tie-breaking. -/
theorem thm_exact_single (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ c.support ↔ l ∈ x0 :: rest)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (u : Label) : u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  sorry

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
    (u : Label) : u ∈ mergeOutput cap c y0 ys ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  sorry

/-! ### Split counts never increase along SEBTreeMC -/

/-- Splitting a leaf keeps the split set ancestor-closed. -/
theorem ancClosed_insert_leaf {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label} (hu : u ∈ leavesOf S) :
    AncClosed (· ∈ insert u S) := by
  sorry

/-- **Monotonicity of the split counts.** If SEBTreeMC splits `u`, a leaf of `S` holding the largest count, then every
leaf of the next paving holds at most `#(u)` points; so the next split's count is at most `#(u)`, and along a run the
split counts are non-increasing (the "MC path under SEB, going back"). -/
theorem seb_split_noninc (hc : AtDepth D c) {S : Finset Label} (hI : AncClosed (· ∈ S)) {u u' : Label}
    (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u)
    (hu' : u' ∈ leavesOf (insert u S)) : mass c u' ≤ mass c u := by
  sorry

/-! ### Backtracking retraces the run -/

/-- Along any run of SEBTreeMC, every split node is at least as heavy as every current leaf. -/
theorem reach_internal_heavier (hc : AtDepth D c) {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S) :
    ∀ v ∈ S, ∀ w ∈ leavesOf S, mass c w ≤ mass c v := by
  sorry

/-- **The last split is a least-count cherry.** If a run reaches `S` and then splits the max-count leaf `u`, then
`u` is a cherry of `insert u S` and no split node of `insert u S` holds fewer points; merging it gives back `S`. -/
theorem seb_last_split (hc : AtDepth D c) {k : ℕ} {S : Finset Label} {u : Label}
    (hr : ReachIn D cap mbar c k S) (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u) :
    IsCherry (insert u S) u ∧ (∀ v ∈ insert u S, mass c u ≤ mass c v) ∧ (insert u S).erase u = S := by
  sorry

/-- **Reversal.** When the split nodes hold distinct counts, the last split is the ONLY least-count cherry: so
backtracking by merging the least-count cherry undoes the run's splits one by one, in reverse order. -/
theorem seb_reverse_unique (hc : AtDepth D c) {k : ℕ} {S : Finset Label} {u : Label}
    (hr : ReachIn D cap mbar c k S) (hu : u ∈ leavesOf S) (hmax : ∀ v ∈ leavesOf S, mass c v ≤ mass c u)
    (hinj : ∀ v ∈ insert u S, ∀ v' ∈ insert u S, mass c v = mass c v' → v = v')
    {v : Label} (hv : IsCherry (insert u S) v) (hmin : ∀ v' ∈ insert u S, mass c v ≤ mass c v') : v = u := by
  sorry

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
  sorry

/-- **Each backtracking step, reversed, is a step of SEBTreeMC** (under (G) and `mbar > D * floor(n / (cap + 1))`):
the merged node is a leaf of the smaller paving holding the largest count, more than `cap` points, at depth `< D`,
with fewer than `mbar` leaves. -/
theorem back_step_is_seb (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S S' : Finset Label} (hb : BackFrom (internalSet cap c D) c S) (hstep : BackStep c S S') :
    SEBStep D cap mbar c S' S := by
  sorry

/-- **Lem-Backtrack.** Every state reached by backtracking from `s*`, under any tie-breaking, is reachable from the
root by SEBTreeMC, in as many steps as it has split nodes. -/
theorem reach_of_back (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar) :
    ∀ (n : ℕ) (S : Finset Label), S.card = n → BackFrom (internalSet cap c D) c S → ReachIn D cap mbar c n S := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Exact
