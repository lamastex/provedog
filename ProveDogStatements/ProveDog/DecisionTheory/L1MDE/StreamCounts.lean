/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.StreamCounts
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Merge (iii) and Prop-OpCost (iv), the streaming walk's counts and tests: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. It imports only the Defs layers (this module's, and those of Stream, MergeWalk, CountMap and Labels) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. It imports the same Mathlib files as the proof module, so that each statement elaborates to the same term on both
sides. No statement names a declaration of Raise or PropBlock, so their namespaces are not opened here; Stream's
namespace is opened whole (its definitions and the structure `StreamInv`, the only Stream names the statements use).

Split from ProveDog's v4.32 development module `L1MDE.StreamCounts`, after the proofs. The declarations move from the
namespace `ProveDog.L1MDE.Stream.Counts` (nested in Stream's, whose names it reached through its parent namespace) to
`ProveDog.DecisionTheory.L1MDE.StreamCounts`, which is not nested in Stream's: Stream's names are reached by
`open ProveDog.DecisionTheory.L1MDE.Stream`. The statements are unchanged. The namespaces opened move from
`L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.DecisionTheory.L1MDE.MergeWalk` (`overlapsLast` and `walkD` are
MergeWalk's).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.StreamCounts

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk
  ProveDog.DecisionTheory.L1MDE.Stream

/-! ### The look-ahead's own running sum -/

/-- **The look-ahead's own sum is `runSum`** (Lem-Merge (iii)): when its run ends first, the running sum the
look-ahead stops with is `runSum`, the count `streamWalk` gives the extended subtree. -/
theorem lookSum_eq_runSum (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true → lookSum κ cap A s ys = runSum κ A s ys := by
  sorry

/-- When its run ends first, the look-ahead added exactly the records of the run: `lookAdds` is the run's length. -/
theorem lookAdds_eq_length (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true → lookAdds κ cap A s ys = (runOf A ys).length := by
  sorry

/-- **The shadow-count bridge** (Lem-Merge (iii)): when the look-ahead's run ends first, the sum it
stops with is `runSum`, it made exactly `lookAdds` additions, one per record of the run, and its sum is `s` plus the
counts of those records. -/
theorem lookAhead_ends (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (ys : List Label)
    (h : lookEnds κ cap A s ys = true) :
    lookSum κ cap A s ys = runSum κ A s ys ∧ lookAdds κ cap A s ys = (runOf A ys).length ∧
      lookSum κ cap A s ys = s + ((runOf A ys).map κ).sum := by
  sorry

/-! ### The emitted counts -/

/-- The walk carrying the look-ahead's own sum emits `streamWalk`'s labels (any counts, no hypothesis). -/
theorem streamWalkC_fst (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (streamWalkC δ cap κ e w n rest).map Prod.fst = streamWalk δ cap κ e w n rest := by
  sorry

/-- The invariant at the start (from the proof of `lem_merge_iii`). -/
theorem streamInv_start {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {x0 : Label} {rest : List Label}
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    StreamInv δ cap κ c none x0 (κ x0) rest := by
  sorry

/-- The invariant after a dropped record (from the proof of `stream_eq_walkD`). -/
theorem streamInv_drop {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : AncOrSelf w x) :
    StreamInv δ cap κ c e w n rest := by
  sorry

/-- The invariant after a refusal at `x` (from the proof of `stream_eq_walkD`). -/
theorem streamInv_refuse {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x) :
    StreamInv δ cap κ c (some w) x (κ x) rest := by
  sorry

/-- The invariant after an extension to `A = w ∧ x` with the run's sum as count (from the proof of
`stream_eq_walkD`; the bound `#(A) <= cap` is the look-ahead's verdict, `lookEnds_iff` and `runSum_eq_mass`). -/
theorem streamInv_extend {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x)
    (hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false)
    (hend : lookEnds κ cap (join w x) (n + κ x) rest = true) :
    StreamInv δ cap κ c e (join w x) (runSum κ (join w x) (n + κ x) rest) rest := by
  sorry

/-- **The counts the streaming walk emits** (Lem-Merge (iii), Dfn-Walk's output counts; by induction on the input
list): from an invariant state, the walk carrying the look-ahead's sum emits `streamWalk`'s subtrees, each with its
count `#`. -/
theorem streamWalkC_eq (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ), StreamInv δ cap κ c e w n rest →
      streamWalkC δ cap κ e w n rest = (streamWalk δ cap κ e w n rest).map (fun o => (o, mass c o)) := by
  sorry

/-- Every subtree the walk emits from an invariant state carries its count: `(w, n)` emitted gives `n = #(w)`. -/
theorem streamWalkC_count (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) (rest : List Label) (e : Option Label)
    (w : Label) (n : ℕ) (hinv : StreamInv δ cap κ c e w n rest) :
    ∀ p ∈ streamWalkC δ cap κ e w n rest, p.2 = mass c p.1 := by
  sorry

/-- **Lem-Merge (iii), the emitted counts.** For atoms `x0 :: rest` in strictly left-right order, each record
carrying its count (`κ y = #(y)`), covering the stored labels (`lem_merge_iii`'s hypotheses): the streaming walk,
carrying the look-ahead's own running sum, emits exactly `W(δ)`'s emitted subtrees (`walkD`), each with its count. -/
theorem lem_merge_iii_counts (δ cap : ℕ) {κ : Label → ℕ} {c : CountMap} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    streamWalkC δ cap κ none x0 (κ x0) rest = (walkD δ cap c none x0 rest).map (fun o => (o, mass c o)) ∧
      (streamWalkC δ cap κ none x0 (κ x0) rest).map Prod.fst = walkD δ cap c none x0 rest ∧
      ∀ p ∈ streamWalkC δ cap κ none x0 (κ x0) rest, p.2 = mass c p.1 := by
  sorry

/-! ### The containment tests: Prop-OpCost (iv) -/

/-- **The tests are paid by the additions**: at most the additions plus two per record (any counts), since a
look-ahead reads at most one record more than it adds. -/
theorem streamTests_le_adds (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      streamTests δ cap κ e w n rest ≤ streamAdds δ cap κ e w n rest + 2 * rest.length := by
  sorry

/-- **Prop-OpCost (iv), the containment tests.** On `ν` atoms in strictly left-right order, of depth at most `D`,
with counts at least `1` (`prop_opCost_iv`'s hypotheses), the streaming walk makes at most its additions plus
`2 (ν - 1)` containment tests, hence at most `ν (min(D, cap + 1) + 2)`. -/
theorem prop_opCost_iv_tests (δ cap D : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ x0 :: rest, y.length ≤ D)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamTests δ cap κ none x0 (κ x0) rest ≤ streamAdds δ cap κ none x0 (κ x0) rest + 2 * rest.length ∧
      streamTests δ cap κ none x0 (κ x0) rest ≤ (x0 :: rest).length * (min D (cap + 1) + 2) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.StreamCounts
