/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact's merge half, end to end: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layers (this module's, and those of Exact, MergeWalk,
ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib file as the proof module (which
imports no tactic file), so that each statement elaborates to the same term on both sides. The `variable` line is
part of the statements and is kept.

Split from ProveDog's v4.32 development module `L1MDE.Pipeline`, after the proofs. The declarations move from the
namespace `L1MDE.Pipeline` to `ProveDog.DecisionTheory.L1MDE.Pipeline`; the statements are unchanged. The namespaces
opened move from `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.MergeWalk` and `L1MDE.Exact` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk` and `ProveDog.DecisionTheory.L1MDE.Exact`. The definition `localEmitted`
is not here: it is in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Pipeline

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.Exact

variable {D cap : ℕ} {c : CountMap}

/-- `m_n = 1 + ceil(D n / cap)` exceeds `D * floor(n / (cap + 1))`, the hypothesis of Lem-SEB and Thm-Exact. -/
theorem mbar_bound (hcap : 1 ≤ cap) (D n : ℕ) : D * (n / (cap + 1)) < 1 + (D * n + cap - 1) / cap := by
  sorry

/-- Each partition's emitted subtrees satisfy the hypotheses of `thm_exact_distributed`. -/
theorem localEmitted_props (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (p : ℕ) :
    (∀ e ∈ localEmitted δ cap part c L p, ∀ e' ∈ localEmitted δ cap part c L p, e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ localEmitted δ cap part c L p,
      mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ localEmitted δ cap part c L p, AncOrSelf e l) := by
  sorry

/-- **Thm-Exact, merge half, end to end.** Assume (G), `cap >= 1`, a safe depth limit `delta <= D` for the
partitioner `part`, and for each partition its stored labels in strictly left-right order (or none). Run the local
walk `W(delta)` on every partition, raise its outputs (`driverAtoms`), list them in left-right order and run the
driver's walk `W(0)` over them. With `m_n = 1 + ceil(D n / cap)`, the result is exactly the set of point-holding leaves
of every terminal run of SEBTreeMC on one machine. -/
theorem thm_exact_pipeline (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (u : Label) : u ∈ mergeOutput cap c y0 ys ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Pipeline
