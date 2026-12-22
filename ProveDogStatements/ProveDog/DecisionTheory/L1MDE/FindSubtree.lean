/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.FindSubtree
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Order.Defs.LinearOrder

/-!
# Thm-Find (iv) and Cor-Safe, the subtree partitioner's `findSubtree`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, and those
of MergeWalk, CountMap and Labels) and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's, so that each statement elaborates
with the same instances on both sides. The source's `noncomputable section` with `open Classical` is kept as a plain
`section` (a Statements module carries no modifier: the statements gate), so `open Classical` stays scoped as in the
source.

Split from ProveDog's v4.32 development module `L1MDE.FindSubtree`, after the proofs. The names move from
`L1MDE.FindSubtree` to `ProveDog.DecisionTheory.L1MDE.FindSubtree`, and the namespaces opened from ProveDog's v4.32
development modules `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.DecisionTheory.L1MDE.MergeWalk`; the statements are otherwise unchanged.
`foldl_max_ge`, proved in the source by structural recursion on the list, keeps its statement here with a `sorry` body.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.FindSubtree

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

section

open Classical

/-- The join with a node no deeper than `delta` does not see below depth `delta`. -/
theorem join_truncate {δ : ℕ} (x : Label) {u : Label} (hu : u.length ≤ δ) : join (truncate δ x) u = join x u := by
  sorry

/-- If every label of `us` has length at most `δ`, so does `us.getD k []`, for every index `k`. -/
theorem length_getD_le {δ : ℕ} {us : List Label} (hus : ∀ u ∈ us, u.length ≤ δ) (k : ℕ) :
    (us.getD k []).length ≤ δ := by
  sorry

/-- **Thm-Find (iv).** If every subtree has depth at most `delta`, `findSubtree` depends on the leaf only through its
ancestor at depth `delta`: for any list of subtrees and any leaf. -/
theorem findSubtree_truncate {δ : ℕ} {us : List Label} (hus : ∀ u ∈ us, u.length ≤ δ) (x : Label) :
    findSubtree x us = findSubtree (truncate δ x) us := by
  sorry

/-- Below a node of depth at least `delta`, every label has that node's ancestor at depth `delta`. -/
theorem truncate_of_ancOrSelf {δ : ℕ} {u l : Label} (hu : δ ≤ u.length) (h : AncOrSelf u l) :
    truncate δ l = truncate δ u := by
  sorry

/-- **Cor-Safe, first condition, for every stored label.** With `getPartition l = assign (findSubtree l us)` and every
subtree no deeper than `delta`, every node of depth `>= delta` has all its stored labels on one partition, whether they
lie in a subtree or in a gap between subtrees. -/
theorem cor_safe {δ : ℕ} {c : CountMap} (us : List Label) (hus : ∀ u ∈ us, u.length ≤ δ) (assign : Label → ℕ) :
    SafeDepth (fun l => assign (findSubtree l us)) δ c := by
  sorry

/-- Folding `max m u.length` over `us` from `m` gives a value at least `m` and at least the length of every `u ∈ us`. -/
theorem foldl_max_ge : ∀ (us : List Label) (m : ℕ),
    m ≤ us.foldl (fun m u => max m u.length) m ∧ ∀ u ∈ us, u.length ≤ us.foldl (fun m u => max m u.length) m := by
  sorry

theorem le_maxSubtreeDepth (us : List Label) : ∀ u ∈ us, u.length ≤ maxSubtreeDepth us := by
  sorry

/-- **Cor-Safe with the code's depth limit.** `delta = maxSubtreeDepth` is safe (first condition) for subtree
partitioning, for every stored label. -/
theorem cor_safe_maxSubtreeDepth {c : CountMap} (us : List Label) (assign : Label → ℕ) :
    SafeDepth (fun l => assign (findSubtree l us)) (maxSubtreeDepth us) c := by
  sorry

/-- **Cor-Safe, second condition.** A partition's labels, distinct and sorted by leftRightOrd (each before the next or
equal), are in strictly left-right order. -/
theorem pairwise_strict_of_sorted {l : List Label} (hnd : l.Nodup)
    (hs : l.Pairwise fun a b => a = b ∨ IsStrictLeftOf a b) : l.Pairwise IsStrictLeftOf := by
  sorry

end

end ProveDog.DecisionTheory.L1MDE.FindSubtree
