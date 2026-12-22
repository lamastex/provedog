/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sparse count maps and their arithmetic: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.CountMap. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib files as the proof module, less the
tactic file, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.CountMap`. The declarations move from the namespace
`L1MDE.CountMap` to `ProveDog.RegularPaving.CountMap`; the statements are unchanged. One addition: `le_maxCnt`, moved
with its statement unchanged from `ProveDog.DecisionTheory.L1MDE.CorMergeNoG`, last.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.CountMap

open ProveDog.RegularPaving.Labels

/-! ### Merging count maps by adding: a commutative monoid -/

/-- Merging by adding counts label by label is commutative. -/
theorem merge_comm (c₁ c₂ : CountMap) : c₁ + c₂ = c₂ + c₁ := by
  sorry

/-- Merging by adding counts label by label is associative: any order of `reduceByKey` gives one result. -/
theorem merge_assoc (c₁ c₂ c₃ : CountMap) : c₁ + c₂ + c₃ = c₁ + (c₂ + c₃) := by
  sorry

/-- The empty count map is the identity of the merge. -/
theorem merge_zero (c : CountMap) : c + 0 = c := by
  sorry

/-- The empty count map holds no points: `total 0 = 0`. -/
theorem total_zero : total 0 = 0 := by
  sorry

/-- The count map with the single count `n` at `l` holds `n` points. -/
theorem total_single (l : Label) (n : ℕ) : total (Finsupp.single l n) = n := by
  sorry

/-- Merging adds the numbers of points: `total (c₁ + c₂) = total c₁ + total c₂`. -/
theorem total_add (c₁ c₂ : CountMap) : total (c₁ + c₂) = total c₁ + total c₂ := by
  sorry

/-! ### The pushforward: relabel, then reduce by key -/

/-- Relabelling the empty count map along any `f` gives the empty count map. -/
theorem relabel_zero (f : Label → Label) : relabel f 0 = 0 := by
  sorry

/-- Relabelling the single count `n` at `l` along `f` gives the single count `n` at `f l`. -/
theorem relabel_single (f : Label → Label) (l : Label) (n : ℕ) :
    relabel f (Finsupp.single l n) = Finsupp.single (f l) n := by
  sorry

/-- Relabelling commutes with merging: reduce-then-relabel equals relabel-then-reduce. -/
theorem relabel_add (f : Label → Label) (c₁ c₂ : CountMap) :
    relabel f (c₁ + c₂) = relabel f c₁ + relabel f c₂ := by
  sorry

theorem relabel_id (c : CountMap) : relabel id c = c := by
  sorry

theorem relabel_comp (f g : Label → Label) (c : CountMap) :
    relabel (g ∘ f) c = relabel g (relabel f c) := by
  sorry

/-- Relabelling keeps the number of points. -/
theorem total_relabel (f : Label → Label) (c : CountMap) : total (relabel f c) = total c := by
  sorry

/-! ### Coarsening -/

/-- **Adding counts commutes with coarsening.** -/
theorem coarsen_add (d : ℕ) (c₁ c₂ : CountMap) : coarsen d (c₁ + c₂) = coarsen d c₁ + coarsen d c₂ := by
  sorry

/-- Coarsening the empty count map to any depth `d` gives the empty count map. -/
theorem coarsen_zero (d : ℕ) : coarsen d 0 = 0 := by
  sorry

theorem total_coarsen (d : ℕ) (c : CountMap) : total (coarsen d c) = total c := by
  sorry

/-- Coarsening twice is coarsening once, to the shallower depth. -/
theorem coarsen_coarsen (d e : ℕ) (c : CountMap) : coarsen d (coarsen e c) = coarsen (min d e) c := by
  sorry

/-- Coarsening to a depth at or below every stored label changes nothing. -/
theorem coarsen_of_shallow {d : ℕ} {c : CountMap} (h : ∀ l ∈ c.support, l.length ≤ d) : coarsen d c = c := by
  sorry

/-! ### Count maps at one depth -/

/-- The empty count map is a count map at depth `D`, for every `D`. -/
theorem atDepth_zero (D : ℕ) : AtDepth D 0 := by
  sorry

/-- Two count maps at one depth add to a count map at that depth. -/
theorem atDepth_add {D : ℕ} {c₁ c₂ : CountMap} (h₁ : AtDepth D c₁) (h₂ : AtDepth D c₂) :
    AtDepth D (c₁ + c₂) := by
  sorry

/-- Coarsening a count map at depth `D` to a depth `d <= D` gives a count map at depth `d`. -/
theorem atDepth_coarsen {D d : ℕ} {c : CountMap} (hc : AtDepth D c) (hd : d ≤ D) :
    AtDepth d (coarsen d c) := by
  sorry

/-! ### Counting a sample: Scala `quickToLabeled` -/

/-- The count map of the empty sample is the empty count map. -/
theorem countOf_nil : countOf [] = 0 := by
  sorry

/-- The count map of `l :: xs` is the single count `1` at `l` plus the count map of `xs`. -/
theorem countOf_cons (l : Label) (xs : List Label) :
    countOf (l :: xs) = Finsupp.single l 1 + countOf xs := by
  sorry

/-- **The count map of a sample is the sum of the count maps of its parts.** -/
theorem countOf_append (xs ys : List Label) : countOf (xs ++ ys) = countOf xs + countOf ys := by
  sorry

/-- The count map does not depend on the order of the points (Spark's partition order). -/
theorem countOf_perm {xs ys : List Label} (h : xs.Perm ys) : countOf xs = countOf ys := by
  sorry

/-- **Distributed counting is exact**: for any split of the sample into partitions, the count map of the whole
sample is the merge of the partitions' count maps. -/
theorem countOf_flatten (xss : List (List Label)) : countOf xss.flatten = (xss.map countOf).sum := by
  sorry

/-- The count map of a sample `xs` holds `xs.length` points. -/
theorem total_countOf (xs : List Label) : total (countOf xs) = xs.length := by
  sorry

/-- Labelling, then relabelling every point through `f`, is relabelling the count map. -/
theorem countOf_map (f : Label → Label) (xs : List Label) :
    countOf (xs.map f) = relabel f (countOf xs) := by
  sorry

/-- Labelling the points at depth `D` and coarsening the counts to depth `d` is labelling the points at depth
`d` directly. -/
theorem coarsen_countOf (d : ℕ) (xs : List Label) :
    coarsen d (countOf xs) = countOf (xs.map (truncate d)) := by
  sorry

/-- A sample whose points are all labelled at depth `D` has a count map at depth `D`. -/
theorem atDepth_countOf {D : ℕ} {xs : List Label} (h : ∀ l ∈ xs, l.length = D) : AtDepth D (countOf xs) := by
  sorry

/-! ### Merging a subtree: Scala `LeafMap.mergeSubtree(at, _ + _)` -/

/-- Merging the subtree at `a` keeps the number of points. -/
theorem total_mergeSubtree (a : Label) (c : CountMap) : total (mergeSubtree a c) = total c := by
  sorry

/-- Merging the subtree at `a` commutes with adding count maps:
`mergeSubtree a (c₁ + c₂) = mergeSubtree a c₁ + mergeSubtree a c₂`. -/
theorem mergeSubtree_add (a : Label) (c₁ c₂ : CountMap) :
    mergeSubtree a (c₁ + c₂) = mergeSubtree a c₁ + mergeSubtree a c₂ := by
  sorry

/-! ### The mass of a node: the companion monograph's `#(u)` -/

theorem mass_add (c₁ c₂ : CountMap) (u : Label) : mass (c₁ + c₂) u = mass c₁ u + mass c₂ u := by
  sorry

/-- `#(u)` sums the counts of the stored labels at or below `u`. -/
theorem mass_eq_sum (c : CountMap) (u : Label) :
    mass c u = c.sum fun l n => if truncate u.length l = u then n else 0 := by
  sorry

/-- **The tree recursion of counts.** On a count map at one finest depth `D`, every node `u` above depth `D` holds
exactly the points of its two children: `#(u) = #(u0) + #(u1)`. -/
theorem mass_children {D : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label} (hu : u.length < D) :
    mass c u = mass c (false :: u) + mass c (true :: u) := by
  sorry

/-! ### The largest cell count, moved from `CorMergeNoG` -/

lemma le_maxCnt (c : CountMap) (l : Label) : c l ≤ maxCnt c := by
  sorry

end ProveDog.RegularPaving.CountMap
