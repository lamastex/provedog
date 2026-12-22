/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sparse count maps and their arithmetic: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.CountMap
. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`CountMap`, `total`, `relabel`, `coarsen`, `AtDepth`, `countOf`, `collapse`, `mergeSubtree`, `mass`, `maxCnt`) live
in the Defs layer, `ProveDogDefs.ProveDog.RegularPaving.CountMap`, with the provenance of the Scala they are read off
(SparkDensityTree at c0a1837, Apache-2.0), and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.CountMap`, which this module
never imports. It imports the Defs layers of CountMap and Labels, the proof module of Labels
(`ProveDog.ProveDog.RegularPaving.Labels`, for `truncate_of_le`, `truncate_length`, `truncate_truncate` and
`truncate_succ_of_lt`, cited under their names in `ProveDog.RegularPaving.Labels`), and narrow Mathlib.

THE PORT, from the v4.32 internal module `provedog/IasCert/L1MDE/CountMap.lean` (namespace `IasCert.L1MDE.CountMap`):
its thirty-four theorems, their proofs moved with `IasCert.L1MDE.Labels` read as the release's
`ProveDog.RegularPaving.Labels`; and `le_maxCnt`, last, from the v4.32 module
`provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/CorMergeNoG.lean` (l.95), moved here with `maxCnt` (the taxonomy
map's section 7). They discharge ledger row `L1MDE.CountMap` ("Sparse count maps and their arithmetic (L1-MDE
satellite)"): count maps `Label →₀ ℕ`; every relabel-then-`reduceByKey` is the additive, total-preserving, functorial
pushforward `relabel f = Finsupp.mapDomain f`; the count map of a sample is the sum over any split into partitions;
adding counts commutes with coarsening; `#(u) = #(u0) + #(u1)` at one finest depth; and CorMergeNoG's generic
`le_maxCnt` (a count is at most the largest stored count).

Where a proof differs from the source's, stated plainly (no statement changes):
- `le_maxCnt`: the source's two cases over `Finset.le_sup` and `Finsupp.mem_support_iff`, split on `c l = 0` instead
  of on `l ∈ c.support` with `by_contra`, so that no Mathlib tactic file is needed.
- `atDepth_countOf`: the two list memberships by `List.Mem.head` and `List.Mem.tail` instead of `simp`.
- Each step whose name or `simp` set may have moved between the Mathlib pins (81a5d257 for v4.32, fc4f59e5 here)
  keeps the source's step first and a direct proof second, under `first`: `countOf_nil`, `countOf_cons`,
  `countOf_append` (an induction over `countOf_nil`, `countOf_cons` and `add_assoc`), `countOf_perm` (an induction
  over `List.Perm`), `countOf_flatten`, `atDepth_zero`, `atDepth_coarsen` (the count at a label outside the image is
  `0`, by `Finsupp.sum_congr`), `mass_add` and `mass_eq_sum`.
- `import Mathlib.Tactic` is gone: every tactic used here is core Lean.

No private helpers. Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.CountMap

open ProveDog.RegularPaving.Labels

/-! ### Merging count maps by adding: a commutative monoid -/

/-- Merging by adding counts label by label is commutative. -/
theorem merge_comm (c₁ c₂ : CountMap) : c₁ + c₂ = c₂ + c₁ := add_comm _ _

/-- Merging by adding counts label by label is associative: any order of `reduceByKey` gives one result. -/
theorem merge_assoc (c₁ c₂ c₃ : CountMap) : c₁ + c₂ + c₃ = c₁ + (c₂ + c₃) := add_assoc _ _ _

/-- The empty count map is the identity of the merge. -/
theorem merge_zero (c : CountMap) : c + 0 = c := add_zero _

/-- The empty count map holds no points: `total 0 = 0`. -/
theorem total_zero : total 0 = 0 := Finsupp.sum_zero_index

/-- The count map with the single count `n` at `l` holds `n` points. -/
theorem total_single (l : Label) (n : ℕ) : total (Finsupp.single l n) = n := by
  unfold total
  exact Finsupp.sum_single_index rfl

/-- Merging adds the numbers of points: `total (c₁ + c₂) = total c₁ + total c₂`. -/
theorem total_add (c₁ c₂ : CountMap) : total (c₁ + c₂) = total c₁ + total c₂ := by
  unfold total
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-! ### The pushforward: relabel, then reduce by key -/

/-- Relabelling the empty count map along any `f` gives the empty count map. -/
theorem relabel_zero (f : Label → Label) : relabel f 0 = 0 := Finsupp.mapDomain_zero

/-- Relabelling the single count `n` at `l` along `f` gives the single count `n` at `f l`. -/
theorem relabel_single (f : Label → Label) (l : Label) (n : ℕ) :
    relabel f (Finsupp.single l n) = Finsupp.single (f l) n := Finsupp.mapDomain_single

/-- Relabelling commutes with merging: reduce-then-relabel equals relabel-then-reduce. -/
theorem relabel_add (f : Label → Label) (c₁ c₂ : CountMap) :
    relabel f (c₁ + c₂) = relabel f c₁ + relabel f c₂ := Finsupp.mapDomain_add

/-- Relabelling along the identity changes nothing. -/
theorem relabel_id (c : CountMap) : relabel id c = c := Finsupp.mapDomain_id

/-- Relabelling along `g ∘ f` is relabelling along `f`, then along `g`: the pushforward is functorial. -/
theorem relabel_comp (f g : Label → Label) (c : CountMap) :
    relabel (g ∘ f) c = relabel g (relabel f c) := Finsupp.mapDomain_comp

/-- Relabelling keeps the number of points. -/
theorem total_relabel (f : Label → Label) (c : CountMap) : total (relabel f c) = total c := by
  unfold total relabel
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-! ### Coarsening -/

/-- **Adding counts commutes with coarsening.** -/
theorem coarsen_add (d : ℕ) (c₁ c₂ : CountMap) : coarsen d (c₁ + c₂) = coarsen d c₁ + coarsen d c₂ :=
  relabel_add _ _ _

/-- Coarsening the empty count map to any depth `d` gives the empty count map. -/
theorem coarsen_zero (d : ℕ) : coarsen d 0 = 0 := relabel_zero _

/-- Coarsening keeps the number of points. -/
theorem total_coarsen (d : ℕ) (c : CountMap) : total (coarsen d c) = total c := total_relabel _ _

/-- Coarsening twice is coarsening once, to the shallower depth. -/
theorem coarsen_coarsen (d e : ℕ) (c : CountMap) : coarsen d (coarsen e c) = coarsen (min d e) c := by
  unfold coarsen
  rw [← relabel_comp]
  congr 1
  funext p
  exact Labels.truncate_truncate d e p

/-- Coarsening to a depth at or below every stored label changes nothing. -/
theorem coarsen_of_shallow {d : ℕ} {c : CountMap} (h : ∀ l ∈ c.support, l.length ≤ d) : coarsen d c = c := by
  unfold coarsen relabel
  have h' : Finsupp.mapDomain (truncate d) c = Finsupp.mapDomain id c :=
    Finsupp.mapDomain_congr (fun l hl => Labels.truncate_of_le (h l hl))
  rw [h', Finsupp.mapDomain_id]

/-! ### Count maps at one depth -/

/-- The empty count map is a count map at depth `D`, for every `D`. -/
theorem atDepth_zero (D : ℕ) : AtDepth D 0 := by
  intro l hl
  first
  | (simp at hl; done)
  | exact ((Finsupp.mem_support_iff.1 hl) rfl).elim

/-- Two count maps at one depth add to a count map at that depth. -/
theorem atDepth_add {D : ℕ} {c₁ c₂ : CountMap} (h₁ : AtDepth D c₁) (h₂ : AtDepth D c₂) :
    AtDepth D (c₁ + c₂) := by
  intro l hl
  rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
  · exact h₁ l h
  · exact h₂ l h

/-- Coarsening a count map at depth `D` to a depth `d <= D` gives a count map at depth `d`. -/
theorem atDepth_coarsen {D d : ℕ} {c : CountMap} (hc : AtDepth D c) (hd : d ≤ D) :
    AtDepth d (coarsen d c) := by
  intro l hl
  have hex : ∃ l' ∈ c.support, truncate d l' = l := by
    first
    | exact Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    | (by_cases hne : ∃ l' ∈ c.support, truncate d l' = l
       · exact hne
       · refine absurd ?_ (Finsupp.mem_support_iff.1 hl)
         unfold coarsen relabel Finsupp.mapDomain
         rw [Finsupp.sum_apply]
         simp only [Finsupp.single_apply]
         have e : (c.sum fun a b => if truncate d a = l then b else 0) = c.sum fun _ _ => (0 : ℕ) :=
           Finsupp.sum_congr (fun l' hl' => if_neg (fun h => hne ⟨l', hl', h⟩))
         refine e.trans ?_
         first
         | (simp; done)
         | (simp [Finsupp.sum]; done))
  obtain ⟨l', hl', rfl⟩ := hex
  rw [Labels.truncate_length, hc l' hl']
  omega

/-! ### Counting a sample: Scala `quickToLabeled` -/

/-- The count map of the empty sample is the empty count map. -/
theorem countOf_nil : countOf [] = 0 := by
  first
  | (simp [countOf]; done)
  | rfl

/-- The count map of `l :: xs` is the single count `1` at `l` plus the count map of `xs`. -/
theorem countOf_cons (l : Label) (xs : List Label) :
    countOf (l :: xs) = Finsupp.single l 1 + countOf xs := by
  first
  | (simp [countOf]; done)
  | rfl

/-- **The count map of a sample is the sum of the count maps of its parts.** -/
theorem countOf_append (xs ys : List Label) : countOf (xs ++ ys) = countOf xs + countOf ys := by
  first
  | (simp [countOf]; done)
  | (induction xs with
     | nil => rw [List.nil_append, countOf_nil, zero_add]
     | cons x xs ih => rw [List.cons_append, countOf_cons, countOf_cons, ih, add_assoc])

/-- The count map does not depend on the order of the points (Spark's partition order). -/
theorem countOf_perm {xs ys : List Label} (h : xs.Perm ys) : countOf xs = countOf ys := by
  first
  | (unfold countOf
     exact (h.map _).sum_eq)
  | (induction h with
     | nil => rfl
     | cons x _ ih => rw [countOf_cons, countOf_cons, ih]
     | swap x y l =>
       simp only [countOf_cons]
       rw [← add_assoc, ← add_assoc, add_comm (Finsupp.single y 1) (Finsupp.single x 1)]
     | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- **Distributed counting is exact**: for any split of the sample into partitions, the count map of the whole
sample is the merge of the partitions' count maps. -/
theorem countOf_flatten (xss : List (List Label)) : countOf xss.flatten = (xss.map countOf).sum := by
  induction xss with
  | nil =>
    first
    | (simp [countOf]; done)
    | rfl
  | cons xs xss ih =>
    first
    | (simp [countOf_append, ih]; done)
    | (show countOf (xs ++ xss.flatten) = countOf xs + (xss.map countOf).sum
       rw [countOf_append, ih])

/-- The count map of a sample `xs` holds `xs.length` points. -/
theorem total_countOf (xs : List Label) : total (countOf xs) = xs.length := by
  induction xs with
  | nil => rw [countOf_nil, total_zero, List.length_nil]
  | cons x xs ih =>
    rw [countOf_cons, total_add, total_single, ih, List.length_cons]
    omega

/-- Labelling, then relabelling every point through `f`, is relabelling the count map. -/
theorem countOf_map (f : Label → Label) (xs : List Label) :
    countOf (xs.map f) = relabel f (countOf xs) := by
  induction xs with
  | nil => rw [List.map_nil, countOf_nil, relabel_zero]
  | cons x xs ih => rw [List.map_cons, countOf_cons, countOf_cons, relabel_add, relabel_single, ih]

/-- Labelling the points at depth `D` and coarsening the counts to depth `d` is labelling the points at depth
`d` directly. -/
theorem coarsen_countOf (d : ℕ) (xs : List Label) :
    coarsen d (countOf xs) = countOf (xs.map (truncate d)) :=
  (countOf_map (truncate d) xs).symm

/-- A sample whose points are all labelled at depth `D` has a count map at depth `D`. -/
theorem atDepth_countOf {D : ℕ} {xs : List Label} (h : ∀ l ∈ xs, l.length = D) : AtDepth D (countOf xs) := by
  induction xs with
  | nil =>
    rw [countOf_nil]
    exact atDepth_zero D
  | cons x xs ih =>
    rw [countOf_cons]
    refine atDepth_add ?_ (ih fun l hl => h l (List.Mem.tail _ hl))
    intro l hl
    have hlx : l = x := Finset.mem_singleton.1 (Finsupp.support_single_subset hl)
    rw [hlx]
    exact h x (List.Mem.head _)

/-! ### Merging a subtree: Scala `LeafMap.mergeSubtree(at, _ + _)` -/

/-- Merging the subtree at `a` keeps the number of points. -/
theorem total_mergeSubtree (a : Label) (c : CountMap) : total (mergeSubtree a c) = total c :=
  total_relabel _ _

/-- Merging the subtree at `a` commutes with adding count maps:
`mergeSubtree a (c₁ + c₂) = mergeSubtree a c₁ + mergeSubtree a c₂`. -/
theorem mergeSubtree_add (a : Label) (c₁ c₂ : CountMap) :
    mergeSubtree a (c₁ + c₂) = mergeSubtree a c₁ + mergeSubtree a c₂ := relabel_add _ _ _

/-! ### The mass of a node: the companion monograph's `#(u)` -/

/-- `#(u)` is additive in the count map: `mass (c₁ + c₂) u = mass c₁ u + mass c₂ u`. -/
theorem mass_add (c₁ c₂ : CountMap) (u : Label) : mass (c₁ + c₂) u = mass c₁ u + mass c₂ u := by
  unfold mass
  first
  | rw [coarsen_add, Finsupp.add_apply]
  | (rw [coarsen_add]
     rfl)
  | rw [coarsen_add]

/-- `#(u)` sums the counts of the stored labels at or below `u`. -/
theorem mass_eq_sum (c : CountMap) (u : Label) :
    mass c u = c.sum fun l n => if truncate u.length l = u then n else 0 := by
  first
  | (unfold mass coarsen relabel Finsupp.mapDomain
     rw [Finsupp.sum_apply]
     simp only [Finsupp.single_apply]
     done)
  | (simp only [mass, coarsen, relabel, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply]
     done)

/-- **The tree recursion of counts.** On a count map at one finest depth `D`, every node `u` above depth `D` holds
exactly the points of its two children: `#(u) = #(u0) + #(u1)`. -/
theorem mass_children {D : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label} (hu : u.length < D) :
    mass c u = mass c (false :: u) + mass c (true :: u) := by
  rw [mass_eq_sum, mass_eq_sum, mass_eq_sum, ← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro l hl
  have hlen : u.length < l.length := by
    rw [hc l hl]
    exact hu
  obtain ⟨b, hb⟩ := Labels.truncate_succ_of_lt hlen
  simp only [List.length_cons, hb]
  by_cases hv : truncate u.length l = u
  · cases b <;> simp [hv]
  · simp [hv]

/-! ### The largest cell count, moved from `CorMergeNoG` -/

/-- Every count of `c`, stored or not, is at most the largest count of a stored cell: `c l ≤ maxCnt c`. -/
theorem le_maxCnt (c : CountMap) (l : Label) : c l ≤ maxCnt c := by
  by_cases h : c l = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := c) (Finsupp.mem_support_iff.2 h)

end ProveDog.RegularPaving.CountMap

#print axioms ProveDog.RegularPaving.CountMap.merge_comm
#print axioms ProveDog.RegularPaving.CountMap.merge_assoc
#print axioms ProveDog.RegularPaving.CountMap.merge_zero
#print axioms ProveDog.RegularPaving.CountMap.total_zero
#print axioms ProveDog.RegularPaving.CountMap.total_single
#print axioms ProveDog.RegularPaving.CountMap.total_add
#print axioms ProveDog.RegularPaving.CountMap.relabel_zero
#print axioms ProveDog.RegularPaving.CountMap.relabel_single
#print axioms ProveDog.RegularPaving.CountMap.relabel_add
#print axioms ProveDog.RegularPaving.CountMap.relabel_id
#print axioms ProveDog.RegularPaving.CountMap.relabel_comp
#print axioms ProveDog.RegularPaving.CountMap.total_relabel
#print axioms ProveDog.RegularPaving.CountMap.coarsen_add
#print axioms ProveDog.RegularPaving.CountMap.coarsen_zero
#print axioms ProveDog.RegularPaving.CountMap.total_coarsen
#print axioms ProveDog.RegularPaving.CountMap.coarsen_coarsen
#print axioms ProveDog.RegularPaving.CountMap.coarsen_of_shallow
#print axioms ProveDog.RegularPaving.CountMap.atDepth_zero
#print axioms ProveDog.RegularPaving.CountMap.atDepth_add
#print axioms ProveDog.RegularPaving.CountMap.atDepth_coarsen
#print axioms ProveDog.RegularPaving.CountMap.countOf_nil
#print axioms ProveDog.RegularPaving.CountMap.countOf_cons
#print axioms ProveDog.RegularPaving.CountMap.countOf_append
#print axioms ProveDog.RegularPaving.CountMap.countOf_perm
#print axioms ProveDog.RegularPaving.CountMap.countOf_flatten
#print axioms ProveDog.RegularPaving.CountMap.total_countOf
#print axioms ProveDog.RegularPaving.CountMap.countOf_map
#print axioms ProveDog.RegularPaving.CountMap.coarsen_countOf
#print axioms ProveDog.RegularPaving.CountMap.atDepth_countOf
#print axioms ProveDog.RegularPaving.CountMap.total_mergeSubtree
#print axioms ProveDog.RegularPaving.CountMap.mergeSubtree_add
#print axioms ProveDog.RegularPaving.CountMap.mass_add
#print axioms ProveDog.RegularPaving.CountMap.mass_eq_sum
#print axioms ProveDog.RegularPaving.CountMap.mass_children
#print axioms ProveDog.RegularPaving.CountMap.le_maxCnt
