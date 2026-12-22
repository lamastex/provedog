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
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The threshold paving: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.ThresholdPaving. Of the three layers (definitions, statements, proofs),
this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.ThresholdPaving`. The declarations move from the namespace
`L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.ThresholdPaving`; the statements are unchanged. One addition: the
three generic paving lemmas of the v4.32 development module `L1MDE.Exact` (`ancOrSelf_child`, `exists_cherry_below`,
`ancClosed_erase_cherry`), moved here with their statements unchanged, last, in their Exact order.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.ThresholdPaving

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap

variable {D cap : ℕ} {c : CountMap}

/-! ### The mass at the extreme depths -/

/-- The root holds every point. -/
theorem mass_root (c : CountMap) : mass c [] = total c := by
  sorry

/-- At the finest depth, `#(u)` is the stored count. -/
theorem mass_eq_apply_of_depth (hc : AtDepth D c) {u : Label} (hu : u.length = D) : mass c u = c u := by
  sorry

/-- Below the finest depth there are no points. -/
theorem mass_eq_zero_of_deep (hc : AtDepth D c) {u : Label} (hu : D < u.length) : mass c u = 0 := by
  sorry

/-! ### Monotonicity: `#` decreases down the tree -/

/-- A child holds at most the points of its parent. -/
theorem mass_child_le (hc : AtDepth D c) (b : Bool) (v : Label) : mass c (b :: v) ≤ mass c v := by
  sorry

/-- For a count map at depth `D`, extending a label `v` by turns `t` below it does not increase the mass:
`mass c (t ++ v) ≤ mass c v`. -/
theorem mass_append_le (hc : AtDepth D c) : ∀ t v : Label, mass c (t ++ v) ≤ mass c v := by
  sorry

/-- **Monotonicity.** A node holds at most the points of each of its ancestors. -/
theorem mass_le_mass_truncate (hc : AtDepth D c) (k : ℕ) (u : Label) : mass c u ≤ mass c (truncate k u) := by
  sorry

/-- `S_#` is closed under taking ancestors. -/
theorem internal_truncate (hc : AtDepth D c) (k : ℕ) {u : Label} (h : Internal cap c u) :
    Internal cap c (truncate k u) := by
  sorry

theorem internal_parent (hc : AtDepth D c) {u : Label} (h : Internal cap c u) : Internal cap c (parent u) := by
  sorry

/-! ### Depth -/

/-- Under (G), `S_#` contains no node of depth `D` or more. -/
theorem internal_depth_lt (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} (h : Internal cap c u) :
    u.length < D := by
  sorry

/-! ### The leaves -/

theorem leaf_mass_le {u : Label} (h : IsLeaf cap c u) : mass c u ≤ cap := by
  sorry

/-- The root is the leaf when it holds at most `cap` points. -/
theorem isLeaf_root_iff : IsLeaf cap c [] ↔ mass c [] ≤ cap := by
  sorry

/-- A child `b :: v` is a leaf iff `#(b :: v) <= cap < #(v)`: the companion monograph's description of the leaves. -/
theorem isLeaf_cons_iff (b : Bool) (v : Label) :
    IsLeaf cap c (b :: v) ↔ mass c (b :: v) ≤ cap ∧ cap < mass c v := by
  sorry

/-- Under (G), every leaf has depth at most `D`. -/
theorem leaf_depth_le (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} (h : IsLeaf cap c u) :
    u.length ≤ D := by
  sorry

/-! ### `s*` is well defined: its leaves partition the depth-`D` cells -/

/-- The parent of the depth-`k` ancestor of `l` is its depth-`(k - 1)` ancestor. -/
theorem parent_truncate {k : ℕ} {l : Label} (hk : 0 < k) (hkl : k ≤ l.length) :
    parent (truncate k l) = truncate (k - 1) l := by
  sorry

/-- Under (G), every depth-`D` cell lies below some leaf of `s*`: the shallowest ancestor not in `S_#`. -/
theorem exists_leaf (hc : AtDepth D c) (hG : CondG D cap c) {l : Label} (hl : l.length = D) :
    ∃ k, k ≤ D ∧ IsLeaf cap c (truncate k l) := by
  sorry

/-- For a count map at depth `D`, two leaves `u` and `w` of `s*` that are both ancestors-or-self of `l`
(`truncate u.length l = u`, likewise `w`), with `u` no deeper than `w`, are equal. -/
theorem leaf_unique_aux (hc : AtDepth D c) {l u w : Label} (hu : IsLeaf cap c u) (hw : IsLeaf cap c w)
    (hul : truncate u.length l = u) (hwl : truncate w.length l = w) (h : u.length ≤ w.length) : u = w := by
  sorry

/-- No label lies below two different leaves of `s*`. -/
theorem leaf_unique (hc : AtDepth D c) {l u w : Label} (hu : IsLeaf cap c u) (hw : IsLeaf cap c w)
    (hul : truncate u.length l = u) (hwl : truncate w.length l = w) : u = w := by
  sorry

/-- **Lem-Threshold, well-definedness.** Under (G), every depth-`D` cell lies below exactly one leaf of `s*`. -/
theorem leaf_cover (hc : AtDepth D c) (hG : CondG D cap c) {l : Label} (hl : l.length = D) :
    ∃ u, IsLeaf cap c u ∧ truncate u.length l = u ∧
      ∀ w, IsLeaf cap c w → truncate w.length l = w → w = u := by
  sorry

/-! ### Counting the internal nodes -/

/-- For a count map at depth `D` and `j ≤ D`, `u ∈ internalAt cap c j` exactly when `u` has depth `j` and is internal
(`Internal cap c u`). -/
theorem mem_internalAt (hc : AtDepth D c) {j : ℕ} (hj : j ≤ D) {u : Label} :
    u ∈ internalAt cap c j ↔ u.length = j ∧ Internal cap c u := by
  sorry

/-- **The counting step.** At each depth the internal nodes are disjoint cells, each holding at least `cap + 1` of
the `total c` points. -/
theorem card_internalAt_mul_le (cap : ℕ) (c : CountMap) (j : ℕ) :
    (internalAt cap c j).card * (cap + 1) ≤ total c := by
  sorry

/-- Under (G), for a count map at depth `D`, `u ∈ internalSet cap c D` exactly when `u` is internal
(`Internal cap c u`). -/
theorem mem_internalSet (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    u ∈ internalSet cap c D ↔ Internal cap c u := by
  sorry

/-- **Lem-Threshold, the count.** `|S_#| <= D * floor(n / (cap + 1))`, with `n = total c` the sample size. -/
theorem card_internalSet_le (cap : ℕ) (c : CountMap) (D : ℕ) :
    (internalSet cap c D).card ≤ D * (total c / (cap + 1)) := by
  sorry

/-! ### Finite binary trees as ancestor-closed sets of internal nodes -/

/-- Truncating `b :: w` to the depth of `w` gives `w`. -/
theorem truncate_length_cons (b : Bool) (w : Label) : truncate w.length (b :: w) = w := by
  sorry

/-- Every label outside an ancestor-closed `P` lies below a leaf of the tree of `P`. -/
theorem exists_leafOf {P : Label → Prop} (hP : AncClosed P) {l : Label} (hl : ¬ P l) :
    ∃ k, k ≤ l.length ∧ LeafOf P (truncate k l) := by
  sorry

/-- For an ancestor-closed `P`, two leaves `u` and `w` of the tree of `P` that are both ancestors-or-self of `l`
(`truncate u.length l = u`, likewise `w`), with `u` no deeper than `w`, are equal. -/
theorem leafOf_unique_aux {P : Label → Prop} (hP : AncClosed P) {l u w : Label} (hu : LeafOf P u)
    (hw : LeafOf P w) (hul : truncate u.length l = u) (hwl : truncate w.length l = w)
    (h : u.length ≤ w.length) : u = w := by
  sorry

/-- No label lies below two different leaves of an ancestor-closed tree. -/
theorem leafOf_unique {P : Label → Prop} (hP : AncClosed P) {l u w : Label} (hu : LeafOf P u)
    (hw : LeafOf P w) (hul : truncate u.length l = u) (hwl : truncate w.length l = w) : u = w := by
  sorry

/-- `v ∈ children I` exactly when `v = b :: u` for some turn `b` and some `u ∈ I`. -/
theorem mem_children {I : Finset Label} {v : Label} : v ∈ children I ↔ ∃ b u, u ∈ I ∧ v = b :: u := by
  sorry

/-- `children I` has `2 * I.card` elements. -/
theorem card_children (I : Finset Label) : (children I).card = 2 * I.card := by
  sorry

/-- An ancestor-closed `I` that contains some label `u` contains the root `[]`. -/
theorem root_mem {I : Finset Label} (hI : AncClosed (· ∈ I)) {u : Label} (hu : u ∈ I) : [] ∈ I := by
  sorry

/-- For an ancestor-closed `I`, `v ∈ leavesOf I` exactly when `v` is a leaf of the tree of `I` (`LeafOf (· ∈ I) v`). -/
theorem mem_leavesOf {I : Finset Label} (hI : AncClosed (· ∈ I)) {v : Label} :
    v ∈ leavesOf I ↔ LeafOf (· ∈ I) v := by
  sorry

/-- **A binary tree with `k` internal nodes has `k + 1` leaves.** -/
theorem card_leavesOf {I : Finset Label} (hI : AncClosed (· ∈ I)) : (leavesOf I).card = I.card + 1 := by
  sorry

/-! ### The depth-`D` truncated threshold paving (no (G) needed) -/

/-- The parent of a label is no longer than the label: `(parent u).length ≤ u.length`. -/
theorem length_parent_le (u : Label) : (parent u).length ≤ u.length := by
  sorry

/-- For a count map at depth `D`, the internal nodes `InternalD D cap c` of the depth-`D` truncated threshold paving are
closed under taking ancestors. -/
theorem ancClosed_internalD (hc : AtDepth D c) : AncClosed (InternalD D cap c) := by
  sorry

/-- Under (G), the truncation changes nothing: the truncated paving is `s*`. -/
theorem internalD_iff (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    InternalD D cap c u ↔ Internal cap c u := by
  sorry

/-- Under (G), for a count map at depth `D`, the leaves of the depth-`D` truncated threshold paving are exactly the
leaves of `s*`: `IsLeafD D cap c u ↔ IsLeaf cap c u`. -/
theorem isLeafD_iff (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    IsLeafD D cap c u ↔ IsLeaf cap c u := by
  sorry

/-- **Leaf cover without (G).** Every depth-`D` cell lies below exactly one leaf of the truncated paving. -/
theorem leafD_cover (hc : AtDepth D c) {l : Label} (hl : l.length = D) :
    ∃ u, IsLeafD D cap c u ∧ truncate u.length l = u ∧
      ∀ w, IsLeafD D cap c w → truncate w.length l = w → w = u := by
  sorry

/-- `internalSet` is exactly the truncated `S_#`, with or without (G). -/
theorem mem_internalSet_iff (hc : AtDepth D c) {u : Label} : u ∈ internalSet cap c D ↔ InternalD D cap c u := by
  sorry

/-- For a count map at depth `D`, `internalSet cap c D` is closed under taking ancestors. -/
theorem ancClosed_internalSet (hc : AtDepth D c) : AncClosed (· ∈ internalSet cap c D) := by
  sorry

/-- For a count map at depth `D`, `u ∈ leafSet D cap c` exactly when `u` is a leaf of the depth-`D` truncated threshold
paving (`IsLeafD D cap c u`). -/
theorem mem_leafSet (hc : AtDepth D c) {u : Label} : u ∈ leafSet D cap c ↔ IsLeafD D cap c u := by
  sorry

/-- **`|L| = 1 + |S_#|`** for the truncated paving (so for `s*` under (G)). -/
theorem card_leafSet (hc : AtDepth D c) : (leafSet D cap c).card = (internalSet cap c D).card + 1 := by
  sorry

/-- **The leaf bound** `|L| <= 1 + D * floor(n / (cap + 1))`, with no leaf cap and no (G). -/
theorem card_leafSet_le (hc : AtDepth D c) : (leafSet D cap c).card ≤ 1 + D * (total c / (cap + 1)) := by
  sorry

/-- **The shallow leaves carry little mass.** The leaves of depth `< k` (`k <= D`) hold at most `2^k * cap`
points in all: at most `2^k` labels, each a leaf holding at most `cap` points. This is (M2) for the code's merge. -/
theorem shallow_leaves_mass_le (hc : AtDepth D c) {k : ℕ} (hk : k ≤ D) :
    ∑ u ∈ (leafSet D cap c).filter (fun u => u.length < k), mass c u ≤ 2 ^ k * cap := by
  sorry

/-! ### Cherries of a split set, moved from `Exact` -/

/-- Every label `x` is an ancestor-or-self of its child `b :: x`. -/
theorem ancOrSelf_child (b : Bool) (x : Label) : AncOrSelf x (b :: x) := by
  sorry

/-- Every split node has a cherry at or below it (a deepest split node below it). -/
theorem exists_cherry_below {S : Finset Label} {v : Label} (hv : v ∈ S) : ∃ x, IsCherry S x ∧ AncOrSelf v x := by
  sorry

/-- Merging a cherry keeps the split set ancestor-closed. -/
theorem ancClosed_erase_cherry {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label} (hu : IsCherry S u) :
    AncClosed (· ∈ S.erase u) := by
  sorry

end ProveDog.RegularPaving.ThresholdPaving
