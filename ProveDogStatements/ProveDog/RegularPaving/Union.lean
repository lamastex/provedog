/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The union of pavings, the sparse common refinement and its locality: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Union (generic regular-paving algebra). Of the three layers (definitions,
statements, proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.Union`. The declarations move from the namespace
`ProveDog.L1MDE.Union` to `ProveDog.RegularPaving.Union`; the statements are unchanged. The names the source took from
the v4.32 development module `L1MDE.MergeWalk` (`ancOrSelf_trans`, `ancOrSelf_comparable`, `ancOrSelf_truncate`, the
decidability of `AncOrSelf`) are now `ProveDog.RegularPaving.Labels`', reached through
`open ProveDog.RegularPaving.Labels`; this RegularPaving module imports no DecisionTheory module.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Union

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.RegularPaving.SparseUnion

/-! ### Labels -/

/-- A label strictly below another is not the root. -/
theorem ne_nil_of_below {a g : Label} (h : Below a g) : g ≠ [] := by
  sorry

/-- A label other than the root lies strictly below its parent. -/
theorem below_parent {g : Label} (hg : g ≠ []) : Below (parent g) g := by
  sorry

/-- Below any label there are labels of every depth. -/
theorem exists_below_deep (g : Label) : ∀ m : ℕ, ∃ x, AncOrSelf g x ∧ m ≤ x.length := by
  sorry

/-- Below any label there is a label outside a given finite set. -/
theorem exists_below_not_mem (I : Finset Label) (g : Label) : ∃ x, AncOrSelf g x ∧ x ∉ I := by
  sorry

/-! ### Pavings: leaves and refinement -/

theorem ancClosed_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    AncClosed (· ∈ I₁ ∪ I₂) := by
  sorry

/-- The root paving `s₀` has no internal node. -/
theorem ancClosed_empty : AncClosed (· ∈ (∅ : Finset Label)) := by
  sorry

/-- Lem-Internal (vi): no node at or below a leaf is internal. -/
theorem not_mem_of_below_leaf {I : Finset Label} (hI : AncClosed (· ∈ I)) {l v : Label} (hl : l ∈ leavesOf I)
    (hlv : AncOrSelf l v) : v ∉ I := by
  sorry

/-- Lem-Internal (i): a strict ancestor of a leaf is internal. -/
theorem mem_of_below_leaf {I : Finset Label} (hI : AncClosed (· ∈ I)) {u n : Label} (hn : n ∈ leavesOf I)
    (hb : Below u n) : u ∈ I := by
  sorry

/-- The leaves of the union: split in neither paving, and the root or a child of a node split in one of them. -/
theorem mem_leavesOf_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) {l : Label} :
    l ∈ leavesOf (I₁ ∪ I₂) ↔ l ∉ I₁ ∧ l ∉ I₂ ∧ (l = [] ∨ parent l ∈ I₁ ∨ parent l ∈ I₂) := by
  sorry

/-- Lem-Internal (v), in the form used: below an internal node `a`, and nested with any given label `g` at or below `a`,
there is a leaf strictly below `a`. -/
theorem exists_leaf_below {I : Finset Label} (hI : AncClosed (· ∈ I)) {a g : Label} (ha : a ∈ I)
    (hag : AncOrSelf a g) : ∃ l ∈ leavesOf I, Below a l ∧ (AncOrSelf g l ∨ AncOrSelf l g) := by
  sorry

/-- A paving refines another exactly when its internal-node set contains the other's (the step "a paving refines
`s⁽ⁱ⁾` exactly when its internal-node set contains `I(s⁽ⁱ⁾)`" of Prop-Union's proof; Lem-Internal (vi)). -/
theorem refines_iff {I J : Finset Label} (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J)) :
    Refines J I ↔ I ⊆ J := by
  sorry

/-! ### Prop-Union -/

/-- **Prop-Union.** For pavings with internal-node sets `I₁`, `I₂` of one fixed scheme, `I₁ ∪ I₂` is the internal-node
set of a paving `s`; `s` refines both, and every paving refining both refines `s`: `s` is the coarsest common
refinement. Every leaf of `s` is (as a cell) the intersection of a leaf of the first paving with a leaf of the second,
and every nonempty such intersection is a leaf of `s`. -/
theorem prop_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    AncClosed (· ∈ I₁ ∪ I₂) ∧ Refines (I₁ ∪ I₂) I₁ ∧ Refines (I₁ ∪ I₂) I₂ ∧
      (∀ J : Finset Label, AncClosed (· ∈ J) → Refines J I₁ → Refines J I₂ → Refines J (I₁ ∪ I₂)) ∧
      (∀ l ∈ leavesOf (I₁ ∪ I₂), ∃ l₁ ∈ leavesOf I₁, ∃ l₂ ∈ leavesOf I₂,
        ∀ x, AncOrSelf l x ↔ AncOrSelf l₁ x ∧ AncOrSelf l₂ x) ∧
      (∀ l₁ ∈ leavesOf I₁, ∀ l₂ ∈ leavesOf I₂, (∃ x, AncOrSelf l₁ x ∧ AncOrSelf l₂ x) →
        ∃ l ∈ leavesOf (I₁ ∪ I₂), ∀ x, AncOrSelf l x ↔ AncOrSelf l₁ x ∧ AncOrSelf l₂ x) := by
  sorry

/-- **Prop-Union, the monoid.** Union of pavings is union of internal-node sets: associative, commutative and
idempotent, with identity `∅`, the internal-node set of the root paving `s₀`, whose one leaf is the root. -/
theorem union_monoid :
    (∀ I₁ I₂ I₃ : Finset Label, I₁ ∪ I₂ ∪ I₃ = I₁ ∪ (I₂ ∪ I₃)) ∧ (∀ I₁ I₂ : Finset Label, I₁ ∪ I₂ = I₂ ∪ I₁) ∧
      (∀ I : Finset Label, I ∪ I = I) ∧ (∀ I : Finset Label, ∅ ∪ I = I) ∧
      AncClosed (· ∈ (∅ : Finset Label)) ∧ leavesOf (∅ : Finset Label) = {[]} := by
  sorry

/-- **Prop-Union, the join-semilattice.** Refinement is reflexive and transitive, antisymmetric on pavings, and has the
root paving `s₀` as least element. With `prop_union` (union is the least common refinement), the pavings of a fixed
root form a join-semilattice under union with least element `s₀`. -/
theorem refines_order :
    (∀ I : Finset Label, Refines I I) ∧ (∀ I J K : Finset Label, Refines K J → Refines J I → Refines K I) ∧
      (∀ I J : Finset Label, AncClosed (· ∈ I) → AncClosed (· ∈ J) → Refines J I → Refines I J → I = J) ∧
      (∀ J : Finset Label, AncClosed (· ∈ J) → Refines J ∅) := by
  sorry

/-- The remark after Prop-Union: `|L(s1 ∪ s2)| ≤ |L(s1)| + |L(s2)| - 1`, since a paving has one more leaf than internal
nodes. -/
theorem card_leaves_union_le {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    (leavesOf (I₁ ∪ I₂)).card + 1 ≤ (leavesOf I₁).card + (leavesOf I₂).card := by
  sorry

/-! ### Prop-SparseUnion (ii) -/

/-- **Prop-SparseUnion (ii), no gaps.** For the leaf sets `A`, `B` of two pavings, no element of `A ∪ B` has a gap: an
element with a strict descendant in `A ∪ B` is internal in the other paving, whose leaves below it fill it. -/
theorem sparseUnion_ii_noGap {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂))
    (a g : Label) : ¬ IsGap (leavesOf I₁ ∪ leavesOf I₂) a g := by
  sorry

/-- **Prop-SparseUnion (ii).** If `A` and `B` are the leaf sets of pavings (internal-node sets `I₁`, `I₂`), `cl(A ∪ B)`
is the leaf set of their union. -/
theorem sparseUnion_ii {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) (c : Label) :
    InCl (leavesOf I₁ ∪ leavesOf I₂) c ↔ c ∈ leavesOf (I₁ ∪ I₂) := by
  sorry

/-! ### Prop-SparseUnion (iii), at the level of sets (the list merge itself is not modelled) -/

/-- A strict descendant of an element of the antichain `A` lies in the other list. -/
theorem below_mem_other {A B : Finset Label} (hA : Antichain A) {a n : Label} (ha : a ∈ A) (hn : n ∈ A ∨ n ∈ B)
    (han : Below a n) : n ∈ B := by
  sorry

/-- **Prop-SparseUnion (iii), the run.** For antichains `A`, `B`, the elements of `A ∪ B` strictly below an element `a`
are pairwise not nested: they all lie in the list `a` is not in. -/
theorem run_antichain {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) {a n n' : Label} (ha : a ∈ A ∪ B)
    (hn : n ∈ A ∪ B) (hn' : n' ∈ A ∪ B) (han : Below a n) (han' : Below a n') (hnn' : AncOrSelf n n') : n = n' := by
  sorry

/-- **Prop-SparseUnion (iii), the run is emitted as it is.** For antichains `A`, `B`, an element of `A ∪ B` strictly
below another has no element of `A ∪ B` strictly below it ("none of them has an element of `A` below it, since `A` is an
antichain containing `a`"). -/
theorem run_max {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) {a n : Label} (ha : a ∈ A ∪ B)
    (hn : n ∈ A ∪ B) (han : Below a n) : ∀ m ∈ A ∪ B, ¬ Below n m := by
  sorry

/-- **Prop-SparseUnion (iii), `Gaps` as a set.** Let `a ∈ N` have a strict descendant in `N`, and let the elements of
`N` strictly below `a` (the run) be pairwise not nested. The leaves at or below `a` of the paving whose internal nodes
are the strict ancestors of the run are exactly the run and the gaps of `a`: "the leaves other than the `b_k` are
exactly the maximal nodes below `a` disjoint from `b_1, ..., b_r`, that is, `gaps(a)`". -/
theorem gaps_eq_leaves {N : Finset Label} {a : Label} (ha : a ∈ N) (hR : ∃ n ∈ N, Below a n)
    (hR' : ∀ n ∈ N, ∀ n' ∈ N, Below a n → Below a n' → AncOrSelf n n' → n = n') (g : Label) :
    (AncOrSelf a g ∧ LeafOf (RunInternal N a) g) ↔ ((g ∈ N ∧ Below a g) ∨ IsGap N a g) := by
  sorry

/-- **Prop-SparseUnion (iii), at the level of sets.** For antichains `A`, `B`, `cl(A ∪ B)` is exactly the set of the
elements of `A ∪ B` nested with no other element (a head disjoint from the other head, or equal
to it, emitted as it is), and, for each `a ∈ A ∪ B` with a strict descendant in `A ∪ B`, the leaves at or below `a` of
the paving whose internal nodes are the strict ancestors of the run below `a` (`Gaps(a, run)`: the run and the gaps). -/
theorem cl_merge {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) (c : Label) :
    InCl (A ∪ B) c ↔ (c ∈ A ∪ B ∧ ∀ x ∈ A ∪ B, ¬ Below x c ∧ ¬ Below c x) ∨
      ∃ a ∈ A ∪ B, (∃ n ∈ A ∪ B, Below a n) ∧ AncOrSelf a c ∧ LeafOf (RunInternal (A ∪ B) a) c := by
  sorry

/-! ### Lem-LocalRefine -/

theorem mem_restrictTo {w : Label} {N : Finset Label} {n : Label} :
    n ∈ restrictTo w N ↔ n ∈ N ∧ AncOrSelf w n := by
  sorry

theorem restrictTo_union (w : Label) (S T : Finset Label) :
    restrictTo w (S ∪ T) = restrictTo w S ∪ restrictTo w T := by
  sorry

/-- The key step of Lem-LocalRefine: a node of depth at least `δ` nested with a node below the depth-`δ` node `w` lies
below `w`. -/
theorem below_of_common {δ : ℕ} {w a u : Label} (hw : w.length = δ) (ha : δ ≤ a.length) (hwu : AncOrSelf w u)
    (hau : AncOrSelf a u) : AncOrSelf w a := by
  sorry

/-- **Lem-LocalRefine, first claim.** If every element of `N` has depth at least `δ`, every cell of `cl(N)` lies below
exactly one node of depth `δ`. -/
theorem cl_below_unique {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) {c : Label} (hc : InCl N c) :
    ∃ w, (w.length = δ ∧ AncOrSelf w c) ∧ ∀ w', w'.length = δ → AncOrSelf w' c → w' = w := by
  sorry

/-- **Lem-LocalRefine, second claim.** If every element of `N` has depth at least `δ` and `w` has depth `δ`, the cells
of `cl(N)` below `w` are exactly the cells of `cl(N_w)`. -/
theorem cl_local {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) {w : Label} (hw : w.length = δ)
    (c : Label) : (InCl N c ∧ AncOrSelf w c) ↔ InCl (restrictTo w N) c := by
  sorry

/-- **Lem-LocalRefine.** Let every element of the finite set `N` have depth at least `δ`. Every cell of `cl(N)` lies
below exactly one node of depth `δ`; the cells of `cl(N)` are those of the `cl(N_w)`, `|w| = δ`; and a cell lies in
`cl(N_w)` for at most one such `w`: `cl(N)` is the disjoint union of the `cl(N_w)`. -/
theorem lem_localRefine {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) (c : Label) :
    (InCl N c → ∃ w, (w.length = δ ∧ AncOrSelf w c) ∧ ∀ w', w'.length = δ → AncOrSelf w' c → w' = w) ∧
      (InCl N c ↔ ∃ w, w.length = δ ∧ InCl (restrictTo w N) c) ∧
      (∀ w w', w.length = δ → w'.length = δ → InCl (restrictTo w N) c → InCl (restrictTo w' N) c → w = w') := by
  sorry

/-- **Lem-LocalRefine, the Spark form's law** (Prop-SparseUnion's Spark form): with supports of depth at least `δ`,
`U(A, B)` is the union of the `U(A_w, B_w)`, `|w| = δ` (disjoint by `lem_localRefine`). -/
theorem union_local {δ : ℕ} {A B : Finset Label} (hA : ∀ a ∈ A, δ ≤ a.length) (hB : ∀ b ∈ B, δ ≤ b.length)
    (c : Label) : InCl (A ∪ B) c ↔ ∃ w, w.length = δ ∧ InCl (restrictTo w A ∪ restrictTo w B) c := by
  sorry

/-- With a support of depth at least `δ`, `f↑` at a node below the depth-`δ` node `w` reads only the entries
below `w`. -/
theorem upVal_local {α : Type*} {δ : ℕ} {A : Finset Label} (hA : ∀ a ∈ A, δ ≤ a.length) {w u : Label}
    (hw : w.length = δ) (hwu : AncOrSelf w u) (f : Label → α) (e v : α) :
    UpVal A f e u v ↔ UpVal (restrictTo w A) f e u v := by
  sorry

/-- `f↑` reads the values of `f` on its support only. -/
theorem upVal_congr {α : Type*} {S : Finset Label} {f f' : Label → α} (hf : ∀ a ∈ S, f a = f' a) (e : α) (u : Label)
    (v : α) : UpVal S f e u v ↔ UpVal S f' e u v := by
  sorry

/-- **Lem-LocalRefine, MRPOperate.** Let `(A, f₁), (B, f₂)` and `(A', f₁'), (B', f₂')` be sparse MRPs with stored leaves
of depth at least `δ`, with the same entries below the depth-`δ` node `w` (`A_w = A'_w`, `B_w = B'_w`, and the values
agree there). Then `MRPOperate(f₁, f₂, ⋆, e)` and `MRPOperate(f₁', f₂', ⋆, e)` have the same cells below `w`, with the
same values (so the same cells are dropped for the value `e`): the value at a cell below `w` depends only on the entries
of `f₁` and `f₂` below `w`. -/
theorem operate_local {α : Type*} {δ : ℕ} {A B A' B' : Finset Label} {f₁ f₂ f₁' f₂' : Label → α}
    (hA : ∀ a ∈ A, δ ≤ a.length) (hB : ∀ b ∈ B, δ ≤ b.length) (hA' : ∀ a ∈ A', δ ≤ a.length)
    (hB' : ∀ b ∈ B', δ ≤ b.length) {w : Label} (hw : w.length = δ) (hAw : restrictTo w A = restrictTo w A')
    (hBw : restrictTo w B = restrictTo w B') (hf₁ : ∀ a ∈ restrictTo w A, f₁ a = f₁' a)
    (hf₂ : ∀ b ∈ restrictTo w B, f₂ b = f₂' b) (star : α → α → α) (e : α) (u : Label) (v : α) :
    (InCl (A ∪ B) u ∧ AncOrSelf w u ∧ OpVal A B f₁ f₂ star e u v) ↔
      (InCl (A' ∪ B') u ∧ AncOrSelf w u ∧ OpVal A' B' f₁' f₂' star e u v) := by
  sorry

end ProveDog.RegularPaving.Union
