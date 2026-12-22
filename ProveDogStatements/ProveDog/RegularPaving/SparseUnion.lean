/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find

/-!
# The sparse closure of a finite set of nodes: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.SparseUnion. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.SparseUnion`. The declarations move from the namespace
`L1MDE.SparseUnion` to `ProveDog.RegularPaving.SparseUnion`; the statements are unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.SparseUnion

open ProveDog.RegularPaving.Labels

/-! ### Cells -/

/-- Disjointness of cells is symmetric: `Disj u v` gives `Disj v u`. -/
theorem disj_symm {u v : Label} (h : Disj u v) : Disj v u := by
  sorry

/-- Disjointness passes to sub-cells. -/
theorem disj_of_sub {u u' v : Label} (h : Disj u v) (hu : AncOrSelf u u') : Disj u' v := by
  sorry

/-- Two cells are disjoint or nested. -/
theorem disj_or_nested (u v : Label) : Disj u v ∨ AncOrSelf u v ∨ AncOrSelf v u := by
  sorry

/-- If `v` lies strictly below `u` (`Below u v`), then `u.length < v.length`. -/
theorem length_lt_of_below {u v : Label} (h : Below u v) : u.length < v.length := by
  sorry

/-- The parent of a non-root label, as a truncation. -/
theorem parent_eq_truncate {g : Label} (hg : 0 < g.length) : parent g = truncate (g.length - 1) g := by
  sorry

/-- A cell strictly above `g` lies above its parent. -/
theorem ancOrSelf_parent_of_below {u g : Label} (h : Below u g) : AncOrSelf u (parent g) := by
  sorry

/-- For a non-root label `g` (`0 < g.length`), `parent g` is an ancestor-or-self of `g`. -/
theorem parent_ancOrSelf {g : Label} (hg : 0 < g.length) : AncOrSelf (parent g) g := by
  sorry

/-! ### Prop-SparseUnion (i) -/

/-- Two gaps of one element are disjoint (or equal). -/
theorem gaps_disj {N : Finset Label} {a g g' : Label} (hg : IsGap N a g) (hg' : IsGap N a g') (hne : g ≠ g') :
    Disj g g' := by
  sorry

/-- **Prop-SparseUnion (i), antichain.** Distinct cells of `cl(N)` are disjoint. -/
theorem cl_antichain {N : Finset Label} {c c' : Label} (hc : InCl N c) (hc' : InCl N c') (hne : c ≠ c') :
    Disj c c' := by
  sorry

/-- **Prop-SparseUnion (i), every cell lies in an element of `N`.** -/
theorem cl_sub {N : Finset Label} {c : Label} (hc : InCl N c) : ∃ a ∈ N, AncOrSelf a c := by
  sorry

/-- **Prop-SparseUnion (i), lies in or is disjoint from.** A cell of `cl(N)` meeting an element `a` of `N` lies in it.
-/
theorem cl_in_or_disj {N : Finset Label} {c a : Label} (hc : InCl N c) (ha : a ∈ N) :
    Disj c a ∨ AncOrSelf a c := by
  sorry

/-- **Prop-SparseUnion (i), cover.** A finest cell `l` (at least as deep as every element of `N`) lies in an element of
`N` exactly when it lies in a cell of `cl(N)`. -/
theorem cl_cover {N : Finset Label} {l : Label} (hdeep : ∀ n ∈ N, n.length ≤ l.length) :
    (∃ a ∈ N, AncOrSelf a l) ↔ (∃ c, InCl N c ∧ AncOrSelf c l) := by
  sorry

end ProveDog.RegularPaving.SparseUnion
