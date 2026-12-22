/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Defs

/-!
# The sparse closure of a finite set of nodes: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.SparseUnion. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.SparseUnion`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.SparseUnion`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.SparseUnion`: the definitions `Disj`, `Below`, `IsMax`, `IsGap`
and `InCl` (the companion monograph's Dfn-Closure) are moved here verbatim, from the namespace `L1MDE.SparseUnion` to
`ProveDog.RegularPaving.SparseUnion`. Cells are labels (`ProveDog.RegularPaving.Labels`):
`AncOrSelf a x` is "the cell of `x` lies in the cell of `a`". `cl(N)` is a predicate (`InCl`), its gaps the maximal
nodes strictly below an element that meet no element of `N` strictly below it.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.SparseUnion

open ProveDog.RegularPaving.Labels

/-- Disjoint cells: neither lies in the other. -/
def Disj (u v : Label) : Prop := ¬ AncOrSelf u v ∧ ¬ AncOrSelf v u

/-- `v` lies strictly below `u`. -/
def Below (u v : Label) : Prop := AncOrSelf u v ∧ u ≠ v

/-- `m` is a maximal element of `N`: in `N`, with no strict descendant in `N`. -/
def IsMax (N : Finset Label) (m : Label) : Prop := m ∈ N ∧ ∀ n ∈ N, ¬ Below m n

/-- `g` is a gap of `a ∈ N \ max N`: strictly below `a`, disjoint from every element of `N` strictly below `a`, and
maximal so: its parent is `a`, or meets an element of `N` strictly below `a`. -/
def IsGap (N : Finset Label) (a g : Label) : Prop :=
  a ∈ N ∧ ¬ IsMax N a ∧ Below a g ∧ (∀ n ∈ N, Below a n → Disj g n) ∧
    (parent g = a ∨ ∃ n ∈ N, Below a n ∧ ¬ Disj (parent g) n)

/-- **Dfn-Closure.** The sparse closure: the maximal elements of `N` and the gaps of the others. -/
def InCl (N : Finset Label) (c : Label) : Prop := IsMax N c ∨ ∃ a, IsGap N a c

end ProveDog.RegularPaving.SparseUnion
