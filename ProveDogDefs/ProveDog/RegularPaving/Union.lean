/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Filter

/-!
# The union of pavings, the sparse common refinement and its locality: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Union (generic regular-paving algebra). Of the three layers (definitions,
statements, proofs), this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.RegularPaving.Union`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Union`).
It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Union`: the definitions `Refines`, `Antichain`, `RunInternal`,
`restrictTo`, `UpVal` and `OpVal` are moved here verbatim, in source order, from the namespace `ProveDog.L1MDE.Union` to
`ProveDog.RegularPaving.Union`. A paving of the fixed root box is its finite ancestor-closed set of internal nodes
(`AncClosed`, `leavesOf`: `ProveDog.RegularPaving.ThresholdPaving`); cells are labels (`ProveDog.RegularPaving.Labels`),
and "the cell of `x` lies in the cell of `a`" is `AncOrSelf a x`; `Below` and `Disj` are
`ProveDog.RegularPaving.SparseUnion`'s. `restrictTo` filters with the instance `Decidable (AncOrSelf a x)` of the Labels
Defs layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Union

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.RegularPaving.SparseUnion

/-! ### Pavings: leaves and refinement -/

/-- `J` refines `I`: every leaf of `J` lies at or below a leaf of `I` (each leaf cell of `J` lies in a leaf cell of
`I`). -/
def Refines (J I : Finset Label) : Prop := ∀ l ∈ leavesOf J, ∃ m ∈ leavesOf I, AncOrSelf m l

/-! ### Prop-SparseUnion (iii), at the level of sets (the list merge itself is not modelled) -/

/-- An antichain of labels: no two distinct elements are nested. -/
def Antichain (A : Finset Label) : Prop := ∀ x ∈ A, ∀ y ∈ A, AncOrSelf x y → x = y

/-- The internal nodes of the paving that `Gaps(a, run)` lists: the strict ancestors of the elements of `N` strictly
below `a`. At or below `a` they are the internal nodes of the paving of `x_a` whose internal nodes are the strict
ancestors of the run at or below `a`. -/
def RunInternal (N : Finset Label) (a v : Label) : Prop := ∃ n ∈ N, Below a n ∧ Below v n

/-! ### Lem-LocalRefine -/

/-- `N_w = {a ∈ N : a ⊑ w}`: the elements of `N` at or below `w`. -/
def restrictTo (w : Label) (N : Finset Label) : Finset Label := N.filter fun x => AncOrSelf w x

/-- `f↑(u) = v` (Dfn-Operate): `v = f a` for an element `a` of the support `A` with `u ⊑ a`, or `v = e` when `u` is
disjoint from every element of `A`. -/
def UpVal {α : Type*} (A : Finset Label) (f : Label → α) (e : α) (u : Label) (v : α) : Prop :=
  (∃ a ∈ A, AncOrSelf a u ∧ v = f a) ∨ ((∀ a ∈ A, Disj u a) ∧ v = e)

/-- The value `v = f₁↑(u) ⋆ f₂↑(u)` of `MRPOperate(f₁, f₂, ⋆, e)` at a cell `u` of `U(A, B)` (Dfn-Operate). -/
def OpVal {α : Type*} (A B : Finset Label) (f₁ f₂ : Label → α) (star : α → α → α) (e : α) (u : Label) (v : α) :
    Prop :=
  ∃ v₁ v₂, UpVal A f₁ e u v₁ ∧ UpVal B f₂ e u v₂ ∧ v = star v₁ v₂

end ProveDog.RegularPaving.Union
