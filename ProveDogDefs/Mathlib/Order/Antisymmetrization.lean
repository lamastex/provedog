/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Logic.Relation

/-!
# Strongly connected components and the condensation: the definitions (the Defs layer)

Map home: ProveDog.Mathlib.Order.Antisymmetrization. This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.Mathlib.Order.Antisymmetrization`) and the proof layer
(`ProveDog.Mathlib.Order.Antisymmetrization`). It holds no theorem.

The slice rewrite (delta 5) merges here the Defs layers of
`ProveDog.Mathlib.Logic.Relation.Condensation` and `ProveDog.Mathlib.Logic.Relation.ControlledUnichain`:
`Relation.CondensedEdge` and `Relation.IsForwardClosed` are moved verbatim, so their rows stay `legacy`.
It adds `Antisymmetrization.CondensedEdge`, the condensation on the quotient of `α` by mutual
reachability. That definition is an existential over representatives, not a `Quotient.lift`, so it
carries no proof term into this trusted layer. The instance `IsPreorder α (ReflTransGen r)` it uses
is Mathlib's.
-/

@[expose] public section

namespace Relation

variable {α : Type*}

/-- An edge of the condensation of `r`, read on points: an `r`-edge from the strongly
connected component of `a` to that of `b`, where the two components differ. -/
def CondensedEdge (r : α → α → Prop) (a b : α) : Prop :=
  ∃ x y, AntisymmRel (ReflTransGen r) a x ∧ r x y ∧ AntisymmRel (ReflTransGen r) y b ∧
    ¬ AntisymmRel (ReflTransGen r) a b

/-- A set is forward closed under `r` when no `r`-step leaves it. -/
def IsForwardClosed (r : α → α → Prop) (s : Set α) : Prop :=
  ∀ ⦃x y⦄, r x y → x ∈ s → y ∈ s

end Relation

open Relation (ReflTransGen)

namespace Antisymmetrization

variable {α : Type*}

/-- The condensation of `r`, an edge between two strongly connected components: an edge from the
component `A` to the component `B` when some point of `A` has a condensed edge
(`Relation.CondensedEdge r`) to some point of `B`. -/
def CondensedEdge (r : α → α → Prop) (A B : Antisymmetrization α (ReflTransGen r)) : Prop :=
  ∃ a b, toAntisymmetrization (ReflTransGen r) a = A ∧
    toAntisymmetrization (ReflTransGen r) b = B ∧ Relation.CondensedEdge r a b

end Antisymmetrization
