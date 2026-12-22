/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Combinatorics.Quiver.Basic

/-!
# The quiver of a relation: the definitions (the Defs layer)

Map home: ProveDog.Mathlib.Combinatorics.Quiver.ConnectedComponent (rule 3's three layers; new in
the slice rewrite, delta 4). This is the `ProveDogDefs` layer: the definitions only, trusted,
imported by both the Statements layer
(`ProveDogStatements.Mathlib.Combinatorics.Quiver.ConnectedComponent`) and the proof layer
(`ProveDog.Mathlib.Combinatorics.Quiver.ConnectedComponent`). It holds no theorem.

`Quiver.OfRel r` is a type synonym of `α`, in the pattern of `Quiver.Symmetrify` and `Quiver.Push`.
An arrow `a ⟶ b` is a proof of `r a b` lifted by `PLift`, since arrows live in `Type v`.
-/

@[expose] public section

namespace Quiver

variable {α : Type*}

/-- The quiver of a relation `r` on `α`: a type synonym of `α`, with an arrow `a ⟶ b` exactly
when `r a b`. -/
@[nolint unusedArguments]
def OfRel (_ : α → α → Prop) := α

/-- The arrows of `OfRel r` from `a` to `b` are the proofs of `r a b`, lifted to `Type`. -/
instance ofRelQuiver (r : α → α → Prop) : Quiver (OfRel r) :=
  ⟨fun a b : α ↦ PLift (r a b)⟩

end Quiver
