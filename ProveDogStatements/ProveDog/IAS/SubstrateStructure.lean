/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SubstrateStructure

/-!
# The substrate structure and its sub-signatures (Dfn-SubstrateStructure): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.SubstrateStructure (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the two laws that check Dfn-SubstrateStructure's definition, each a claim the canon makes of it.
(1) Its Status (growth), bb-v1.2.2 l.405-406: "The presentation x |-> S_x is injective, since the byte-content reduct
of S_x is x, so the identification of XX with X is a bijection" (onto XX, `stateSpace`, the presentation's range).
(2) Its In words, l.402: "The byte-content carrier is the von-Neumann floor, of which every other coordinate is a
sufficient projection": every cluster view is a function of the byte-content reduct. NEW theorems: stated here.

Labels such as Dfn-SubstrateStructure refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.SubstrateStructure

universe u v

variable {Sig : Signature.{u}} {X : Finset (List Bool)}

/-- **The presentation is injective (Dfn-SubstrateStructure, its Status (growth)).** Two states presented by the same
substrate structure are the same state, since the byte-content reduct of S_x is x. -/
theorem pres_injective (P : Presentation.{u, v} Sig X) : Function.Injective P.pres := by
  sorry

/-- **The byte floor determines every coordinate (Dfn-SubstrateStructure, its In words).** For each coordinate `j`
there is one map from byte-content structures to `Sigma_j`-structures that carries the byte-content reduct of S_x to
the cluster view S_x|Sigma_j, at every state x. -/
theorem clusterView_factors_through_byte (P : Presentation.{u, v} Sig X) (j : Coord) :
    ∃ F : SigStructure.{u, v} (P.sub .byte).toSignature → SigStructure.{u, v} (P.sub j).toSignature,
      ∀ x : {x // x ∈ X}, P.clusterView x j = F (P.clusterView x .byte) := by
  sorry

end ProveDog.IAS.SubstrateStructure
