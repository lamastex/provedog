/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.CommonsContinuing
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# The continuing commons (Dfn-CommonsContinuing): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.CommonsContinuing (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: two laws that check Dfn-CommonsContinuing's definition (bb-v1.2.2 l.1088-1105).
- The satisfaction set of a union of presented axioms is the intersection of their satisfaction sets,
  Sat_{T1 ∪ T2} = Sat_{T1} ∩ Sat_{T2}: the presented axioms are the parameters of the theory (the In words, l.1097),
  and adding axioms can only shrink the set of states at which the commons is continuing.
- A non-vacuity lemma: with no presented axioms every substrate state is continuing, Sat_∅ = XX. It checks that the
  restriction of the class of models to the finite structures excludes no state of XX.

NEW theorems: stated here.

Labels such as Dfn-CommonsContinuing refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.CommonsContinuing

open ProveDog.IAS.SubstrateStructure

universe u v

variable {Sig : Signature.{u}} {X : Finset (List Bool)}

/-- **The satisfaction set of a union is the intersection (Dfn-CommonsContinuing).** A substrate state is a model of
SOMA with the presented axioms `T₁ ∪ T₂` exactly when it is one with `T₁` and one with `T₂`, so adding presented axioms
can only shrink the satisfaction set. The `DecidableEq` instance only forms the union of the two finite sets. -/
theorem sat_union [DecidableEq (Sentence Sig)] (P : Presentation.{u, v} Sig X) (T₁ T₂ : Finset (Sentence Sig)) :
    sat P (T₁ ∪ T₂) = sat P T₁ ∩ sat P T₂ := by
  sorry

/-- **With no presented axioms every state is continuing (Dfn-CommonsContinuing, non-vacuity).** The satisfaction set
of the empty set of presented axioms is the whole state space XX: every substrate state, a finite structure, is a model
of SOMA with no axioms. -/
theorem sat_empty (P : Presentation.{u, v} Sig X) : sat P ∅ = P.stateSpace := by
  sorry

end ProveDog.IAS.CommonsContinuing
