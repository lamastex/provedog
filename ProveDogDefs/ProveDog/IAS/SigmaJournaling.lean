/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaChain

/-!
# sigma-journaling, a condition (Dfn-SigmaJournaling): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.SigmaJournaling (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.SigmaJournaling`) and, once its law is lifted, by the proof layer. It holds no
theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-SigmaJournaling (the IAS Book, bb-v1.2.2
l.919-932), replacing the partial carrier `IasCert.Paper.SigmaRecLoss.Recorded` (SigmaRecLoss.lean l.42: one
journal's "has a record" clause, with no write-through operator and no per-commons factor). The canon, in its words:

  A substrate satisfies sigma-journaling when every action a in Action_v of every digital agent v in V^c whose type
  ty(a) lies in the sigma-vocabulary V_sigma and whose effect is an operation op(a) in Op (Axm-HIC), for the partial
  map op : Action_v -> Op that sends an action with an observable effect to the substrate-effecting operation it
  performs, has a record written through the write-through operator sigma_v into the per-commons factor S^c of its
  commons.

The model, and what it fixes:
- `agents` lists V^c; `acts v` lists the actions v TOOK (a snapshot, the chain at one time, as in
  `ProveDog.IAS.SigmaChain`), not the canon's whole set Action_v: the condition is read over the actions taken; `ty` and the predicate `Vsig` give the type and the sigma-vocabulary; `op`, the partial
  map to the operations of Axm-HIC (an abstract type `Op`), `none` for an action with no observable effect.
- `sigma v` is v's write-through operator (`ProveDog.IAS.SigmaChain.WriteThrough`); the predicate `inS` says which
  sigma-events the per-commons factor S^c holds. "Has a record written through sigma_v into S^c" is: sigma_v is
  defined at the action and S^c holds the event it gives.
- It is a condition, not a theorem (the canon's Status): it states that the records exist, never that the record
  comes before the effect (Prp-SigmaDiscipline).

Labels such as Dfn-SigmaJournaling refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.SigmaJournaling

open ProveDog.IAS.SigmaChain

variable {Agent Action Ev T Op : Type*}

/-- **sigma-journaling, a condition (Dfn-SigmaJournaling).** Every action of every listed digital agent whose type is
in the sigma-vocabulary and which has an observable effect (an operation) has a record written through that agent's
write-through operator into the per-commons factor. -/
def Holds (agents : List Agent) (acts : Agent → List Action) (ty : Action → T) (Vsig : T → Prop)
    (op : Action → Option Op) (sigma : Agent → WriteThrough Action Ev) (inS : Ev → Prop) : Prop :=
  ∀ v ∈ agents, ∀ a ∈ acts v, Vsig (ty a) → (op a).isSome = true → ∃ e, sigma v a = some e ∧ inS e

end ProveDog.IAS.SigmaJournaling
