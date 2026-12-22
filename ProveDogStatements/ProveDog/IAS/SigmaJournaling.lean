/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaJournaling

/-!
# sigma-journaling, a condition (Dfn-SigmaJournaling): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.SigmaJournaling (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the law that checks Dfn-SigmaJournaling's definition. When the
per-commons factor holds every listed agent's sigma-chain (Dfn-SigmaChain), sigma-journaling holds exactly when every
in-vocabulary action with an observable effect is sigma-recorded: the condition is the write-through operator's
domain, read through the chain. A NEW theorem: stated here.

Labels such as Dfn-SigmaJournaling refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.SigmaJournaling

open ProveDog.IAS.SigmaChain

variable {Agent Action Ev T Op : Type*}

/-- **sigma-journaling is the write-through domain, when S^c holds the chains (Dfn-SigmaJournaling).** If the
per-commons factor holds every event of every listed agent's sigma-chain, then sigma-journaling holds exactly when
every action of a listed agent whose type is in the sigma-vocabulary and which has an observable effect is
sigma-recorded. -/
theorem sigmaJournaling_iff_recorded (agents : List Agent) (acts : Agent → List Action) (ty : Action → T)
    (Vsig : T → Prop) (op : Action → Option Op) (sigma : Agent → WriteThrough Action Ev) (inS : Ev → Prop)
    (hS : ∀ v ∈ agents, ∀ e ∈ agentChain (sigma v) (acts v), inS e) :
    Holds agents acts ty Vsig op sigma inS ↔
      ∀ v ∈ agents, ∀ a ∈ acts v, Vsig (ty a) → (op a).isSome = true → SigmaRecorded (sigma v) a := by
  sorry

end ProveDog.IAS.SigmaJournaling
