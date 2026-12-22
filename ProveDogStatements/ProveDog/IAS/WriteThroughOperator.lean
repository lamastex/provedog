/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.WriteThroughOperator

/-!
# The write-through operator (Dfn-WriteThroughOperator): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.WriteThroughOperator (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the two laws that check Dfn-WriteThroughOperator's definition. The write-through of a run of
actions, in the order recorded, writes into the per-commons factor exactly the agent's sigma-chain (Dfn-SigmaChain),
in its order, and nothing else. And for a write-through operator, after the run the per-commons factor holds the
chain's last event, whose type lies in the sigma-event-type vocabulary and whose payload satisfies its type's schema.
Only the last: that S^c still holds the earlier events is persistence, which the definition leaves out (its Status).
NEW theorems: stated here.

Labels such as Dfn-WriteThroughOperator refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.WriteThroughOperator

open ProveDog.IAS.SigmaChain

variable {Action Ev S T Pay : Type*}

/-- **The write-through of a run writes the sigma-chain (Dfn-WriteThroughOperator, with Dfn-SigmaChain).** Writing
through the operator, action by action in the order recorded, from the state `s` of the per-commons factor, is writing
the agent's sigma-chain, event by event in its order, from `s`. -/
theorem foldl_writeStep_eq_foldl_agentChain (put : S → Ev → S) (sigma : WriteThrough Action Ev) (s : S)
    (acts : List Action) :
    acts.foldl (writeStep put sigma) s = (agentChain sigma acts).foldl put s := by
  sorry

/-- **The last record is in S^c after the run (Dfn-WriteThroughOperator).** For a write-through operator, after the
write-through of a run of actions the per-commons factor holds the last event of the agent's sigma-chain; its type
lies in the sigma-event-type vocabulary and its payload satisfies the schema its type fixes. -/
theorem holds_last_of_isWriteThrough (holds : S → Ev → Prop) (put : S → Ev → S) (ty : Ev → T) (Vsig : T → Prop)
    (schema : T → Pay → Prop) (payload : Ev → Pay) (sigma : WriteThrough Action Ev)
    (hsig : IsWriteThrough holds put ty Vsig schema payload sigma) (s : S) (acts : List Action) (e : Ev)
    (hlast : (agentChain sigma acts).getLast? = some e) :
    holds (acts.foldl (writeStep put sigma) s) e ∧ Vsig (ty e) ∧ schema (ty e) (payload e) := by
  sorry

end ProveDog.IAS.WriteThroughOperator
