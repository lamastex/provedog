/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaChain

/-!
# The write-through operator (Dfn-WriteThroughOperator): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.WriteThroughOperator (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.WriteThroughOperator`) and, once its laws are lifted, by the proof layer. It holds no
theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-WriteThroughOperator (the IAS Book, bb-v1.2.2
l.901-917), over the carrier `ProveDog.IAS.SigmaChain.WriteThrough` (the partial map, `none` off its domain) and
`ProveDog.IAS.SigmaChain.SigmaRecorded` (its domain), both used unchanged. That carrier is partial (row
Paper.SigmaChain: the event's type in V_sigma and its payload schema are not modelled, nor is the write into S^c); this
module adds what it lacks, defining nothing twice. The canon, in its words:

  For a commons c and a digital agent v in V^c, let Action_v be the set of actions of v and Ev^c the set of
  sigma-events of c. The write-through operator of v is a partial map sigma_v : Action_v -> Ev^c. An action a in
  Action_v is sigma-recorded when a in dom sigma_v, and then sigma_v(a) is the sigma-event that records a, written into
  the per-commons factor S^c of c; its type lies in the sigma-event-type vocabulary V_sigma, which fixes its payload
  schema.

The model, and what it fixes, clause by clause:
- The partial map sigma_v : Action_v -> Ev^c (l.902-905) is the carrier `WriteThrough Action Ev`; an action is
  sigma-recorded (l.906) when `SigmaRecorded sigma a`. One operator is one agent's, as in the canon; the commons c is
  implicit in `Ev` (the sigma-events of c). "The sigma-event that records a" (l.907) is the value `sigma a`: the canon
  gives no further relation between an action and its record.
- "Written into the per-commons factor S^c" (l.907): `S` is the set of states of S^c (Dfn-StateBundle l.1282-1283, the
  states of the commons' shared repository), `put s e` the state after the sigma-event `e` is written into the state
  `s`, and `holds s e` says the state `s` holds `e`. `writeStep put sigma s a` is the write-through of the action `a`
  on S^c (the operator acting on the bundle, Dfn-StateBundle l.1296-1298): `put s (sigma a)` when `a` is
  sigma-recorded, and nothing written through sigma_v otherwise. The clause is: from EVERY state, the write-through of
  a sigma-recorded `a` gives a state that holds sigma_v(a). It says nothing of later states: that the record persists
  in S^c is persistence content, not part of the definition (its Status, l.913-916; Dfn-BranchPersistence).
- "Its type lies in V_sigma" (l.907-908): `ty` gives each sigma-event its type, and the predicate `Vsig` is V_sigma (as
  in `ProveDog.IAS.SigmaJournaling`); V_sigma's finiteness (Dfn-CoreSignature l.636) is not used.
- "Which fixes its payload schema" (l.908): `schema t` is the schema the type `t` fixes, a predicate on payloads
  (`schema` is a function of the type, so the type fixes it), and `payload` gives each sigma-event its payload; the
  clause is read as: the payload of sigma_v(a) satisfies the schema of its type (Appendix B's check, l.6292). The
  catalogue of the schemas (Appendix B) is not modelled.
- Which actions are sigma-recorded is not fixed (its Status, l.910-912): `IsWriteThrough` puts no condition on the
  domain; the everywhere-undefined map satisfies it.

FIDELITY: exact over abstract types (S^c an abstract state type with its write `put` and its `holds`; V_sigma a
predicate on types; "fixes its payload schema" read as the payload satisfying its type's schema).

Labels such as Dfn-WriteThroughOperator refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.WriteThroughOperator

open ProveDog.IAS.SigmaChain

variable {Action Ev S T Pay : Type*}

/-- The write-through of one action on the per-commons factor (Dfn-WriteThroughOperator): from the state `s` of S^c, a
sigma-recorded action has its sigma-event written by `put`; an action off the domain writes nothing through the
operator, and the state is unchanged. -/
def writeStep (put : S → Ev → S) (sigma : WriteThrough Action Ev) (s : S) (a : Action) : S :=
  match sigma a with
  | some e => put s e
  | none => s

/-- **The write-through operator (Dfn-WriteThroughOperator).** The partial map `sigma` (the carrier `WriteThrough`) is
the write-through operator of a digital agent when, for every sigma-recorded action `a` with `sigma a = some e`: the
write-through of `a` from any state of the per-commons factor gives a state that holds `e`; the type of `e` lies in the
sigma-event-type vocabulary; and the payload of `e` satisfies the schema its type fixes. -/
def IsWriteThrough (holds : S → Ev → Prop) (put : S → Ev → S) (ty : Ev → T) (Vsig : T → Prop)
    (schema : T → Pay → Prop) (payload : Ev → Pay) (sigma : WriteThrough Action Ev) : Prop :=
  ∀ (a : Action) (e : Ev), sigma a = some e →
    (∀ s : S, holds (writeStep put sigma s a) e) ∧ Vsig (ty e) ∧ schema (ty e) (payload e)

end ProveDog.IAS.WriteThroughOperator
