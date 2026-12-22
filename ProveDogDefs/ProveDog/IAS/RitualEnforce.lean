/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaChain

/-!
# Ritual enforcement, a condition (Dfn-RitualEnforce): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.RitualEnforce (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.RitualEnforce`) and, once its law is lifted, by the proof layer. It holds no
theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-RitualEnforce (the IAS Book, bb-v1.2.2
l.4381-4392), replacing the skeletal carrier `IasCert.Paper.Axioms.RitualEnforce` (one onboarding time per label, with
no session binding, no onboarding prefix of reads and no read versus constructive act). The canon, in its words:

  A deployment satisfies ritual enforcement when, for every digital agent v in V^c and every session binding of v's
  canonical label (Dfn-IdentitylessSubstrate), the sequence of the sigma-events of c emitted by v during the
  binding's session [s, e), in the order of Dfn-CoreSignature, begins with an onboarding prefix: sigma-events
  recording that the session read the sigma-events emitted by v before the binding began, with no constructive act of
  the binding, an act other than a read, recorded (Dfn-SigmaJournaling) before the prefix ends.

The model, and what it fixes:
- The sigma-events emitted by v, in the commons order, are v's events of the commons sigma-chain
  (`ProveDog.IAS.SigmaChain.eventsOf v (commonsChain ts agents xi)`); those of the session are the ones whose
  timestamp lies in [s, e), and those before the binding the ones before s. Where bindings of one label overlap, the
  session's sequence holds the events of all of them, as the canon's Status says.
- A `Binding` is the label and its session [s, e); the realisation serving it plays no part.
- `isRead x` marks a sigma-event recording a read (every other event records a constructive act), and `reads x` lists
  the sigma-events that read records as read.
- `OnboardingPrefix isRead reads past session`: some prefix of the session holds only reads and, together, they read
  every event of `past`. A prefix of reads leaves no constructive act recorded before it ends.
- Three modelling points, named: (a) the order is the commons order of `ProveDog.IAS.SigmaChain`, which equals
  Dfn-CoreSignature's order only under Dfn-SigmaChain's second Status sentence, not stated there; (b) a prefix of reads
  only is STRICTER than "no constructive act of the binding" when bindings of one label overlap (another binding's
  constructive act also breaks it): conservative, and consistent with the Status, since the sessions cannot be told
  apart; (c) a session that emits nothing after a non-empty past has no onboarding prefix, as the canon's "begins with"
  reads; a weaker reading ("no constructive act before the reads") would be a change to the canon.

Labels such as Dfn-RitualEnforce refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.RitualEnforce

open ProveDog.IAS.SigmaChain

variable {Agent Ev Time : Type*}

/-- **The onboarding prefix (Dfn-RitualEnforce).** Some prefix of the session's events records only reads, and those
reads cover every event emitted before the binding began. -/
def OnboardingPrefix (isRead : Ev → Bool) (reads : Ev → List Ev) (past session : List Ev) : Prop :=
  ∃ p, p <+: session ∧ (∀ x ∈ p, isRead x = true) ∧ ∀ e ∈ past, ∃ x ∈ p, e ∈ reads x

/-- A session binding of a digital agent's canonical label, over the session [sessionStart, sessionEnd). -/
structure Binding (Agent Time : Type*) where
  agent : Agent
  sessionStart : Time
  sessionEnd : Time

variable [LinearOrder Agent] [LinearOrder Time]

/-- The sigma-events the binding's agent emitted before the binding began, in the commons order. -/
def emittedBefore (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev) (b : Binding Agent Time) :
    List Ev :=
  (eventsOf b.agent (commonsChain ts agents xi)).filter fun x => decide (ts x < b.sessionStart)

/-- The sigma-events the binding's agent emitted during the session [s, e), in the commons order. -/
def emittedDuring (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev) (b : Binding Agent Time) :
    List Ev :=
  (eventsOf b.agent (commonsChain ts agents xi)).filter fun x =>
    decide (b.sessionStart ≤ ts x ∧ ts x < b.sessionEnd)

/-- **Ritual enforcement, a condition (Dfn-RitualEnforce).** For every binding of a listed digital agent's label, the
agent's sigma-events of the session begin with an onboarding prefix over its events before the binding. -/
def Holds (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev) (bindings : List (Binding Agent Time))
    (isRead : Ev → Bool) (reads : Ev → List Ev) : Prop :=
  ∀ b ∈ bindings, b.agent ∈ agents →
    OnboardingPrefix isRead reads (emittedBefore ts agents xi b) (emittedDuring ts agents xi b)

end ProveDog.IAS.RitualEnforce
