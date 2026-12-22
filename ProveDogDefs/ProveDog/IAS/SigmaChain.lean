/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Order.Basic

/-!
# The sigma-chain (Dfn-SigmaChain): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.SigmaChain (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.SigmaChain`) and, once its law is lifted, by the proof layer. It holds no theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-SigmaChain (the IAS Book, bb-v1.2.2 l.2225-2240),
replacing the partial carrier `IasCert.Paper.sigmaChain` (IasCert/Paper/SigmaSuff.lean l.42: one history's recorded
sub-sequence, with no per-agent index, no chain-link map and no commons order). The canon, in its words:

  The sigma-chain of a digital agent v in commons c is the sequence Xi^(v,c) = (E_1, E_2, ...), finite at each time,
  of the sigma-events that the write-through operator sigma_v (Dfn-WriteThroughOperator) has recorded for the
  sigma-recorded actions of v, in the order recorded, together with the chain-link map prev(E_n) := E_(n-1) for
  n >= 2, undefined at n = 1. The commons sigma-chain of c is the sequence of the events of all Xi^(v,c), v in V^c,
  ordered lexicographically by timestamp `at`, then by emitter `actor_agent` in the fixed order on E^c, then by
  position n in the emitter's own chain.

The model, and what it fixes:
- `WriteThrough Action Ev`, the write-through operator of one digital agent: a partial map from its actions to the
  sigma-events of its commons (`none` off its domain). It is the carrier Dfn-SigmaChain needs; Dfn-WriteThroughOperator
  is stated by it, with no law of its own here.
- `agentChain sigma acts`, the agent's sigma-chain: `acts` lists the agent's actions in the order they were recorded,
  so the chain is the recorded events in that order. It is the chain at one time: a list is finite, as the canon's
  chain is at each time, and the time index itself is not modelled.
- `prev xi n`, the chain-link map, 1-indexed as in the canon: the (n-1)-th event for 2 <= n <= length, else none.
- The timestamp `ts : Ev -> Time` (the canon's `at`; Time a linear order, the canon's R>=0) and the fixed total order
  on the entities (`LinearOrder Agent`). The commons chain carries each event with its emitter and its 1-based
  position (`Stamped`), the two keys after the timestamp; the events alone are `.map Stamped.ev`. The emitter is
  stamped from the chain's owner, not read from the event's `actor_agent`: equivalent under the canon, since sigma_v
  records only v's actions, so every event of v's chain has v as its emitter.
- `commonsChain ts agents xi`: the stamped events of every listed agent's chain, sorted by `commonsLe`, the
  lexicographic order on (timestamp, emitter, position). `agents` lists V^c (the law asks it to be duplicate-free).

Labels such as Dfn-SigmaChain refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.SigmaChain

variable {Action Ev Agent Time : Type*}

/-- The write-through operator of one digital agent (Dfn-WriteThroughOperator): a partial map from its actions to the
sigma-events of its commons, `none` off its domain. -/
abbrev WriteThrough (Action Ev : Type*) := Action → Option Ev

/-- An action is sigma-recorded when it lies in the domain of the write-through operator. -/
def SigmaRecorded (sigma : WriteThrough Action Ev) (a : Action) : Prop := (sigma a).isSome = true

/-- The sigma-chain of one digital agent (Dfn-SigmaChain): the sigma-events its write-through operator has recorded
for its sigma-recorded actions, in the order recorded. `acts` lists the agent's actions in the order recorded. -/
def agentChain (sigma : WriteThrough Action Ev) (acts : List Action) : List Ev := acts.filterMap sigma

/-- The chain-link map of a chain, 1-indexed as in the canon: `prev xi n` is the (n-1)-th event for
`2 ≤ n ≤ xi.length`, and undefined (`none`) at `n = 1` and past the chain's end. -/
def prev (xi : List Ev) (n : Nat) : Option Ev := if 2 ≤ n ∧ n ≤ xi.length then xi[n - 2]? else none

/-- A sigma-event of the commons sigma-chain with its emitter and its 1-based position in the emitter's own chain. -/
structure Stamped (Agent Ev : Type*) where
  emitter : Agent
  pos : Nat
  ev : Ev

/-- One agent's chain, each event stamped with the agent and its 1-based position, counting from `n`. -/
def stampFrom (a : Agent) : Nat → List Ev → List (Stamped Agent Ev)
  | _, [] => []
  | n, e :: es => ⟨a, n, e⟩ :: stampFrom a (n + 1) es

variable [LinearOrder Agent] [LinearOrder Time]

/-- The commons order (Dfn-SigmaChain): lexicographic by the timestamp `ts`, then by the emitter in the fixed order
on the entities, then by the position in the emitter's own chain. -/
def commonsLe (ts : Ev → Time) (x y : Stamped Agent Ev) : Bool :=
  decide (ts x.ev < ts y.ev) ||
    (decide (ts x.ev = ts y.ev) &&
      (decide (x.emitter < y.emitter) || (decide (x.emitter = y.emitter) && decide (x.pos ≤ y.pos))))

/-- The commons sigma-chain (Dfn-SigmaChain): the events of every listed agent's chain, each stamped with its emitter
and position, ordered by `commonsLe`. -/
def commonsChain (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev) : List (Stamped Agent Ev) :=
  (agents.flatMap fun a => stampFrom a 1 (xi a)).mergeSort (commonsLe ts)

/-- The events one emitter contributes to a stamped sequence, in the sequence's order. -/
def eventsOf (a : Agent) (l : List (Stamped Agent Ev)) : List Ev :=
  l.filterMap fun s => if s.emitter = a then some s.ev else none

end ProveDog.IAS.SigmaChain
