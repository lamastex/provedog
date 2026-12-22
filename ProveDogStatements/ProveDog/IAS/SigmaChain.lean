/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaChain
public import Mathlib.Order.Basic

/-!
# The sigma-chain (Dfn-SigmaChain): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.SigmaChain (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side.

NEW in the release: the law that checks Dfn-SigmaChain's definition (a characterising lemma), the claim the canon's
Status makes of it (bb-v1.2.2 l.2235-2236): "This order keeps each Xi^(v,c) in its own order when timestamps do not
decrease along each agent's chain." It is a NEW theorem: stated and frozen here.

Labels such as Dfn-SigmaChain refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.SigmaChain

variable {Ev Agent Time : Type*} [LinearOrder Agent] [LinearOrder Time]

/-- **The commons order keeps each agent's order (Dfn-SigmaChain, its Status).** For a duplicate-free list of agents,
and a listed agent whose chain has timestamps that do not decrease along it, the events that agent contributes to
the commons sigma-chain are its own chain, in its own order. -/
theorem commonsChain_keeps_agent_order (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev)
    (hnd : agents.Nodup) {a : Agent} (ha : a ∈ agents)
    (hmono : (xi a).Pairwise (fun e e' => ts e ≤ ts e')) :
    eventsOf a (commonsChain ts agents xi) = xi a := by
  sorry

end ProveDog.IAS.SigmaChain
