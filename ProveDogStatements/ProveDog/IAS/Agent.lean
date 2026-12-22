/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Agent
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Order.Disjoint

/-!
# Agent (Dfn-Agent): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.Agent (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: two laws that check Dfn-Agent's definition (bb-v1.2.2 l.689-735).
- **The kinds law** (Dfn-Agent: "They are of three disjoint kinds, Ag^c(t) = O^c(t) ⊔ V^c(t) ⊔ N^c(t)"; with
  Dfn-CoreSignature's and Dfn-Agent's Status: "the entities are the operators and the digital agents; the other agents
  ... are not entities and emit no sigma-events"): for well-formed commons-level agent data
  (`CommonsAgents.WellFormed`: V^c(t) ⊆ E^c(t), E^c(t) ⊆ Ag^c(t)), the agents are the disjoint union of the operators,
  the digital agents and the other agents, and the entity set is exactly the operators together with the digital
  agents.
- **Non-vacuity**: Dfn-Agent is satisfiable. The one-time (`Unit`), two-state (`Bool`), one-act (`Unit`) system --
  a predicate true of one state, an act assigned at every crossing -- is an agent (`IsAgent`) whose being set R_P is
  non-empty.

NEW theorems: stated here.

Labels such as Dfn-Agent refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Agent

variable {Ident : Type*} [DecidableEq Ident]

/-- **The kinds law (Dfn-Agent, with Dfn-CoreSignature's and Dfn-Agent's Status).** For well-formed commons-level
agent data, the agents are of three disjoint kinds, Ag^c(t) = O^c(t) ⊔ V^c(t) ⊔ N^c(t), and the entities are exactly
the operators and the digital agents, E^c(t) = O^c(t) ∪ V^c(t), so the other agents are no entities. -/
theorem kinds_law (c : CommonsAgents Ident) (hwf : c.WellFormed) :
    c.Ag = c.O ∪ c.V ∪ c.N ∧ Disjoint c.O c.V ∧ Disjoint (c.O ∪ c.V) c.N ∧ c.E = c.O ∪ c.V := by
  sorry

/-- **Non-vacuity (Dfn-Agent is satisfiable).** The one-time, two-state, one-act system is an agent, and its being
set is non-empty. -/
theorem exists_agent_nonempty_being :
    ∃ P : AgentSystem Unit Bool Unit, IsAgent P ∧ ∃ t, t ∈ being P := by
  sorry

end ProveDog.IAS.Agent
