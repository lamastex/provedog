/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Commons

/-!
# Commons (Dfn-Commons): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.Commons (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: two laws that check Dfn-Commons' definition (bb-v1.2.2 l.4101-4130).
- **Non-vacuity of O^c(t) (the Status, l.4120-4122)**: "the set O^c(t) may be empty in this definition" -- the
  definition imposes neither (HIC.1)'s non-empty Opr(c) nor any non-empty kind. A commons whose operators, digital
  agents and other agents are all empty at every time still satisfies Dfn-Commons.
- **The tuple determines the commons (the definition's own lead sentence: a commons "is ... the tuple (O^c, V^c,
  N^c, Spec^c, s^c)")**: two commons that agree at every time on O^c, V^c, N^c, Spec^c and s^c are the same commons.
  This replaces the suggested "Ag^c(t) = O^c(t) ∪ V^c(t) ∪ N^c(t), and an agent that is no operator and no digital
  agent is an other agent" claim: over `CommonsData`, that claim is `ProveDog.IAS.Agent.kinds_law` specialised to
  `c.agents t` under `c.agentsWF t` -- a restatement of Agent's own law, not a claim of Dfn-Commons itself. The
  claim below is a different reading of l.4101-4130: that the five-component tuple is all there is to a commons,
  i.e. the commons is determined by (not merely satisfies) its tuple.

NEW theorems: stated here.

Labels such as Dfn-Commons refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Commons

/-- **A commons with no operator, at any time (Dfn-Commons, the Status, l.4120-4122).** The definition does not
impose (HIC.1)'s non-empty Opr(c) on O^c(t): a commons whose operators, digital agents and other agents are all
empty at every time still satisfies Dfn-Commons. -/
theorem exists_commons_no_operator :
    ∃ c : CommonsData Nat Unit Unit Nat, (∀ t, c.O t = ∅) ∧ (∀ t, c.V t = ∅) ∧ (∀ t, c.N t = ∅) := by
  sorry

variable {Ident Spec State Time : Type*} [DecidableEq Ident]

/-- **The tuple determines the commons (Dfn-Commons' lead sentence: a commons "is ... the tuple (O^c, V^c, N^c,
Spec^c, s^c)").** Two commons that agree, at every time, on their operators, their digital agents, their other
agents, their specification and their state are the same commons. -/
theorem eq_of_tuple_eq (c₁ c₂ : CommonsData Ident Spec State Time) (hO : ∀ t, c₁.O t = c₂.O t)
    (hV : ∀ t, c₁.V t = c₂.V t) (hN : ∀ t, c₁.N t = c₂.N t) (hSpec : ∀ t, c₁.spec t = c₂.spec t)
    (hState : ∀ t, c₁.state t = c₂.state t) : c₁ = c₂ := by
  sorry

end ProveDog.IAS.Commons
