/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.RitualEnforce

/-!
# Ritual enforcement, a condition (Dfn-RitualEnforce): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.RitualEnforce (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the law that checks Dfn-RitualEnforce's definition (a non-vacuity lemma): the onboarding prefix
has teeth. A session whose first sigma-event records a constructive act, of an agent that emitted anything before the
binding, has no onboarding prefix. A NEW theorem: stated here.

Labels such as Dfn-RitualEnforce refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.RitualEnforce

variable {Ev : Type*}

/-- **A constructive first act breaks the onboarding prefix (Dfn-RitualEnforce, non-vacuity).** If the session's
first sigma-event records a constructive act and the agent emitted some sigma-event before the binding, the session
has no onboarding prefix. -/
theorem not_onboardingPrefix_of_constructive_head (isRead : Ev → Bool) (reads : Ev → List Ev) (past : List Ev)
    (x : Ev) (rest : List Ev) (hx : isRead x = false) (hpast : past ≠ []) :
    ¬ OnboardingPrefix isRead reads past (x :: rest) := by
  sorry

end ProveDog.IAS.RitualEnforce
