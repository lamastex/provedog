/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.HICLegs
public import Mathlib.Logic.Function.Basic

/-!
# Axm-HIC, its two legs over the commons sort: the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.HICLegs (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

Split from ProveDog's v4.32 development module `IasCert/Paper/HICLegs.lean` (the ledger row Paper.HICLegs), after the
proofs. The names move from `IasCert.Paper.HICLegs` to `ProveDog.IAS.HICLegs`; the statements are otherwise
unchanged, in the source's order: `legs_consistent` (a consistency model of both legs, with an effecting operation),
`hic2_independent` and `hic1_independent` (one independence countermodel per leg), and `llmFreeable_of_hic1` (a
consequence of HIC.1).

Labels such as Axm-HIC refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.HICLegs

/-- **Consistency.** Both legs hold in a model with an effecting operation. -/
theorem legs_consistent : HIC1 full ∧ HIC2 full ∧ ∃ (c : full.C) (o : full.Op), full.Eff o c := by
  sorry

/-- **(HIC.2) is independent of (HIC.1).** -/
theorem hic2_independent : ∃ M : HICStr, HIC1 M ∧ ¬ HIC2 M := by
  sorry

/-- **(HIC.1) is independent of (HIC.2).** -/
theorem hic1_independent : ∃ M : HICStr, HIC2 M ∧ ¬ HIC1 M := by
  sorry

/-- Under (HIC.1), every operation effecting some commons is LLM-free-able. -/
theorem llmFreeable_of_hic1 {M : HICStr} (h1 : HIC1 M) {o : M.Op} {c : M.C} (he : M.Eff o c) :
    LLMFreeable M o := by
  sorry

end ProveDog.IAS.HICLegs
