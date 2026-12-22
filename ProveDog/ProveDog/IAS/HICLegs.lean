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
# Axm-HIC, its two legs over the commons sort: the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.HICLegs (the three layers: definitions, statements, proofs). Of the three layers,
this is the proof layer. The definitions (`HICStr`, `AllFour`, `LLMFreeable`, `HIC1`, `HIC2`, `full`) live in the Defs
layer, `ProveDogDefs.ProveDog.IAS.HICLegs`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.IAS.HICLegs`, which this module never
imports. It imports the Defs layer and the Statements layer's one Mathlib file. No earlier release module is cited.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/Paper/HICLegs.lean`
(namespace `IasCert.Paper.HICLegs`; the ledger row Paper.HICLegs), read in the release namespace `ProveDog.IAS.HICLegs`.
The source's definitions are in the Defs layer, verbatim. The statements and the proofs are the source's, verbatim and
in its order; nothing is re-proved. The source's `#print axioms` lines move after `end`, with full names. One
adaptation: the source's `import Mathlib.Logic.Basic` is no file at the release's Mathlib pin, so all three layers import `Mathlib.Logic.Function.Basic`; the module uses nothing beyond core Lean.

Labels such as Axm-HIC refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.HICLegs

/-- **Consistency.** Both legs hold in a model with an effecting operation. -/
theorem legs_consistent : HIC1 full ∧ HIC2 full ∧ ∃ (c : full.C) (o : full.Op), full.Eff o c :=
  ⟨fun _ => ⟨⟨(), trivial⟩, fun _ _ => ⟨(), trivial, trivial, trivial, trivial, trivial⟩⟩,
   fun _ _ _ => ⟨(), trivial, trivial⟩, ⟨(), (), trivial⟩⟩

/-- **(HIC.2) is independent of (HIC.1).** -/
theorem hic2_independent : ∃ M : HICStr, HIC1 M ∧ ¬ HIC2 M := by
  refine ⟨{ full with CanHaltDown := fun _ _ => False }, ?_, ?_⟩
  · exact fun _ => ⟨⟨(), trivial⟩, fun _ _ => ⟨(), trivial, trivial, trivial, trivial, trivial⟩⟩
  · intro h2
    obtain ⟨_, _, hd⟩ := h2 () () trivial
    exact hd

/-- **(HIC.1) is independent of (HIC.2).** -/
theorem hic1_independent : ∃ M : HICStr, HIC2 M ∧ ¬ HIC1 M := by
  refine ⟨{ full with Opr := fun _ _ => False, Eff := fun _ _ => False }, ?_, ?_⟩
  · intro _ _ he; exact he.elim
  · intro h1
    obtain ⟨⟨_, ho⟩, _⟩ := h1 ()
    exact ho

/-- Under (HIC.1), every operation effecting some commons is LLM-free-able. -/
theorem llmFreeable_of_hic1 {M : HICStr} (h1 : HIC1 M) {o : M.Op} {c : M.C} (he : M.Eff o c) :
    LLMFreeable M o := by
  obtain ⟨h, _, hall⟩ := (h1 c).2 o he
  exact ⟨h, hall⟩

end ProveDog.IAS.HICLegs

#print axioms ProveDog.IAS.HICLegs.legs_consistent
#print axioms ProveDog.IAS.HICLegs.hic2_independent
#print axioms ProveDog.IAS.HICLegs.hic1_independent
#print axioms ProveDog.IAS.HICLegs.llmFreeable_of_hic1
