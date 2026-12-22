/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Logic.Function.Basic

/-!
# Axm-HIC, its two legs over the commons sort: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.HICLegs (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.IAS.HICLegs`) and the proof layer (`ProveDog.ProveDog.IAS.HICLegs`). It holds no theorem.

Split from ProveDog's v4.32 development module `IasCert/Paper/HICLegs.lean` (namespace `IasCert.Paper.HICLegs`; the
ledger row Paper.HICLegs). The definitions are moved here verbatim, in source order, into the namespace
`ProveDog.IAS.HICLegs`: a tau_HIC-structure `HICStr` (sorts H of accountable humans, C of commons and Op of
substrate-effecting operations; the operator relation Opr, the effect relation Eff, the four LLM-free relations and
the halt with every governance interface down, CanHaltDown), the relation `AllFour`, `LLMFreeable`, the two legs
`HIC1` (the control face) and `HIC2` (the floor-primary halt), and the model `full`. No definition body uses a theorem
of the module.

Labels such as Axm-HIC refer to the IAS Book (the canon). The root is posited, never proved: the module certifies a
consistency model of both legs and one independence countermodel per leg.
-/

@[expose] public section

namespace ProveDog.IAS.HICLegs

/-- A τ_HIC-structure. -/
structure HICStr where
  H : Type
  C : Type
  Op : Type
  Opr : H → C → Prop
  Eff : Op → C → Prop
  CanPerform : H → Op → Prop
  CanVerify : H → Op → Prop
  CanOverride : H → Op → Prop
  CanHalt : H → Op → Prop
  CanHaltDown : H → Op → Prop

variable (M : HICStr)

/-- `h` stands in all four LLM-free relations to `o`. -/
def AllFour (h : M.H) (o : M.Op) : Prop :=
  M.CanPerform h o ∧ M.CanVerify h o ∧ M.CanOverride h o ∧ M.CanHalt h o

def LLMFreeable (o : M.Op) : Prop := ∃ h, AllFour M h o

/-- (HIC.1) the control face. -/
def HIC1 : Prop :=
  ∀ c : M.C, (∃ h, M.Opr h c) ∧ ∀ o, M.Eff o c → ∃ h, M.Opr h c ∧ AllFour M h o

/-- (HIC.2) the floor-primary halt. -/
def HIC2 : Prop := ∀ c : M.C, ∀ o, M.Eff o c → ∃ h, M.Opr h c ∧ M.CanHaltDown h o

/-- The model with one human, one commons, one effecting operation and every relation true. -/
def full : HICStr :=
  { H := Unit, C := Unit, Op := Unit, Opr := fun _ _ => True, Eff := fun _ _ => True,
    CanPerform := fun _ _ => True, CanVerify := fun _ _ => True, CanOverride := fun _ _ => True,
    CanHalt := fun _ _ => True, CanHaltDown := fun _ _ => True }

end ProveDog.IAS.HICLegs
