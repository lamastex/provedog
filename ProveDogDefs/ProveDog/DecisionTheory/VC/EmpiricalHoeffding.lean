/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic

/-!
# Hoeffding's inequality for the empirical count: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding (a partial upstream split kept whole at its home; three
layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by
both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.EmpiricalHoeffding`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding`). It holds no theorem.

Split from `ProveDog.DecisionTheory.VC.EmpiricalHoeffding` (namespace `ProveDog.DecisionTheory.VC`, shared), in the
v4.32 development. The one definition, the empirical count `cnt`, is moved here verbatim; its namespace is now the
module's own, `ProveDog.DecisionTheory.VC.EmpiricalHoeffding`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X]

/-- The empirical count of `C` on the sample `x`. -/
noncomputable def cnt {n : ℕ} (C : Set X) (x : Fin n → X) : ℝ := ∑ j, C.indicator (1 : X → ℝ) (x j)

end ProveDog.DecisionTheory.VC.EmpiricalHoeffding
