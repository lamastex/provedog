/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Hoeffding's inequality for the empirical count: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding (a partial upstream split kept whole at its home; three
layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof module,
with the SAME name and statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module,
and it is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is
not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the
proof module's (less its tactic files), so the statements elaborate in the same instance environment on both sides.

Split from `ProveDog.DecisionTheory.VC.EmpiricalHoeffding` (namespace `ProveDog.DecisionTheory.VC`, shared), in the
v4.32 development. The namespace is now the module's own, `ProveDog.DecisionTheory.VC.EmpiricalHoeffding`.
`integral_comp_eval` is the bridge to Mathlib's `MeasureTheory.integral_comp_eval`, kept with its own statement.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- Integrating a function of one coordinate against the product law.
= Mathlib's `MeasureTheory.integral_comp_eval` (one law, index `Fin n`). Kept in the Statements layer with its own
statement; deprecated in the proof layer in favour of Mathlib's name. -/
theorem integral_comp_eval (g : X → ℝ) (hg : Measurable g) (n : ℕ) (j : Fin n) :
    ∫ x, g (x j) ∂(Measure.pi fun _ : Fin n => P) = ∫ y, g y ∂P := by
  sorry

/-- **Hoeffding for an i.i.d. sum.** If `g` is measurable with values in `[a, a + 1]` and mean zero
under `P`, then `P^n {r ≤ ∑ j, g (x j)} ≤ exp (-2 r^2 / n)`. -/
theorem hoeffding_pi (g : X → ℝ) (hg : Measurable g) (a : ℝ) (hga : ∀ y, g y ∈ Set.Icc a (a + 1))
    (h0 : ∫ y, g y ∂P = 0) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : Fin n => P).real {x | r ≤ ∑ j, g (x j)} ≤ Real.exp (-2 * r ^ 2 / n) := by
  sorry

/-- **Hoeffding for the empirical count.** `P^n {r ≤ |cnt C x - n P(C)|} ≤ 2 exp (-2 r^2 / n)`. -/
theorem measure_abs_cnt_sub_ge_le {C : Set X} (hC : MeasurableSet C) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : Fin n => P) {x | r ≤ |cnt C x - n * (P C).toReal|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * r ^ 2 / n)) := by
  sorry

end ProveDog.DecisionTheory.VC.EmpiricalHoeffding
