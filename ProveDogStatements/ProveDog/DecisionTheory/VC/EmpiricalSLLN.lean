/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.Probability.StrongLaw

/-!
# The strong law for empirical cell frequencies: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN (a partial upstream split kept whole at its home: both
theorems are upstream-bound, and stay here for now; three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof module. It
is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. Its Mathlib imports are the proof module's, and the source's `variable` and `open` lines are
kept, so each statement elaborates as it does there. The module has no definition, so it has no Defs layer of its own.

Split from `ProveDog.DecisionTheory.VC.EmpiricalSLLN` (namespace `ProveDog.DecisionTheory.VC`, shared). The declarations
move from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.EmpiricalSLLN`; the statements are otherwise unchanged. The names they use from the closure
now live in the per-module namespaces of `EmpiricalHoeffding` (`cnt`) and `GlivenkoCantelli` (`firstN`), opened below.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.EmpiricalSLLN

open MeasureTheory ProbabilityTheory Filter Finset Topology Function
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **The strong law for one cell**: the empirical frequency of a measurable set converges to its probability. -/
theorem cnt_div_tendsto {C : Set X} (hC : MeasurableSet C) {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cnt C (firstN ξ n ω) / n) atTop (𝓝 (P C).toReal) := by
  sorry

/-- **The strong law for a countable family of cells, simultaneously.** -/
theorem cnt_div_tendsto_all {κ : Type*} [Countable κ] (C : κ → Set X) (hC : ∀ k, MeasurableSet (C k))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n : ℕ => cnt (C k) (firstN ξ n ω) / n) atTop (𝓝 (P (C k)).toReal) := by
  sorry

end ProveDog.DecisionTheory.VC.EmpiricalSLLN
