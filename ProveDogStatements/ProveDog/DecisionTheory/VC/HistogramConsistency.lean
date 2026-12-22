/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Logic.Pairwise

/-!
# Theorem 1 of Lugosi and Nobel (1996): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency (three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's (less its tactic files), and the
source's `section`, `variable` and `open` lines are kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramConsistency` (in the v4.32 development). The three lemmas
and theorems move from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramConsistency`; the statements are otherwise unchanged. They name this module's
`coarse`, from its Defs layer, and, from the closure, definitions only, which now live in the per-module namespaces of
`HistogramDev` (`histo`), `EmpiricalHoeffding` (`cnt`), `LugosiNobel` (`partDev`, `cellTraces`) and `GlivenkoCantelli`
(`firstN`), whose Defs layers this file imports and whose namespaces it opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramConsistency

open MeasureTheory ProbabilityTheory Filter Finset Real Function Topology Metric
open scoped ENNReal Classical
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.EmpiricalHoeffding
  ProveDog.DecisionTheory.VC.LugosiNobel ProveDog.DecisionTheory.VC.GlivenkoCantelli

section Deterministic

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- **Decomposition (10) on one partition, with `g` kept on the coarse cells and the uncovered region.** -/
theorem integral_abs_sub_histo_le_g (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i))
    {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hP : ∀ k, (P (pt i k)).toReal = ∫ y in pt i k, f y ∂ν)
    (G : Finset (Fin m)) {δ : ℝ} (hosc : ∀ k ∈ G, ∀ y ∈ pt i k, ∀ z ∈ pt i k, |g y - g z| ≤ δ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ 2 * ∫ y, |f y - g y| ∂ν + δ * ∑ k ∈ G, (ν (pt i k)).toReal
        + 2 * ∑ k ∈ Gᶜ, ∫ y in pt i k, |g y| ∂ν + ∫ y in (⋃ k, pt i k)ᶜ, |g y| ∂ν
        + partDev P pt i x / n := by
  sorry

end Deterministic

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

lemma measurableSet_coarse {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k)) (γ : ℝ) :
    MeasurableSet (coarse A γ) := by
  sorry

/-- **Theorem 1 of Lugosi and Nobel (1996)**: under (a), (b) and (c), the histogram density estimates on the
data-driven partitions are strongly consistent in L1. -/
theorem lugosi_nobel_theorem1 (ν : Measure X) [ν.Regular] {ι : Type*} [Countable ι] {m : ℕ → ℕ}
    (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (htop : ∀ n i k, ν (pt n i k) ≠ ∞)
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f ν) (hf0 : ∀ y, 0 ≤ f y)
    (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hc : ∀ γ > 0, ∀ᵐ ω ∂μ, Tendsto (fun n => (P (coarse (pt n (I n ω)) γ)).toReal) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (pt n (I n ω))
        (fun k => cnt (pt n (I n ω) k) (firstN ξ n ω) / n) y| ∂ν) atTop (𝓝 0) := by
  sorry

end ProveDog.DecisionTheory.VC.HistogramConsistency
