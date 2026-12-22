/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.ENNReal.Real

/-!
# Consistency by coarsening: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Coarsen (three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof module. It
is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. Its Mathlib imports are the proof module's (less its tactic files), and the source's
`variable` and `open` lines are kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.Coarsen` (in the v4.32 development). The two theorems move from
the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.Coarsen`; the
statements are otherwise unchanged. They name this module's `nodeUnion` and `shallowNodes`, from its Defs layer, and,
from the closure, definitions only, which now live in the per-module namespaces of `HistogramConsistency` (`coarse`),
`HistogramDev` (`histo`), `EmpiricalHoeffding` (`cnt`), `LugosiNobel` (`cellTraces`) and `GlivenkoCantelli` (`firstN`),
whose Defs layers this file imports and whose namespaces it opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Coarsen

open MeasureTheory ProbabilityTheory Filter Finset Topology Metric Function
open scoped ENNReal Classical
open ProveDog.DecisionTheory.VC.HistogramConsistency ProveDog.DecisionTheory.VC.HistogramDev
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **(M2) gives (c).** For partitions labelled by a cell hierarchy whose deep cells are small, whose cells cover
`P`-almost everything, and whose shallow cells carry vanishing empirical mass (M2), the mass of the coarse region
tends to zero almost surely, for every `γ > 0`. -/
theorem coarse_tendsto_zero {V : Type*} [Countable (Finset V)] (cell : V → Set X)
    (hcell : ∀ v, MeasurableSet (cell v)) (dep : V → ℕ) (shallow : ℕ → Finset V)
    (hshallow : ∀ k v, v ∈ shallow k ↔ dep v < k)
    (hsmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ dep v → ∀ y ∈ cell v, ∀ z ∈ cell v, dist y z < γ)
    {ι : Type*} {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X) (lab : ∀ n, ι → Fin (m n) → V)
    (hlab : ∀ n i j, pt n i j = cell (lab n i j))
    (P : Measure X) [IsProbabilityMeasure P] (hcover : ∀ n i, P (⋃ j, pt n i j)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))
        (firstN ξ n ω) / n) atTop (𝓝 0)) :
    ∀ γ > 0, ∀ᵐ ω ∂μ, Tendsto (fun n => (P (coarse (pt n (I n ω)) γ)).toReal) atTop (𝓝 0) := by
  sorry

/-- **Consistency by coarsening, abstract form**: Lugosi-Nobel Theorem 1 with condition (c) replaced by (M2), for
partitions labelled by a cell hierarchy whose deep cells are small. -/
theorem consistency_of_coarsening (ν : Measure X) [ν.Regular] {V : Type*} [Countable (Finset V)]
    (cell : V → Set X) (hcell : ∀ v, MeasurableSet (cell v)) (dep : V → ℕ) (shallow : ℕ → Finset V)
    (hshallow : ∀ k v, v ∈ shallow k ↔ dep v < k)
    (hsmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ dep v → ∀ y ∈ cell v, ∀ z ∈ cell v, dist y z < γ)
    {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X) (lab : ∀ n, ι → Fin (m n) → V)
    (hlab : ∀ n i j, pt n i j = cell (lab n i j))
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (htop : ∀ n i k, ν (pt n i k) ≠ ∞)
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f ν) (hf0 : ∀ y, 0 ≤ f y)
    (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hcover : ∀ n i, P (⋃ j, pt n i j)ᶜ = 0)
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))
        (firstN ξ n ω) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (pt n (I n ω))
        (fun k => cnt (pt n (I n ω) k) (firstN ξ n ω) / n) y| ∂ν) atTop (𝓝 0) := by
  sorry

end ProveDog.DecisionTheory.VC.Coarsen
