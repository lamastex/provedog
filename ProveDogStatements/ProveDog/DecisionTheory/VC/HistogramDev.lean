/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The estimation error of a histogram: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramDev (all ten declarations are ours, and no histogram PR is
proposed upstream; three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem
of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers and Mathlib, never
a proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's (less its tactic files), and the source's `variable` and `open` lines are kept, so each
statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramDev` (in the v4.32 development). The nine theorems move
from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramDev`; the statements are otherwise unchanged. The names they use from the closure
now live in the per-module namespaces of `EmpiricalHoeffding` (`cnt`), `LugosiNobel` (`partDev`, `cellTraces`) and
`GlivenkoCantelli` (`firstN`), opened below.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramDev

open MeasureTheory ProbabilityTheory Filter Finset Real Function Topology
open scoped ENNReal
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

lemma histo_sub {m : ℕ} (A : Fin m → Set X) (c c' : Fin m → ℝ) (y : X) :
    histo ν A c y - histo ν A c' y = histo ν A (c - c') y := by
  sorry

/-- On disjoint cells, the absolute value of a histogram is the histogram of the absolute heights. -/
lemma abs_histo {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℝ) (y : X) :
    |histo ν A c y| = ∑ k, (A k).indicator (fun _ => |c k / (ν (A k)).toReal|) y := by
  sorry

/-- The L1 norm of a histogram on disjoint measurable cells of finite measure. -/
lemma integral_abs_histo {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℝ) :
    ∫ y, |histo ν A c y| ∂ν = ∑ k, |c k / (ν (A k)).toReal| * (ν (A k)).toReal := by
  sorry

/-- **The L1 distance of two histograms on the same partition** is the L1 distance of their cell masses, when every
cell has positive, finite measure (`integral_abs_histo_sub_le` below drops positivity, as an inequality). -/
lemma integral_abs_histo_sub {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (h0 : ∀ k, ν (A k) ≠ 0) (hdisj : Pairwise (Disjoint on A))
    (c c' : Fin m → ℝ) :
    ∫ y, |histo ν A c y - histo ν A c' y| ∂ν = ∑ k, |c k - c' k| := by
  sorry

/-- A height times its cell's measure is at most the cell's mass; equality unless the cell is null. -/
lemma abs_div_mul_le (a t : ℝ) (ht : 0 ≤ t) : |a / t| * t ≤ |a| := by
  sorry

/-- **The L1 distance of two histograms without the positive-measure hypothesis.** A null cell carries no
histogram mass, so the distance is at most the L1 distance of the cell masses. -/
lemma integral_abs_histo_sub_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A)) (c c' : Fin m → ℝ) :
    ∫ y, |histo ν A c y - histo ν A c' y| ∂ν ≤ ∑ k, |c k - c' k| := by
  sorry

/-- **The estimation error, null cells allowed**: the estimation error is at most the partition's deviation over
`n`, for cells of finite (possibly zero) measure. -/
theorem histDev_le_partDev (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i)) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
        - histo ν (pt i) (fun k => (P (pt i k)).toReal) y| ∂ν
      ≤ partDev P pt i x / n := by
  sorry

/-- **The estimation error of the histogram** (Lugosi and Nobel 1996, the step of Theorem 1's proof): the L1
distance between the empirical histogram and the histogram of the true cell masses is the partition's deviation
over `n`. -/
theorem histDev_eq_partDev (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (h0 : ∀ k, ν (pt i k) ≠ 0) (hdisj : Pairwise (Disjoint on pt i)) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) :
    ∫ y, |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
        - histo ν (pt i) (fun k => (P (pt i k)).toReal) y| ∂ν
      = partDev P pt i x / n := by
  sorry

variable {P : Measure X} [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The estimation error, almost surely, under (a) and (b).** For a sequence of countable families of partitions
satisfying the paper's conditions (a) and (b), with every cell of positive, finite reference measure (the chain of
`lugosi_nobel_theorem1` does not use this form: it uses `histDev_le_partDev`, which allows null cells): almost
surely, for every `ε > 0`, eventually every partition `i` of the `n`-th family has `∫ |f_n - f~_n| dν ≤ ε`. -/
theorem histDev_tendsto_zero_ab {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (htop : ∀ n i k, ν (pt n i k) ≠ ∞) (h0 : ∀ n i k, ν (pt n i k) ≠ 0)
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i,
      ∫ y, |histo ν (pt n i) (fun k => cnt (pt n i k) (firstN ξ n ω) / n) y
          - histo ν (pt n i) (fun k => (P (pt n i k)).toReal) y| ∂ν ≤ ε := by
  sorry

end ProveDog.DecisionTheory.VC.HistogramDev
