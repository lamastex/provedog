/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Corollary 1 of Lugosi and Nobel (1996): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli (a partial upstream split kept whole at its home: only
`map_firstN`'s core is upstream-bound; three layers: definitions, statements, proofs). This is the `ProveDogStatements`
layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs
layers and Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake
target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its
solution side. Its Mathlib imports are the proof module's (less its tactic files), and the source's `variable` and
`open` lines are kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.GlivenkoCantelli` (in the v4.32 development). The declarations
move from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.GlivenkoCantelli`; the statements are otherwise unchanged. The names they use from the
closure (`partDev`, `cellTraces`) now live in the per-module namespace of `LugosiNobel`, opened below.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.GlivenkoCantelli

open MeasureTheory ProbabilityTheory Filter Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.LugosiNobel

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **The first `n` points of an i.i.d. sequence have the law `P^n`.** -/
lemma map_firstN {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) (n : ℕ) :
    μ.map (firstN ξ n) = Measure.pi (fun _ : Fin n => P) := by
  sorry

/-- **Borel-Cantelli on the samples of an i.i.d. sequence.** If the `P^n`-probabilities of the events `E n` are
summable, then almost surely the sample of the first `n` points avoids `E n` for all large `n`. -/
theorem ae_eventually_firstN_notMem {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) {E : ∀ n, Set (Fin n → X)} (hE : ∀ n, MeasurableSet (E n))
    (hsum : ∑' n, (Measure.pi fun _ : Fin n => P) (E n) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstN ξ n ω ∉ E n := by
  sorry

lemma measurable_partDev {ι : Type*} [Countable ι] {m : ℕ} (pt : ι → Fin m → Set X)
    (hm : ∀ i k, MeasurableSet (pt i k)) {n : ℕ} (i : ι) :
    Measurable (fun x : Fin n → X => partDev P pt i x) := by
  sorry

/-- **Corollary 1 of Lugosi and Nobel (1996)**, with the summability of Lemma 1's bound as the hypothesis: almost
surely, for every `ε > 0`, eventually every partition of the `n`-th family has count deviation at most `n ε`. -/
theorem lugosi_nobel_corollary1 {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n)
    (hsum : ∀ ε > 0, Summable fun n : ℕ => ((2 ^ m n * D n : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, partDev P (pt n) i (firstN ξ n ω) ≤ n * ε := by
  sorry

end ProveDog.DecisionTheory.VC.GlivenkoCantelli
