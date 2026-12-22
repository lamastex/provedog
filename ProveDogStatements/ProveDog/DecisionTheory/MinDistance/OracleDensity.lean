/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The minimum-distance oracle inequality for general densities: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity (beside `MinDistance.Oracle`). Of the three
layers (definitions, statements, proofs), this is the `ProveDogStatements` layer: every theorem of the proof
module, with the SAME name and statement and a `sorry` body. It imports only its Defs layer (for `yset` and `dev`) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. Its Mathlib imports are the proof module's, less its tactic file (`Mathlib.Tactic.Linarith`). No statement names a
declaration of MinDistance, so no MinDistance layer is imported.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OracleDensity`, written after the proofs.
The theorems move into the namespace `ProveDog.DecisionTheory.MinDistance.OracleDensity`; their statements are
otherwise the source's. `measurableSet_yset` is kept with its statement and gains a docstring: it is Mathlib's
`measurableSet_lt` with `yset` unfolded.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.MinDistance.OracleDensity

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Scheffé's bound.** If `∫ g = 0`, then `|∫_A g| <= (1/2) ∫ |g|` for every measurable set `A`. -/
theorem abs_setIntegral_le_half {g : α → ℝ} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0)
    {A : Set α} (hA : MeasurableSet A) :
    |∫ x in A, g x ∂μ| ≤ (1 / 2) * ∫ x, |g x| ∂μ := by
  sorry

/-- **Scheffé's identity.** If `∫ g = 0`, `g >= 0` on the measurable set `A` and `g <= 0` off it, then
`∫ |g| = 2 ∫_A g`. -/
theorem integral_abs_eq_two_setIntegral {g : α → ℝ} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0)
    {A : Set α} (hA : MeasurableSet A) (hpos : ∀ x ∈ A, 0 ≤ g x) (hneg : ∀ x ∈ Aᶜ, g x ≤ 0) :
    ∫ x, |g x| ∂μ = 2 * ∫ x in A, g x ∂μ := by
  sorry

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A Yatracos set of measurable candidates is measurable
(= Mathlib's `measurableSet_lt` with `yset` unfolded). -/
theorem measurableSet_yset (p : ι → α → ℝ) (hp : ∀ i, Measurable (p i)) (i j : ι) :
    MeasurableSet (yset p i j) := by
  sorry

/-- The gap on one Yatracos set is at most the deviation. -/
theorem gap_le_dev (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) (h : α → ℝ) (i j : ι) :
    |∫ x in yset p i j, h x ∂μ - e (yset p i j)| ≤ dev p e μ h := by
  sorry

/-- A bound on every gap bounds the deviation. -/
theorem dev_le (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) (h : α → ℝ) {c : ℝ}
    (H : ∀ i j, |∫ x in yset p i j, h x ∂μ - e (yset p i j)| ≤ c) : dev p e μ h ≤ c := by
  sorry

/-- **The pair step, proved.** For candidates of equal integral, `∫ |p i - p j| <= 2 Δ_i + 2 Δ_j`: Scheffé's
identity on the Yatracos set `{p j < p i}`, then the gaps of `p i` and `p j` there. -/
theorem pair_step (p : ι → α → ℝ) (e : Set α → ℝ) (hp : ∀ i, Measurable (p i))
    (hpi : ∀ i, Integrable (p i) μ) (i j : ι) (h : ∫ x, p i x ∂μ = ∫ x, p j x ∂μ) :
    ∫ x, |p i x - p j x| ∂μ ≤ 2 * dev p e μ (p i) + 2 * dev p e μ (p j) := by
  sorry

/-- **The truth-side deviation step `hdev`, proved.** Each candidate's deviation is at most half its `L1` error
plus the truth's deviation: `Δ_k <= (1/2) ∫ |p k - f| + Δ`. -/
theorem dev_le_half_err (p : ι → α → ℝ) (e : Set α → ℝ) (f : α → ℝ) (hp : ∀ i, Measurable (p i))
    (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (hmass : ∀ i, ∫ x, p i x ∂μ = ∫ x, f x ∂μ) (k : ι) :
    dev p e μ (p k) ≤ (1 / 2) * ∫ x, |p k x - f x| ∂μ + dev p e μ f := by
  sorry

/-- **The truth-side triangle step `htri`, proved.** The `L1` triangle inequality through the truth:
`∫ |p i - f| <= ∫ |p j - f| + ∫ |p i - p j|`. -/
theorem err_triangle (p : ι → α → ℝ) (f : α → ℝ) (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (i j : ι) :
    ∫ x, |p i x - f x| ∂μ ≤ ∫ x, |p j x - f x| ∂μ + ∫ x, |p i x - p j x| ∂μ := by
  sorry

/-- **The selection step.** Over finitely many candidates a minimiser of the deviation exists. -/
theorem exists_min_dev (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) :
    ∃ iHat : ι, ∀ k, dev p e μ (p iHat) ≤ dev p e μ (p k) := by
  sorry

/-- **Thm-Oracle (i), for general densities.** Let the candidates `p θ` be measurable and integrable with the
same integral as the integrable `f`, `e` any set function (the validation empirical measure), and `iHat` a
minimiser of the deviation `Δ_θ = dev p e μ (p θ)` over the Yatracos class. Then, with `Δ = dev p e μ f`,
`∫ |p iHat - f| <= 3 ∫ |p θ - f| + 4 Δ` for every candidate `θ`. All four proof steps of
`min_distance_oracle` are proved here; none is a hypothesis. -/
theorem oracle (p : ι → α → ℝ) (f : α → ℝ) (e : Set α → ℝ)
    (hp : ∀ i, Measurable (p i)) (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (hmass : ∀ i, ∫ x, p i x ∂μ = ∫ x, f x ∂μ)
    (iHat : ι) (hsel : ∀ k, dev p e μ (p iHat) ≤ dev p e μ (p k)) :
    ∀ j, ∫ x, |p iHat x - f x| ∂μ ≤ 3 * ∫ x, |p j x - f x| ∂μ + 4 * dev p e μ f := by
  sorry

end ProveDog.DecisionTheory.MinDistance.OracleDensity
