/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The maximal inequality for finitely many sub-Gaussian variables: the statements (the Statements layer)

Map home: ProveDog.Mathlib.Probability.Moments.SubGaussian (all four declarations in one PR, in namespace
`ProbabilityTheory`). Of the three layers (definitions, statements, proofs), this is the `ProveDogStatements`
layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. The module has
no definition, so it has no Defs layer: this file imports only Mathlib, never the proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side.

Split from ProveDog's v4.32 development module `L1MDE.SubgaussianMax`. The declarations move from the
namespace `L1MDE.SubgaussianMax` to Mathlib's `ProbabilityTheory`; the statements are unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The tangent line of the logarithm at `a`: `log y <= y / a + log a - 1` for `y, a > 0`. -/
lemma log_le_div_add_log {y a : ℝ} (hy : 0 < y) (ha : 0 < a) : Real.log y ≤ y / a + Real.log a - 1 := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite pointwise supremum of integrable functions is integrable. -/
lemma integrable_finsetSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ)
    (hY : ∀ i ∈ s, Integrable (Y i) μ) : Integrable (fun ω => s.sup' hs (fun i => Y i ω)) μ := by
  sorry

/-- **Maximal inequality, for one `t > 0`.** If each `Y i` has a sub-Gaussian MGF with parameter `c`, then
`E max_{i ∈ s} Y i <= log |s| / t + c t / 2`. -/
theorem integral_sup_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (c : ℝ≥0)
    (hY : ∀ i ∈ s, HasSubgaussianMGF (Y i) c μ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.log s.card / t + c * t / 2 := by
  sorry

/-- **Maximal inequality.** If each of `|s| >= 2` variables has a sub-Gaussian MGF with parameter `c > 0`, then
`E max_{i ∈ s} Y i <= sqrt(2 c log |s|)`. -/
theorem integral_sup_le_sqrt {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (c : ℝ≥0)
    (hY : ∀ i ∈ s, HasSubgaussianMGF (Y i) c μ) (hc : 0 < c) (hN : 2 ≤ s.card) :
    ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.sqrt (2 * c * Real.log s.card) := by
  sorry

end ProbabilityTheory
