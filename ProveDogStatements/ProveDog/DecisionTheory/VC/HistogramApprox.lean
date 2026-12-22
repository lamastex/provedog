/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Disjoint

/-!
# The approximation error of the histogram operator: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox (three layers: definitions, statements, proofs). This is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof module.
It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the
proof module its solution side. Its Mathlib imports are the proof module's (less its tactic files), and the source's
`variable` and `open` lines are kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramApprox` (in the v4.32 development). The five theorems
move from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramApprox`; the statements are otherwise unchanged. They name this module's `cellAvg`,
from its Defs layer, and the histogram operator `histOp`, now `ProveDog.DecisionTheory.VC.HistogramOp.histOp`, whose
Defs layer this file imports and whose namespace it opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramApprox

open MeasureTheory Finset Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.HistogramOp

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

lemma histOp_apply_of_mem {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (g : X → ℝ)
    {y : X} {k0 : Fin m} (hk0 : y ∈ A k0) : histOp ν A g y = cellAvg ν (A k0) g := by
  sorry

lemma histOp_apply_of_forall_notMem {m : ℕ} (A : Fin m → Set X) (g : X → ℝ) {y : X} (hy : ∀ k, y ∉ A k) :
    histOp ν A g y = 0 := by
  sorry

/-- **(12)-(14), pointwise.** If `g` oscillates by at most `δ` on `A`, then `|g - avg_A g| ≤ δ` on `A`. -/
lemma abs_sub_cellAvg_le {A : Set X} (htop : ν A ≠ ∞) (h0 : ν A ≠ 0) {g : X → ℝ} (hg : IntegrableOn g A ν)
    {δ : ℝ} (hosc : ∀ y ∈ A, ∀ z ∈ A, |g y - g z| ≤ δ) {y : X} (hy : y ∈ A) :
    |g y - cellAvg ν A g| ≤ δ := by
  sorry

/-- **(15).** On any cell, `∫_A |g - avg_A g| ≤ 2 ∫_A |g|`. -/
lemma setIntegral_abs_sub_cellAvg_le_two {A : Set X} (htop : ν A ≠ ∞) {g : X → ℝ}
    (hg : IntegrableOn g A ν) :
    ∫ y in A, |g y - cellAvg ν A g| ∂ν ≤ 2 * ∫ y in A, |g y| ∂ν := by
  sorry

/-- **The approximation error of the histogram operator** (Lugosi and Nobel 1996, eq. (11)-(15)). -/
theorem integral_abs_sub_histOp_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A))
    {g : X → ℝ} (hg : Integrable g ν) (G : Finset (Fin m)) {δ : ℝ}
    (hosc : ∀ k ∈ G, ∀ y ∈ A k, ∀ z ∈ A k, |g y - g z| ≤ δ) :
    ∫ y, |g y - histOp ν A g y| ∂ν
      ≤ δ * ∑ k ∈ G, (ν (A k)).toReal + 2 * ∑ k ∈ Gᶜ, ∫ y in A k, |g y| ∂ν
        + ∫ y in (⋃ k, A k)ᶜ, |g y| ∂ν := by
  sorry

end ProveDog.DecisionTheory.VC.HistogramApprox
