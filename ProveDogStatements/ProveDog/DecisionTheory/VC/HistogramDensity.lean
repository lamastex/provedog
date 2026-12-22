/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Pairwise

/-!
# The L1 error of the data histogram on one partition: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramDensity (all four declarations are ours, and none is proposed
upstream; three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers and Mathlib, never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's (less its tactic file), and the source's `variable` and `open` lines are kept, so each
statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramDensity` (in the v4.32 development). The module has no
definition, so it has no Defs layer. The four lemmas and theorems move from the shared namespace
`ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.HistogramDensity`; the statements
are otherwise unchanged. The names they use from the closure are definitions only, and now live in the per-module
namespaces of `HistogramDev` (`histo`), `HistogramOp` (`histOp`), `EmpiricalHoeffding` (`cnt`) and `LugosiNobel`
(`partDev`), whose Defs layers this file imports and whose namespaces it opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramDensity

open MeasureTheory Finset Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.HistogramOp
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

lemma integrable_histo {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k)) (htop : ∀ k, ν (A k) ≠ ∞)
    (c : Fin m → ℝ) : Integrable (histo ν A c) ν := by
  sorry

/-- If `P` is the law of `f` on the cells, the histogram operator applied to `f` is the histogram of `P`'s cell
masses (the paper's `f~_n`). -/
lemma histOp_eq_histo_of_law {m : ℕ} (A : Fin m → Set X) (P : Measure X) {f : X → ℝ}
    (hP : ∀ k, (P (A k)).toReal = ∫ y in A k, f y ∂ν) :
    histOp ν A f = histo ν A (fun k => (P (A k)).toReal) := by
  sorry

/-- Over disjoint measurable cells, the cell integrals of a nonnegative integrable function sum to at most its
integral. -/
lemma sum_setIntegral_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Disjoint on A)) {φ : X → ℝ} (hφ : Integrable φ ν) (hφ0 : ∀ y, 0 ≤ φ y)
    (S : Finset (Fin m)) : ∑ k ∈ S, ∫ y in A k, φ y ∂ν ≤ ∫ y, φ y ∂ν := by
  sorry

/-- **The L1 error of the data histogram on one partition** (Lugosi and Nobel 1996, (10)-(15)). -/
theorem integral_abs_sub_histo_le (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i))
    {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hP : ∀ k, (P (pt i k)).toReal = ∫ y in pt i k, f y ∂ν)
    (G : Finset (Fin m)) {δ : ℝ} (hosc : ∀ k ∈ G, ∀ y ∈ pt i k, ∀ z ∈ pt i k, |g y - g z| ≤ δ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ 5 * ∫ y, |f y - g y| ∂ν + δ * ∑ k ∈ G, (ν (pt i k)).toReal
        + 2 * ∑ k ∈ Gᶜ, ∫ y in pt i k, |f y| ∂ν + ∫ y in (⋃ k, pt i k)ᶜ, |f y| ∂ν
        + partDev P pt i x / n := by
  sorry

end ProveDog.DecisionTheory.VC.HistogramDensity
