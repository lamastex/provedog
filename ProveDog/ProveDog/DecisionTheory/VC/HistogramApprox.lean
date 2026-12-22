/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramOp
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
public import Mathlib.Tactic.Linarith

/-!
# The approximation error of the histogram operator: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox (three layers: definitions, statements, proofs; a
partial upstream split, the JRSSB port plan's sec 3 and D1: `abs_sub_cellAvg_le` and
`setIntegral_abs_sub_cellAvg_le_two` are bound for `ProveDog.Mathlib.MeasureTheory.Integral.Average` at their PR, and
the module stays whole at its home in this port). Of the three layers, this is the proof layer. The one definition,
the cell average `cellAvg` (the integral of `g` over the cell `A` divided by `ν(A)`), lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramApprox`, which this module never imports. It imports the Defs
layers of HistogramApprox (for `cellAvg`), HistogramOp (for the histogram operator `histOp`) and HistogramDev (for the
histogram `histo`, the body of `histOp`), the proof module of HistogramOp (the home of the source's one import; none of
its theorems is cited), the Statements' Mathlib files, and one tactic file (`Linarith`).

Lugosi and Nobel (1996), Theorem 1 (p.694-695, eq. (11)-(15)), step T1-C: the approximation error of the histogram
operator. On disjoint measurable cells `A k` of finite reference measure (null cells allowed), `histOp ν A g` is the
cell average `cellAvg ν (A k) g` on `A k` and `0` off the cells. For an integrable `g` and any set `G` of cells on
which `g` oscillates by at most `δ`:
`∫ |g - histOp g| ≤ δ ∑_{k ∈ G} ν(A k) + 2 ∑_{k ∉ G} ∫_{A k} |g| + ∫_{(⋃ k, A k)ᶜ} |g|`.
The paper's (12)-(14) is the first term (`|g - avg|` is bounded pointwise by the oscillation, which avoids Fubini), its
(15) the second, and the cells of infinite measure in its (11) the third.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/HistogramApprox.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
HistogramOp, HistogramDev and the rest of the VC trunk) into the release's per-module namespace,
`ProveDog.DecisionTheory.VC.HistogramApprox`, with the Statements' `open` and `variable` lines. Every hypothesis is the
statement's own; no statement's text changes; the theorems keep the source's order (the Statements' order). Where a
proof differs from the source's:
- `cellAvg` moved to the Defs layer, which this module imports and never redefines; `histOp` is read in its release
  home through the Statements' `open ProveDog.DecisionTheory.VC.HistogramOp`. The Statements do not open HistogramDev,
  so `unfold histo` (`histOp_apply_of_mem`, `histOp_apply_of_forall_notMem`) names it in full,
  `ProveDog.DecisionTheory.VC.HistogramDev.histo` (no `open` is added).
- The drift fix of the JRSSB port plan's sec 6: `integrable_finset_sum` (`hS`) and `integral_finset_sum` (`hsplit`) of
  `integral_abs_sub_histOp_le` become `integrable_finsetSum` and `integral_finsetSum`, the names and forms the green
  release modules `VC.HistogramOp`, `ProveDog.Mathlib.Probability.Moments.SubGaussian` and `RegularPaving.CellIntegral`
  use.
- A tactic outside the imports is replaced: `push_neg at hy` (`integral_abs_sub_histOp_le`, `hpt`, the branch where no
  cell holds `y`) becomes `have hy : ∀ k, y ∉ A k := fun k hk => hy ⟨k, hk⟩`, the statement `push_neg` gives, under
  the same name, as `VC.HistogramOp` has it. The source's `linarith` (`setIntegral_abs_sub_cellAvg_le_two`) is kept,
  with its tactic file `Mathlib.Tactic.Linarith` imported by name.
- Nine private helpers. `histApprox_indicator_mem_aux` and `histApprox_indicator_notMem_aux` (an indicator on and off
  its set: `Set.indicator_of_mem` / `Set.indicator_of_notMem` with the function argument, then without it, then
  `if_pos` / `if_neg` read through the definition); `histApprox_notMem_of_disjoint_aux` (the source's inline
  `Set.disjoint_left.mp (hdisj hne) h hk0` step, kept first, `Set.disjoint_iff` second; the `hyk` of
  `histOp_apply_of_mem` and of `hpt` is now its term, with the source's statement); `histApprox_notMem_compl_aux` and
  `histApprox_mem_compl_aux` (a point of some cell is not in `(⋃ k, A k)ᶜ`, a point of no cell is: `Set.mem_compl_iff`
  with `Set.mem_iUnion`, then `Set.mem_compl` or `Set.notMem_compl_iff`, then the definitional reading of `ᶜ`);
  `histApprox_div_mul_cancel_aux` (`a / t * t = a`: `div_mul_cancel₀` first, then `div_eq_mul_inv`, `mul_assoc`,
  `mul_comm`, `mul_inv_cancel₀`, `mul_one`, as `VC.HistogramDev` has it); `histApprox_abs_sub_le_aux`
  (`|a - b| ≤ |a| + |b|`: `abs_sub_le` with `sub_zero`, `zero_sub`, `abs_neg`, then `abs_sub`, then the source's
  `simpa` on `norm_sub_le`); `histApprox_integrableOn_const_aux` (the source's `integrableOn_const (C := c) htop`, kept
  first, then without `(C := c)`, then `integrableOn_const_iff`, as `RegularPaving.CellIntegral` has them);
  `histApprox_integrableOn_abs_sub_aux` (the source's `Integrable.abs (Integrable.sub hg (integrableOn_const ..))`,
  kept first on the previous helper's term, then `Integrable.fun_sub`, then `Integrable.norm`). The source's
  `integrableOn_const (C := ..) htop` terms (`hI`, `hsub`, `hadd`, `heq`, `hint`) and its `hsub` and `hint` integrability
  terms are now these two helpers' terms, with the source's statements.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `histOp_apply_of_mem` and `histOp_apply_of_forall_notMem` (the source's `unfold` against a `show` of the unfolded
  goal, which reads `histOp`, `histo` and `cellAvg` through their exposed definitions; each `simp` closing against the
  indicator helpers, and against `Finset.sum_eq_zero` of the off-set helper); `abs_sub_cellAvg_le` (`hI`: the source's
  `rw` against the same without `measureReal_def`, closed by `all_goals rfl`; `hb`'s per-point step: the source's
  `rw [Real.norm_eq_abs]` against the definitional `‖r‖ = |r|` on `ℝ`; `hrw`: the source's `rw` with `cellAvg` against
  a `show` of the unfolded `cellAvg` with `sub_div`, `mul_comm`, `mul_div_assoc`, `div_self`, `mul_one`);
  `setIntegral_abs_sub_cellAvg_le_two` (the null branch: the source's `simp` against `rw` by
  `Measure.restrict_zero_set`, `integral_zero_measure`, `mul_zero` with `all_goals exact le_refl _`; `habs`, the
  source's `abs_integral_le_integral_abs` step now a `have`: against `norm_integral_le_integral_norm` with its type given,
  `‖r‖ = |r|` on `ℝ` by definition; `hc`: the source's `rw` with `cellAvg` against a `show` of the unfolded `cellAvg`
  with `histApprox_div_mul_cancel_aux`; `hadd`: `Integrable.abs` against `Integrable.norm`; `hle`: the source's
  `setIntegral_mono` with its `simpa` against `integral_mono` with `histApprox_abs_sub_le_aux`; `heq`: the source's
  `rw` ending in `mul_comm` against the same without `measureReal_def` and `mul_comm`, closed by `congrArg` of
  `mul_comm`; the closing `linarith` against `two_mul`, `le_trans` and `add_le_add`); and `integral_abs_sub_histOp_le`
  (`hmU`: `MeasurableSet.compl` against `MeasurableSpace.measurableSet_compl`; `hpt`'s three `simp` closings against
  the indicator and complement helpers: a `rw` with `add_zero`, an `exact`, and a `Finset.sum_eq_zero` `have` with a
  `rw` by `zero_add`; `hint`, now a tactic block on the helper's term: `IntegrableOn.integrable_indicator` against
  `integrable_indicator_iff`; `hE`: `Integrable.abs` against `Integrable.norm`; `hsplit`: the source's `simp_rw [hpt]`
  against `rw` by a `have` of `funext hpt`, the rest of the step the source's in both; `hG`'s null branch: the source's `simp` against `rw` by `Measure.restrict_zero_set`,
  `integral_zero_measure` and `hk0` closed by `le_of_eq (mul_zero δ).symm`, and against the same with
  `ENNReal.toReal_zero`; `hG`'s per-point step: `abs_abs` against `abs_of_nonneg (abs_nonneg _)`).
- No bound variable is renamed and no named argument is dropped. The `#print axioms` lines follow `end`, one per
  Statements theorem, fully qualified, in the Statements' order (the source printed them inside its namespace).
- Every other step is the source's own proof, unchanged. The source compiled at Lean and Mathlib v4.36.0 with the
  finsetSum rename as its only change in the JRSSB measurement run p9, so every name the source relies on stands at the pin; `norm_setIntegral_le_of_norm_le_const` and
  `abs_integral_le_integral_abs` are also `#check`ed by the recorded v4.36 search
  `provedog/release/search/ClassifyDecisionVCHistogramApprox.lean`. The source's names that no green release module
  uses (`norm_setIntegral_le_of_norm_le_const`, `setIntegral_mono`, `Measure.restrict_zero_set`,
  `integral_zero_measure`, `norm_sub_le`, `abs_abs`) are confirmed by the source alone. The names the port adds are used
  by green release modules, except `Set.disjoint_iff`, `Set.mem_compl`, `Set.notMem_compl_iff`, `zero_sub`, `abs_sub`,
  `Integrable.fun_sub`, `Integrable.norm`, `norm_integral_le_integral_norm`, `ENNReal.toReal_zero` and
  `MeasurableSpace.measurableSet_compl`, read under the v4.32 Mathlib (81a5d257) only, which stand only as later `first`
  alternatives.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramApprox

open MeasureTheory Finset Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.HistogramOp

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-! ### Helpers (private to this proof module) -/

/-- On a point of `s`, an indicator is its function. -/
private theorem histApprox_indicator_mem_aux {α : Type*} {s : Set α} {y : α} (h : y ∈ s) (f : α → ℝ) :
    s.indicator f y = f y := by
  first
  | exact Set.indicator_of_mem h _
  | exact Set.indicator_of_mem h
  | exact if_pos h

/-- Off `s`, an indicator is `0`. -/
private theorem histApprox_indicator_notMem_aux {α : Type*} {s : Set α} {y : α} (h : y ∉ s) (f : α → ℝ) :
    s.indicator f y = 0 := by
  first
  | exact Set.indicator_of_notMem h _
  | exact Set.indicator_of_notMem h
  | exact if_neg h

/-- On pairwise disjoint cells, a point of the cell `k0` lies in no other cell (the source's inline step of
`histOp_apply_of_mem` and `integral_abs_sub_histOp_le`). -/
private theorem histApprox_notMem_of_disjoint_aux {α : Type*} {m : ℕ} {A : Fin m → Set α}
    (hdisj : Pairwise (Disjoint on A)) {k k0 : Fin m} (hne : k ≠ k0) {y : α} (hk0 : y ∈ A k0) : y ∉ A k := by
  first
  | exact fun h => Set.disjoint_left.mp (hdisj hne) h hk0
  | exact fun h => Set.disjoint_iff.mp (hdisj hne) ⟨h, hk0⟩

/-- A point of some cell is not in the complement of the cells' union. -/
private theorem histApprox_notMem_compl_aux {α : Type*} {m : ℕ} {A : Fin m → Set α} {y : α}
    (h : ∃ k, y ∈ A k) : y ∉ (⋃ k, A k)ᶜ := by
  first
  | exact fun hc => (Set.mem_compl_iff _ _).1 hc (Set.mem_iUnion.2 h)
  | exact Set.notMem_compl_iff.2 (Set.mem_iUnion.2 h)
  | exact fun hc => hc (Set.mem_iUnion.2 h)

/-- A point of no cell is in the complement of the cells' union. -/
private theorem histApprox_mem_compl_aux {α : Type*} {m : ℕ} {A : Fin m → Set α} {y : α}
    (h : ∀ k, y ∉ A k) : y ∈ (⋃ k, A k)ᶜ := by
  first
  | exact (Set.mem_compl_iff _ _).2 (fun hc => (Set.mem_iUnion.1 hc).elim (fun k hk => h k hk))
  | exact Set.mem_compl (fun hc => (Set.mem_iUnion.1 hc).elim (fun k hk => h k hk))
  | exact fun hc => (Set.mem_iUnion.1 hc).elim (fun k hk => h k hk)

/-- `a / t * t = a` for `t ≠ 0`. -/
private theorem histApprox_div_mul_cancel_aux (a : ℝ) {t : ℝ} (ht : t ≠ 0) : a / t * t = a := by
  first
  | exact div_mul_cancel₀ a ht
  | (rw [div_eq_mul_inv, mul_assoc, mul_comm t⁻¹ t, mul_inv_cancel₀ ht, mul_one])

/-- `|a - b| ≤ |a| + |b|` (the triangle step of `setIntegral_abs_sub_cellAvg_le_two`). -/
private theorem histApprox_abs_sub_le_aux (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  first
  | (have h := abs_sub_le a 0 b
     rw [sub_zero, zero_sub, abs_neg] at h
     exact h)
  | exact abs_sub a b
  | (simpa [Real.norm_eq_abs] using norm_sub_le a b)

/-- A constant is integrable on a set of finite measure (the source's `integrableOn_const (C := c) htop`). -/
private theorem histApprox_integrableOn_const_aux {A : Set X} (htop : ν A ≠ ∞) (c : ℝ) :
    IntegrableOn (fun _ => c) A ν := by
  first
  | exact integrableOn_const (C := c) htop
  | exact integrableOn_const htop
  | exact (integrableOn_const_iff (C := c)).2 (Or.inr (lt_top_iff_ne_top.2 htop))

/-- `|g - c|` is integrable on a set of finite measure on which `g` is (the source's
`Integrable.abs (Integrable.sub hg (integrableOn_const (C := c) htop))`). -/
private theorem histApprox_integrableOn_abs_sub_aux {A : Set X} (htop : ν A ≠ ∞) {g : X → ℝ}
    (hg : IntegrableOn g A ν) (c : ℝ) : IntegrableOn (fun y => |g y - c|) A ν := by
  have hc : IntegrableOn (fun _ => c) A ν := histApprox_integrableOn_const_aux ν htop c
  first
  | exact Integrable.abs (Integrable.sub hg hc)
  | exact Integrable.abs (Integrable.fun_sub hg hc)
  | exact Integrable.norm (Integrable.sub hg hc)

/-! ### The histogram operator on and off the cells -/

lemma histOp_apply_of_mem {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (g : X → ℝ)
    {y : X} {k0 : Fin m} (hk0 : y ∈ A k0) : histOp ν A g y = cellAvg ν (A k0) g := by
  first
  | unfold histOp ProveDog.DecisionTheory.VC.HistogramDev.histo cellAvg
  | show ∑ k, (A k).indicator (fun _ => (∫ y in A k, g y ∂ν) / (ν (A k)).toReal) y
        = (∫ y in A k0, g y ∂ν) / (ν (A k0)).toReal
  rw [Finset.sum_eq_single k0]
  · first
    | (simp [Set.indicator_apply, hk0]; done)
    | exact histApprox_indicator_mem_aux hk0 _
  · intro k _ hne
    have hyk : y ∉ A k := histApprox_notMem_of_disjoint_aux hdisj hne hk0
    first
    | (simp [Set.indicator_apply, hyk]; done)
    | exact histApprox_indicator_notMem_aux hyk _
  · intro h
    exact absurd (mem_univ k0) h

lemma histOp_apply_of_forall_notMem {m : ℕ} (A : Fin m → Set X) (g : X → ℝ) {y : X} (hy : ∀ k, y ∉ A k) :
    histOp ν A g y = 0 := by
  first
  | unfold histOp ProveDog.DecisionTheory.VC.HistogramDev.histo
  | show ∑ k, (A k).indicator (fun _ => (∫ y in A k, g y ∂ν) / (ν (A k)).toReal) y = 0
  first
  | (simp [Set.indicator_apply, hy]; done)
  | exact Finset.sum_eq_zero (fun k _ => histApprox_indicator_notMem_aux (hy k) _)

/-! ### One cell: the oscillation bound and the factor two -/

/-- **(12)-(14), pointwise.** If `g` oscillates by at most `δ` on `A`, then `|g - avg_A g| ≤ δ` on `A`. -/
lemma abs_sub_cellAvg_le {A : Set X} (htop : ν A ≠ ∞) (h0 : ν A ≠ 0) {g : X → ℝ} (hg : IntegrableOn g A ν)
    {δ : ℝ} (hosc : ∀ y ∈ A, ∀ z ∈ A, |g y - g z| ≤ δ) {y : X} (hy : y ∈ A) :
    |g y - cellAvg ν A g| ≤ δ := by
  have hpos : 0 < (ν A).toReal := ENNReal.toReal_pos h0 htop
  have hne : (ν A).toReal ≠ 0 := hpos.ne'
  have hlt : ν A < ∞ := lt_top_iff_ne_top.mpr htop
  have hI : ∫ z in A, (g y - g z) ∂ν = (ν A).toReal * g y - ∫ z in A, g z ∂ν := by
    first
    | (rw [integral_sub (histApprox_integrableOn_const_aux ν htop (g y)) hg, setIntegral_const, smul_eq_mul,
         measureReal_def]; done)
    | (rw [integral_sub (histApprox_integrableOn_const_aux ν htop (g y)) hg, setIntegral_const, smul_eq_mul]
       all_goals rfl)
  have hb : ‖∫ z in A, (g y - g z) ∂ν‖ ≤ δ * ν.real A :=
    norm_setIntegral_le_of_norm_le_const hlt (fun z hz => by
      first
      | (rw [Real.norm_eq_abs]
         exact hosc y hy z hz)
      | exact hosc y hy z hz)
  rw [Real.norm_eq_abs, measureReal_def] at hb
  have hrw : g y - cellAvg ν A g = (∫ z in A, (g y - g z) ∂ν) / (ν A).toReal := by
    first
    | (rw [hI, cellAvg, sub_div, mul_div_cancel_left₀ _ hne]; done)
    | (show g y - (∫ z in A, g z ∂ν) / (ν A).toReal = (∫ z in A, (g y - g z) ∂ν) / (ν A).toReal
       rw [hI, sub_div, mul_comm (ν A).toReal (g y), mul_div_assoc, div_self hne, mul_one])
  rw [hrw, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact hb

/-- **(15).** On any cell, `∫_A |g - avg_A g| ≤ 2 ∫_A |g|`. -/
lemma setIntegral_abs_sub_cellAvg_le_two {A : Set X} (htop : ν A ≠ ∞) {g : X → ℝ}
    (hg : IntegrableOn g A ν) :
    ∫ y in A, |g y - cellAvg ν A g| ∂ν ≤ 2 * ∫ y in A, |g y| ∂ν := by
  by_cases h0 : ν A = 0
  · first
    | (simp [Measure.restrict_zero_set h0]; done)
    | (rw [Measure.restrict_zero_set h0, integral_zero_measure, integral_zero_measure, mul_zero]
       all_goals exact le_refl _)
  have hpos : 0 < (ν A).toReal := ENNReal.toReal_pos h0 htop
  have habs : |∫ y in A, g y ∂ν| ≤ ∫ y in A, |g y| ∂ν := by
    first
    | exact abs_integral_le_integral_abs
    | exact (norm_integral_le_integral_norm g : ‖∫ y in A, g y ∂ν‖ ≤ ∫ y in A, ‖g y‖ ∂ν)
  have hc : |cellAvg ν A g| * (ν A).toReal ≤ ∫ y in A, |g y| ∂ν := by
    first
    | (rw [cellAvg, abs_div, abs_of_pos hpos, div_mul_eq_mul_div, mul_div_assoc, div_self hpos.ne', mul_one]
       exact habs)
    | (show |(∫ y in A, g y ∂ν) / (ν A).toReal| * (ν A).toReal ≤ ∫ y in A, |g y| ∂ν
       rw [abs_div, abs_of_pos hpos, histApprox_div_mul_cancel_aux _ hpos.ne']
       exact habs)
  have hsub : IntegrableOn (fun y => |g y - cellAvg ν A g|) A ν :=
    histApprox_integrableOn_abs_sub_aux ν htop hg (cellAvg ν A g)
  have hconst : IntegrableOn (fun _ => |cellAvg ν A g|) A ν :=
    histApprox_integrableOn_const_aux ν htop |cellAvg ν A g|
  have hadd : IntegrableOn (fun y => |g y| + |cellAvg ν A g|) A ν := by
    first
    | exact Integrable.add (Integrable.abs hg) hconst
    | exact Integrable.add (Integrable.norm hg) hconst
  have hle : ∫ y in A, |g y - cellAvg ν A g| ∂ν ≤ ∫ y in A, (|g y| + |cellAvg ν A g|) ∂ν := by
    first
    | exact setIntegral_mono hsub hadd (fun y => by
        simpa [Real.norm_eq_abs] using norm_sub_le (g y) (cellAvg ν A g))
    | exact integral_mono hsub hadd (fun y => histApprox_abs_sub_le_aux (g y) (cellAvg ν A g))
  have heq : ∫ y in A, (|g y| + |cellAvg ν A g|) ∂ν
      = ∫ y in A, |g y| ∂ν + |cellAvg ν A g| * (ν A).toReal := by
    first
    | (rw [integral_add (Integrable.abs hg) hconst, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
       done)
    | (rw [integral_add (Integrable.abs hg) hconst, setIntegral_const, smul_eq_mul]
       exact congrArg (fun r => ∫ y in A, |g y| ∂ν + r) (mul_comm _ _))
  first
  | linarith
  | (rw [heq] at hle
     rw [two_mul]
     exact le_trans hle (add_le_add (le_refl _) hc))

/-! ### The approximation error -/

/-- **The approximation error of the histogram operator** (Lugosi and Nobel 1996, eq. (11)-(15)). -/
theorem integral_abs_sub_histOp_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A))
    {g : X → ℝ} (hg : Integrable g ν) (G : Finset (Fin m)) {δ : ℝ}
    (hosc : ∀ k ∈ G, ∀ y ∈ A k, ∀ z ∈ A k, |g y - g z| ≤ δ) :
    ∫ y, |g y - histOp ν A g y| ∂ν
      ≤ δ * ∑ k ∈ G, (ν (A k)).toReal + 2 * ∑ k ∈ Gᶜ, ∫ y in A k, |g y| ∂ν
        + ∫ y in (⋃ k, A k)ᶜ, |g y| ∂ν := by
  have hmU : MeasurableSet (⋃ k, A k)ᶜ := by
    first
    | exact (MeasurableSet.iUnion hm).compl
    | exact MeasurableSpace.measurableSet_compl _ _ (MeasurableSet.iUnion hm)
  -- the pointwise decomposition over the cells and the region they leave uncovered
  have hpt : ∀ y, |g y - histOp ν A g y|
      = ∑ k, (A k).indicator (fun y => |g y - cellAvg ν (A k) g|) y
        + (⋃ k, A k)ᶜ.indicator (fun y => |g y|) y := by
    intro y
    by_cases hy : ∃ k, y ∈ A k
    · obtain ⟨k0, hk0⟩ := hy
      have hyU : ∃ k, y ∈ A k := ⟨k0, hk0⟩
      rw [histOp_apply_of_mem ν A hdisj g hk0, Finset.sum_eq_single k0]
      · first
        | (simp [Set.indicator_apply, hk0, hyU]; done)
        | (rw [histApprox_indicator_mem_aux hk0,
             histApprox_indicator_notMem_aux (histApprox_notMem_compl_aux hyU), add_zero]
           done)
      · intro k _ hne
        have hyk : y ∉ A k := histApprox_notMem_of_disjoint_aux hdisj hne hk0
        first
        | (simp [Set.indicator_apply, hyk]; done)
        | exact histApprox_indicator_notMem_aux hyk _
      · intro h
        exact absurd (mem_univ k0) h
    · have hy : ∀ k, y ∉ A k := fun k hk => hy ⟨k, hk⟩
      rw [histOp_apply_of_forall_notMem ν A g hy, sub_zero]
      first
      | (simp [Set.indicator_apply, hy]; done)
      | (have h0 : ∑ k, (A k).indicator (fun y => |g y - cellAvg ν (A k) g|) y = 0 :=
           Finset.sum_eq_zero (fun k _ => histApprox_indicator_notMem_aux (hy k) _)
         rw [h0, zero_add, histApprox_indicator_mem_aux (histApprox_mem_compl_aux hy)]
         done)
  have hint : ∀ k, Integrable ((A k).indicator (fun y => |g y - cellAvg ν (A k) g|)) ν := by
    intro k
    have hk : IntegrableOn (fun y => |g y - cellAvg ν (A k) g|) (A k) ν :=
      histApprox_integrableOn_abs_sub_aux ν (htop k) hg.integrableOn (cellAvg ν (A k) g)
    first
    | exact IntegrableOn.integrable_indicator hk (hm k)
    | exact (integrable_indicator_iff (hm k)).2 hk
  have hS : Integrable (fun y => ∑ k, (A k).indicator (fun y => |g y - cellAvg ν (A k) g|) y) ν :=
    integrable_finsetSum _ (fun k _ => hint k)
  have hE : Integrable ((⋃ k, A k)ᶜ.indicator (fun y => |g y|)) ν := by
    first
    | exact hg.abs.indicator hmU
    | exact hg.norm.indicator hmU
  have hsplit : ∫ y, |g y - histOp ν A g y| ∂ν
      = ∑ k, ∫ y in A k, |g y - cellAvg ν (A k) g| ∂ν + ∫ y in (⋃ k, A k)ᶜ, |g y| ∂ν := by
    first
    | (simp_rw [hpt]
       rw [integral_add hS hE, integral_finsetSum _ (fun k _ => hint k), integral_indicator hmU]
       congr 1
       exact Finset.sum_congr rfl (fun k _ => integral_indicator (hm k)))
    | (have hfun : (fun y => |g y - histOp ν A g y|)
           = fun y => ∑ k, (A k).indicator (fun y => |g y - cellAvg ν (A k) g|) y
             + (⋃ k, A k)ᶜ.indicator (fun y => |g y|) y := funext hpt
       rw [hfun, integral_add hS hE, integral_finsetSum _ (fun k _ => hint k), integral_indicator hmU]
       congr 1
       exact Finset.sum_congr rfl (fun k _ => integral_indicator (hm k)))
  have hG : ∀ k ∈ G, ∫ y in A k, |g y - cellAvg ν (A k) g| ∂ν ≤ δ * (ν (A k)).toReal := by
    intro k hk
    by_cases hk0 : ν (A k) = 0
    · first
      | (simp [Measure.restrict_zero_set hk0, hk0]; done)
      | (rw [Measure.restrict_zero_set hk0, integral_zero_measure, hk0]
         exact le_of_eq (mul_zero δ).symm)
      | (rw [Measure.restrict_zero_set hk0, integral_zero_measure, hk0, ENNReal.toReal_zero, mul_zero]
         all_goals exact le_refl _)
    have h : ‖∫ y in A k, |g y - cellAvg ν (A k) g| ∂ν‖ ≤ δ * ν.real (A k) :=
      norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (htop k)) (fun y hy => by
        first
        | (rw [Real.norm_eq_abs, abs_abs]
           exact abs_sub_cellAvg_le ν (htop k) hk0 hg.integrableOn (hosc k hk) hy)
        | (rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
           exact abs_sub_cellAvg_le ν (htop k) hk0 hg.integrableOn (hosc k hk) hy))
    rw [Real.norm_eq_abs, measureReal_def] at h
    exact (le_abs_self _).trans h
  have hGc : ∀ k ∈ Gᶜ, ∫ y in A k, |g y - cellAvg ν (A k) g| ∂ν ≤ 2 * ∫ y in A k, |g y| ∂ν :=
    fun k _ => setIntegral_abs_sub_cellAvg_le_two ν (htop k) hg.integrableOn
  rw [hsplit, ← Finset.sum_add_sum_compl G, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (add_le_add (Finset.sum_le_sum hG) (Finset.sum_le_sum hGc)) le_rfl

end ProveDog.DecisionTheory.VC.HistogramApprox

#print axioms ProveDog.DecisionTheory.VC.HistogramApprox.histOp_apply_of_mem
#print axioms ProveDog.DecisionTheory.VC.HistogramApprox.histOp_apply_of_forall_notMem
#print axioms ProveDog.DecisionTheory.VC.HistogramApprox.abs_sub_cellAvg_le
#print axioms ProveDog.DecisionTheory.VC.HistogramApprox.setIntegral_abs_sub_cellAvg_le_two
#print axioms ProveDog.DecisionTheory.VC.HistogramApprox.integral_abs_sub_histOp_le
