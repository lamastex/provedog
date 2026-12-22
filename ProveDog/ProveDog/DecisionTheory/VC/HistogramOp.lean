/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramDev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Disjoint

/-!
# The histogram operator is an L1 contraction: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramOp (all three declarations are ours, and none is proposed
upstream; three layers: definitions, statements, proofs). Of the three layers, this is the proof layer. The one
definition, the histogram operator `histOp` (the cell averages of `g` on the cells `A`), lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramOp`,
which this module never imports. It imports the Defs layers of HistogramOp (for `histOp`) and HistogramDev (for the
histogram `histo`, the body of `histOp`), the proof module of HistogramDev (for its frozen theorem
`integral_abs_histo_sub_le`, cited by its full name, never re-proved), and exactly the Statements' Mathlib files; no
tactic file.

The proof is step T1-A of Lugosi and Nobel (1996), Theorem 1 (p.692). On disjoint measurable cells `A k` of finite
reference measure (null cells allowed), the L1 distance of the histograms `histOp ν A g` and `histOp ν A h` is at most
the sum over the cells of `|∫_{A k} g - ∫_{A k} h|` (`integral_abs_histo_sub_le`); each term is `|∫_{A k} (g - h)|`,
at most `∫_{A k} |g - h|`; their sum is the integral of `∑ k, 1_{A k} |g - h|`, which is at most `|g - h|` pointwise
because the cells are disjoint (`sum_indicator_le`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/HistogramOp.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
HistogramDev and the rest of the VC trunk) into the release's per-module namespace,
`ProveDog.DecisionTheory.VC.HistogramOp`, with the Statements' `open` and `variable` lines. Every hypothesis is the
statement's own; no statement's text changes; there is no private helper, no renamed bound variable and no dropped
named argument. Where a proof differs from the source's:
- `histOp` moved to the Defs layer, which this module imports and never redefines; `unfold histOp` reads it there.
  The source's two `#print axioms` lines (inside the namespace) become one per theorem after `end`, by full name.
- `histOp_contraction` cites the source's `integral_abs_histo_sub_le` (the shared namespace) by its release name,
  `ProveDog.DecisionTheory.VC.HistogramDev.integral_abs_histo_sub_le`, written in full (no `open` is added).
- The drift fix of the JRSSB port plan's sec 6: `integral_finset_sum` and `integrable_finset_sum` (the third and fourth
  `calc` steps of `histOp_contraction`) become `integral_finsetSum` and `integrable_finsetSum`, the names and forms
  the green release modules `ProveDog.Mathlib.Probability.Moments.SubGaussian` and
  `ProveDog.RegularPaving.CellIntegral` use.
- A tactic outside the imports is replaced: `push_neg at hy` (`sum_indicator_le`, the branch where no cell holds `y`)
  becomes `have hy : ∀ k, y ∉ A k := fun k hk => hy ⟨k, hk⟩`, the statement `push_neg` gives, under the same name
  (the old `hy` is shadowed), so the branch's closing `simpa` is the source's.
- `hyk` (`sum_indicator_le`) becomes a tactic block, `intro h` then the source's term, so that it carries a `first`;
  `hgh`, the first `calc` step's `rw` and the third step's inner `rw` (`histOp_contraction`) likewise carry one. The
  second `calc` step, the source's term `Finset.sum_le_sum (fun k _ => abs_integral_le_integral_abs)`, becomes
  `refine Finset.sum_le_sum (fun k _ => ?_)` followed by a `first` on the cell's bound.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `sum_indicator_le` (its two `simp` closings: against `le_of_eq` of `Set.indicator_of_mem` and against
  `Set.indicator_of_notMem`, each with and without its function argument; `hyk`'s `Set.disjoint_left` against
  `Set.disjoint_iff`; the closing `simpa` against `Finset.sum_eq_zero` of `Set.indicator_of_notMem`, with and without
  its function argument, then `rw` and `hf y`); and `histOp_contraction` (`hgh`: `(hg.sub hh).abs` against
  `Integrable.sub'` with `.abs` and against `Integrable.sub` with `.norm`; the first step: `integral_sub` on
  `Integrable.integrableOn` against `Integrable.restrict`; the second: `abs_integral_le_integral_abs` against
  `norm_integral_le_integral_norm` with its type given, `‖r‖ = |r|` on `ℝ` by definition; the third's inner step:
  `integral_indicator` against `integral_indicator₀` on `MeasurableSet.nullMeasurableSet`).
- Every other step is the source's own proof, unchanged. The source compiled at Lean and Mathlib v4.36.0 with the
  finsetSum rename as its only change in the JRSSB measurement run p9, so every name the source relies on stands at the pin. Of them, these are also used by green release
  proof modules: `integral_finsetSum`, `integrable_finsetSum` (SubGaussian, CellIntegral); `integral_mono`
  (SubGaussian, OracleDensity); `integral_sub`, `Integrable.indicator` (EmpiricalHoeffding); `Integrable.integrableOn`
  (CellIntegral); `Finset.sum_eq_single` (BirthDeathStationary); `Finset.sum_congr`, `Finset.sum_le_sum`,
  `Finset.mem_univ`, `abs_nonneg` and `Set.indicator_apply` (Inequality, SignCube, ScheffeFinite); and
  `Integrable.sub`, `Integrable.abs`, `abs_integral_le_integral_abs`, `integral_indicator` and `Set.disjoint_left` are
  alternatives of green `first`s (OracleDensity, CellIntegral). The names the port adds are used by green release
  modules (`le_of_eq`, `Finset.sum_eq_zero`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`,
  `MeasurableSet.nullMeasurableSet`), except `Set.disjoint_iff`, `Integrable.sub'`, `Integrable.norm`,
  `Integrable.restrict`, `norm_integral_le_integral_norm` and `integral_indicator₀`, read under the v4.32 Mathlib
  (81a5d257) only, which stand only as later `first` alternatives.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramOp

open MeasureTheory Finset Real Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- On disjoint cells, the sum over the cells of a nonnegative function's indicators is at most the function. -/
lemma sum_indicator_le {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (f : X → ℝ)
    (hf : ∀ y, 0 ≤ f y) (y : X) : ∑ k, (A k).indicator f y ≤ f y := by
  by_cases hy : ∃ k, y ∈ A k
  · obtain ⟨k0, hk0⟩ := hy
    rw [Finset.sum_eq_single k0]
    · first
      | (simp [Set.indicator_apply, hk0]; done)
      | exact le_of_eq (Set.indicator_of_mem hk0 f)
      | exact le_of_eq (Set.indicator_of_mem hk0)
    · intro k _ hne
      have hyk : y ∉ A k := by
        intro h
        first
        | exact Set.disjoint_left.mp (hdisj hne) h hk0
        | exact Set.disjoint_iff.mp (hdisj hne) ⟨h, hk0⟩
      first
      | (simp [Set.indicator_apply, hyk]; done)
      | exact Set.indicator_of_notMem hyk f
      | exact Set.indicator_of_notMem hyk
    · intro h
      exact absurd (mem_univ k0) h
  · have hy : ∀ k, y ∉ A k := fun k hk => hy ⟨k, hk⟩
    first
    | simpa [Set.indicator_apply, hy] using hf y
    | (have h0 : ∑ k, (A k).indicator f y = 0 :=
         Finset.sum_eq_zero (fun k _ => Set.indicator_of_notMem (hy k) f)
       rw [h0]
       exact hf y)
    | (have h0 : ∑ k, (A k).indicator f y = 0 :=
         Finset.sum_eq_zero (fun k _ => Set.indicator_of_notMem (hy k))
       rw [h0]
       exact hf y)

/-- **The histogram operator is an L1 contraction.** -/
theorem histOp_contraction {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A))
    {g h : X → ℝ} (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ y, |histOp ν A g y - histOp ν A h y| ∂ν ≤ ∫ y, |g y - h y| ∂ν := by
  unfold histOp
  refine (ProveDog.DecisionTheory.VC.HistogramDev.integral_abs_histo_sub_le ν A hm htop hdisj _ _).trans ?_
  have hgh : Integrable (fun y => |g y - h y|) ν := by
    first
    | exact (hg.sub hh).abs
    | exact (hg.sub' hh).abs
    | exact (hg.sub hh).norm
  calc ∑ k, |∫ y in A k, g y ∂ν - ∫ y in A k, h y ∂ν|
      = ∑ k, |∫ y in A k, (g y - h y) ∂ν| := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        first
        | (rw [integral_sub hg.integrableOn hh.integrableOn]; done)
        | (rw [integral_sub hg.restrict hh.restrict]; done)
    _ ≤ ∑ k, ∫ y in A k, |g y - h y| ∂ν := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        first
        | exact abs_integral_le_integral_abs
        | exact (norm_integral_le_integral_norm (fun y => g y - h y) :
            ‖∫ y in A k, (g y - h y) ∂ν‖ ≤ ∫ y in A k, ‖g y - h y‖ ∂ν)
    _ = ∫ y, ∑ k, (A k).indicator (fun y => |g y - h y|) y ∂ν := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          first
          | (rw [integral_indicator (hm k)]; done)
          | (rw [integral_indicator₀ (hm k).nullMeasurableSet]; done)
        · intro k _
          exact hgh.indicator (hm k)
    _ ≤ ∫ y, |g y - h y| ∂ν := by
        refine integral_mono (integrable_finsetSum _ (fun k _ => hgh.indicator (hm k))) hgh ?_
        intro y
        exact sum_indicator_le A hdisj (fun y => |g y - h y|) (fun y => abs_nonneg _) y

end ProveDog.DecisionTheory.VC.HistogramOp

#print axioms ProveDog.DecisionTheory.VC.HistogramOp.sum_indicator_le
#print axioms ProveDog.DecisionTheory.VC.HistogramOp.histOp_contraction
