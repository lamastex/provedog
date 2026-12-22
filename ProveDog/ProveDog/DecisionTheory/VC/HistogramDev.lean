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
public import ProveDog.ProveDog.DecisionTheory.VC.Summability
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
public import Mathlib.Order.Filter.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The estimation error of a histogram: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramDev (all ten declarations are ours, and no histogram PR is
proposed upstream; three layers: definitions, statements, proofs). Of the three layers, this is the proof layer. The
one definition, the histogram `histo` on the cells `A` with cell masses `c`, lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramDev`,
which this module never imports. It imports the Defs layers the Statements import (HistogramDev, GlivenkoCantelli,
LugosiNobel, EmpiricalHoeffding), the proof module of VC.Summability (for its frozen theorem
`lugosi_nobel_corollary1_ab`, cited, never re-proved), the Statements' Mathlib files, and two tactic files
(`field_simp`, `ring`).

Lugosi and Nobel (1996), Theorem 1 (p.692), the step on the estimation error of a histogram. On a partition with
cells `A k` of finite reference measure `ν (A k)`, the histogram with cell masses `c` is
`histo ν A c = ∑ k, c k / ν(A k) · 1_{A k}`. With `f_n` the histogram of the empirical cell masses `cnt (A k) / n`
and `f~_n` the histogram of the true cell masses `P (A k)`, the paper's step `∫ |f_n - f~_n| dν = ∑ k |μ_n(A k) - μ(A k)|`
is `histDev_eq_partDev` (cells of positive measure); `histDev_le_partDev` is its inequality form, which allows null
cells; with Corollary 1 under (a) and (b) (`lugosi_nobel_corollary1_ab`), `histDev_tendsto_zero_ab` gives the
estimation error, almost surely, uniformly over the `n`-th family.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/HistogramDev.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with the
rest of the VC trunk) into the release's own namespace, `ProveDog.DecisionTheory.VC.HistogramDev`. The source's
definition `histo` sits in the Defs layer, which this module imports and never redefines. The `variable` and `open`
lines are the Statements' own, so the names the proofs use from the closure are read in their release homes: `cnt`
(`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`), `partDev` and `cellTraces` (`ProveDog.DecisionTheory.VC.LugosiNobel`)
and `firstN` (`ProveDog.DecisionTheory.VC.GlivenkoCantelli`). The Statements do not open Summability, so its theorem is
cited by its frozen Statements name, fully qualified, `ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab`.
Every hypothesis is the statement's own; no statement's text changes; the theorems keep the source's order (which is
the Statements' order). Where a proof differs from the source's:
- `integral_finset_sum` (unknown at v4.36) becomes `integral_finsetSum` (`integral_abs_histo`), the form the release's
  green `RegularPaving.CellIntegral` uses.
- Five private helpers. `histDev_indicator_mem_aux` and `histDev_indicator_notMem_aux` (the indicator of a constant on
  and off its set: `Set.indicator_of_mem` / `Set.indicator_of_notMem` with the function argument, then without it, then
  `if_pos` / `if_neg` read through the definition); `histDev_notMem_of_disjoint_aux` (the source's inline
  `Set.disjoint_left.mp (hdisj hne) h hk0` step of `abs_histo`, kept first, `Set.disjoint_iff` second);
  `histDev_div_mul_cancel_aux` (`a / t * t = a`: `div_mul_cancel₀` first, then `div_eq_mul_inv`, `mul_assoc`,
  `mul_comm`, `mul_inv_cancel₀`, `mul_one`); `histDev_sub_div_aux` (the source's `hk` step of `histDev_le_partDev` and
  `histDev_eq_partDev`, `rw [sub_div, mul_div_cancel_left₀ _ hn'']`, kept first, then `sub_div` with `mul_comm`,
  `mul_div_assoc`, `div_self`, `mul_one`, then `field_simp`, then `field_simp` with `ring`); `hk` in those two theorems
  is now this helper's term, with the source's statement.
- Tactics outside the imports are replaced: `push_neg at hy` (`abs_histo`) becomes `hy' : ∀ k, y ∉ A k`, built by hand
  from `hy`, and the branch's `simp` reads `hy'`.
- `histo_sub`'s `by_cases hy : y ∈ A k <;> simp [...]` is split into its two branches, each a `first`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in: `histo_sub`
  (`rw [← Finset.sum_sub_distrib]` against `simp only` with it, as the green `VC.Inequality` has it; each branch's
  `simp [Set.indicator_apply, hy, sub_div]` against three rewrites by the indicator helpers with the `rfl` reading of
  `(c - c') k` and `sub_div`, or with `sub_zero`); `abs_histo` (the source's `rw [Finset.sum_eq_single k0]` with its
  three bullets against `Finset.sum_eq_single_of_mem` with the helpers, a `have` `hoff` stating its side condition;
  the null branch's `simp` against `Finset.sum_eq_zero` with the helper and `abs_zero`); `integral_abs_histo` (the
  source's `rw [integral_indicator_const _ (hm k), smul_eq_mul, mul_comm, measureReal_def]` against the same without
  `measureReal_def` closed by `rfl`, and against `integral_indicator` with `setIntegral_const`; the integrability side
  goal `(integrableOn_const (htop k)).integrable_indicator (hm k)` against `integrable_indicator_iff`, and against
  `integrableOn_const_iff` with `lt_top_iff_ne_top`, as `RegularPaving.CellIntegral` has them);
  `integral_abs_histo_sub` (`rw [Pi.sub_apply, ...]` against the `rfl` reading of `(c - c') k`; the closing
  `field_simp` against `histDev_div_mul_cancel_aux`); `abs_div_mul_le` (the source's `rcases ht.eq_or_lt` proof against
  `by_cases h0 : t = 0` with `lt_of_le_of_ne` and `histDev_div_mul_cancel_aux`, its `rw` followed by
  `all_goals exact le_refl _`); `histDev_le_partDev` and `histDev_eq_partDev` (`rw [Finset.sum_div]` against
  `div_eq_mul_inv`, `mul_comm` and `Finset.mul_sum`, the per-cell step then followed by
  `all_goals rw [div_eq_mul_inv, mul_comm]`, which acts only on that path); `histDev_tendsto_zero_ab` (the source's two
  `filter_upwards` against `Filter.Eventually.mono` with `Filter.Eventually.and`, the rest of the step unchanged).
- No bound variable is renamed and no named argument is dropped. The `#print axioms` lines follow `end`, one per
  Statements theorem, fully qualified, in the Statements' order (the source printed them inside its namespace, with
  `histDev_eq_partDev` fifth from the top).
- Every other step is the source's own proof, unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramDev

open MeasureTheory ProbabilityTheory Filter Finset Real Function Topology
open scoped ENNReal
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-! ### Helpers (private to this proof module) -/

/-- On a point of `s`, the indicator of a constant is the constant. -/
private theorem histDev_indicator_mem_aux {α : Type*} {s : Set α} {y : α} (h : y ∈ s) (b : ℝ) :
    s.indicator (fun _ => b) y = b := by
  first
  | exact Set.indicator_of_mem h _
  | exact Set.indicator_of_mem h
  | exact if_pos h

/-- Off `s`, the indicator of a constant is `0`. -/
private theorem histDev_indicator_notMem_aux {α : Type*} {s : Set α} {y : α} (h : y ∉ s) (b : ℝ) :
    s.indicator (fun _ => b) y = 0 := by
  first
  | exact Set.indicator_of_notMem h _
  | exact Set.indicator_of_notMem h
  | exact if_neg h

/-- On pairwise disjoint cells, a point of the cell `k0` lies in no other cell (the source's inline step of
`abs_histo`). -/
private theorem histDev_notMem_of_disjoint_aux {α : Type*} {m : ℕ} {A : Fin m → Set α}
    (hdisj : Pairwise (Disjoint on A)) {k k0 : Fin m} (hne : k ≠ k0) {y : α} (hk0 : y ∈ A k0) : y ∉ A k := by
  first
  | exact fun h => Set.disjoint_left.mp (hdisj hne) h hk0
  | exact fun h => Set.disjoint_iff.mp (hdisj hne) ⟨h, hk0⟩

/-- `a / t * t = a` for `t ≠ 0`. -/
private theorem histDev_div_mul_cancel_aux (a : ℝ) {t : ℝ} (ht : t ≠ 0) : a / t * t = a := by
  first
  | exact div_mul_cancel₀ a ht
  | (rw [div_eq_mul_inv, mul_assoc, mul_comm t⁻¹ t, mul_inv_cancel₀ ht, mul_one])

/-- `a / n - b = (a - n b) / n` for `n ≠ 0` (the source's `hk` step of `histDev_le_partDev` and
`histDev_eq_partDev`). -/
private theorem histDev_sub_div_aux (a b : ℝ) {n : ℝ} (hn : n ≠ 0) : a / n - b = (a - n * b) / n := by
  first
  | (rw [sub_div, mul_div_cancel_left₀ _ hn]; done)
  | (rw [sub_div, mul_comm n b, mul_div_assoc, div_self hn, mul_one]; done)
  | (field_simp; done)
  | (field_simp; ring)

/-! ### The L1 distance of two histograms -/

lemma histo_sub {m : ℕ} (A : Fin m → Set X) (c c' : Fin m → ℝ) (y : X) :
    histo ν A c y - histo ν A c' y = histo ν A (c - c') y := by
  unfold histo
  first
  | rw [← Finset.sum_sub_distrib]
  | simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hy : y ∈ A k
  · first
    | (simp [Set.indicator_apply, hy, sub_div]; done)
    | (rw [histDev_indicator_mem_aux hy, histDev_indicator_mem_aux hy, histDev_indicator_mem_aux hy,
         show (c - c') k = c k - c' k from rfl, sub_div])
  · first
    | (simp [Set.indicator_apply, hy, sub_div]; done)
    | (rw [histDev_indicator_notMem_aux hy, histDev_indicator_notMem_aux hy, histDev_indicator_notMem_aux hy,
         sub_zero])

/-- On disjoint cells, the absolute value of a histogram is the histogram of the absolute heights. -/
lemma abs_histo {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℝ) (y : X) :
    |histo ν A c y| = ∑ k, (A k).indicator (fun _ => |c k / (ν (A k)).toReal|) y := by
  unfold histo
  by_cases hy : ∃ k, y ∈ A k
  · obtain ⟨k0, hk0⟩ := hy
    have hz : ∀ g : Fin m → ℝ, ∑ k, (A k).indicator (fun _ => g k) y = g k0 := by
      intro g
      first
      | (rw [Finset.sum_eq_single k0]
         · simp [Set.indicator_apply, hk0]
         · intro k _ hne
           have hyk : y ∉ A k := fun h => Set.disjoint_left.mp (hdisj hne) h hk0
           simp [Set.indicator_apply, hyk]
         · intro h
           exact absurd (mem_univ k0) h)
      | (have hoff : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ≠ k0 →
             (A k).indicator (fun _ => g k) y = 0 := fun k _ hne =>
           histDev_indicator_notMem_aux (histDev_notMem_of_disjoint_aux hdisj hne hk0) (g k)
         rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0) hoff]
         exact histDev_indicator_mem_aux hk0 (g k0))
    rw [hz (fun k => c k / (ν (A k)).toReal), hz (fun k => |c k / (ν (A k)).toReal|)]
  · have hy' : ∀ k, y ∉ A k := fun k hk => hy ⟨k, hk⟩
    first
    | (simp [Set.indicator_apply, hy']; done)
    | (have hz : ∀ g : Fin m → ℝ, ∑ k, (A k).indicator (fun _ => g k) y = 0 := fun g =>
         Finset.sum_eq_zero (fun k _ => histDev_indicator_notMem_aux (hy' k) (g k))
       rw [hz (fun k => c k / (ν (A k)).toReal), hz (fun k => |c k / (ν (A k)).toReal|), abs_zero])

/-- The L1 norm of a histogram on disjoint measurable cells of finite measure. -/
lemma integral_abs_histo {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℝ) :
    ∫ y, |histo ν A c y| ∂ν = ∑ k, |c k / (ν (A k)).toReal| * (ν (A k)).toReal := by
  simp_rw [abs_histo ν A hdisj c]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    first
    | (rw [integral_indicator_const _ (hm k), smul_eq_mul, mul_comm, measureReal_def]; done)
    | (rw [integral_indicator_const _ (hm k), smul_eq_mul, mul_comm]
       all_goals rfl)
    | (rw [integral_indicator (hm k), setIntegral_const, smul_eq_mul, mul_comm]
       all_goals rfl)
  · intro k _
    first
    | exact (integrableOn_const (htop k)).integrable_indicator (hm k)
    | exact (integrable_indicator_iff (hm k)).2 (integrableOn_const (htop k))
    | exact ((integrableOn_const_iff (C := |c k / (ν (A k)).toReal|)).2
        (Or.inr (lt_top_iff_ne_top.2 (htop k)))).integrable_indicator (hm k)

/-- **The L1 distance of two histograms on the same partition** is the L1 distance of their cell masses, when every
cell has positive, finite measure (`integral_abs_histo_sub_le` below drops positivity, as an inequality). -/
lemma integral_abs_histo_sub {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (h0 : ∀ k, ν (A k) ≠ 0) (hdisj : Pairwise (Disjoint on A))
    (c c' : Fin m → ℝ) :
    ∫ y, |histo ν A c y - histo ν A c' y| ∂ν = ∑ k, |c k - c' k| := by
  simp_rw [histo_sub]
  rw [integral_abs_histo ν A hm htop hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hpos : 0 < (ν (A k)).toReal := ENNReal.toReal_pos (h0 k) (htop k)
  have hne : (ν (A k)).toReal ≠ 0 := hpos.ne'
  first
  | rw [Pi.sub_apply, abs_div, abs_of_pos hpos]
  | rw [show (c - c') k = c k - c' k from rfl, abs_div, abs_of_pos hpos]
  first
  | (field_simp; done)
  | exact histDev_div_mul_cancel_aux _ hne

/-- A height times its cell's measure is at most the cell's mass; equality unless the cell is null. -/
lemma abs_div_mul_le (a t : ℝ) (ht : 0 ≤ t) : |a / t| * t ≤ |a| := by
  first
  | (rcases ht.eq_or_lt with h | h
     · rw [← h, mul_zero]
       exact abs_nonneg a
     · rw [abs_div, abs_of_pos h, div_mul_cancel₀ _ h.ne'])
  | (by_cases h0 : t = 0
     · rw [h0, mul_zero]
       exact abs_nonneg a
     · have h : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
       rw [abs_div, abs_of_pos h, histDev_div_mul_cancel_aux |a| h0]
       all_goals exact le_refl _)

/-- **The L1 distance of two histograms without the positive-measure hypothesis.** A null cell carries no
histogram mass, so the distance is at most the L1 distance of the cell masses. -/
lemma integral_abs_histo_sub_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A)) (c c' : Fin m → ℝ) :
    ∫ y, |histo ν A c y - histo ν A c' y| ∂ν ≤ ∑ k, |c k - c' k| := by
  simp_rw [histo_sub]
  rw [integral_abs_histo ν A hm htop hdisj]
  exact Finset.sum_le_sum (fun k _ => abs_div_mul_le _ _ ENNReal.toReal_nonneg)

/-! ### The estimation error -/

/-- **The estimation error, null cells allowed**: the estimation error is at most the partition's deviation over
`n`, for cells of finite (possibly zero) measure. -/
theorem histDev_le_partDev (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i)) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
        - histo ν (pt i) (fun k => (P (pt i k)).toReal) y| ∂ν
      ≤ partDev P pt i x / n := by
  refine (integral_abs_histo_sub_le ν (pt i) hm htop hdisj _ _).trans (le_of_eq ?_)
  unfold partDev
  first
  | rw [Finset.sum_div]
  | rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn'' : (n : ℝ) ≠ 0 := hn'.ne'
  have hk : cnt (pt i k) x / n - (P (pt i k)).toReal
      = (cnt (pt i k) x - n * (P (pt i k)).toReal) / n := histDev_sub_div_aux _ _ hn''
  rw [hk, abs_div, abs_of_pos hn']
  all_goals rw [div_eq_mul_inv, mul_comm]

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
  rw [integral_abs_histo_sub ν (pt i) hm htop h0 hdisj]
  unfold partDev
  first
  | rw [Finset.sum_div]
  | rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn'' : (n : ℝ) ≠ 0 := hn'.ne'
  have hk : cnt (pt i k) x / n - (P (pt i k)).toReal
      = (cnt (pt i k) x - n * (P (pt i k)).toReal) / n := histDev_sub_div_aux _ _ hn''
  rw [hk, abs_div, abs_of_pos hn']
  all_goals rw [div_eq_mul_inv, mul_comm]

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
  first
  | (filter_upwards [ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab P μ pt hm hdisj D hD hD1
         ha hb hξ hind hlaw] with ω hω ε hε
     filter_upwards [hω ε hε, eventually_gt_atTop 0] with n hn hn0 i
     rw [histDev_eq_partDev ν P (pt n) i (hm n i) (htop n i) (h0 n i) (hdisj n i) hn0]
     have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
     rw [div_le_iff₀ hn', mul_comm]
     exact hn i)
  | (refine (ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab P μ pt hm hdisj D hD hD1
         ha hb hξ hind hlaw).mono (fun ω hω ε hε => ?_)
     refine ((hω ε hε).and (eventually_gt_atTop (0 : ℕ))).mono (fun n hn i => ?_)
     rw [histDev_eq_partDev ν P (pt n) i (hm n i) (htop n i) (h0 n i) (hdisj n i) hn.2]
     have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn.2
     rw [div_le_iff₀ hn', mul_comm]
     exact hn.1 i)

end ProveDog.DecisionTheory.VC.HistogramDev

#print axioms ProveDog.DecisionTheory.VC.HistogramDev.histo_sub
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.abs_histo
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.integral_abs_histo
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.integral_abs_histo_sub
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.abs_div_mul_le
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.integral_abs_histo_sub_le
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.histDev_le_partDev
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.histDev_eq_partDev
#print axioms ProveDog.DecisionTheory.VC.HistogramDev.histDev_tendsto_zero_ab
