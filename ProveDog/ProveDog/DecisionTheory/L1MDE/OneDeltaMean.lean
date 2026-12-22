/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDog.Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# Prop-OneDelta's expectation bound: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean.
Of the three layers (definitions, statements, proofs), this is the proof layer. The two definitions, `cpi` and `sdev`,
live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaMean`, and each theorem below is stated,
with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaMean`, which this module never imports. It imports the
Statements layer's own Defs layers (its own, for `cpi` and `sdev`; OneDeltaTail's, for `empDev`; OneDelta's, for
`yatClass` and `devOn`) and its six Mathlib files; EmpiricalHoeffding's Defs layer (for `cnt`) and proof module (for
its frozen theorem `integral_comp_eval`), OneDelta's proof module (for `le_devOn` and `card_yatClass_le`) and the
release's `ProveDog.Mathlib.Probability.Moments.SubGaussian` (for `integrable_finsetSup` and `integral_sup_le_sqrt`),
the five theorems cited by their full names, never re-proved; eleven narrow Mathlib files for the integral, `Finset`,
order, absolute-value, division and cast lemmas the proofs name; and six Mathlib tactic files,
`Mathlib.Tactic.Linarith`, `.Ring`, `.FieldSimp`, `.Positivity`, `.GCongr` and `.NormNum`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/OneDeltaMean.lean`
(namespace `IasCert.L1MDE.OneDeltaMean`), with `IasCert.L1MDE.OneDelta` and `IasCert.L1MDE.OneDeltaTail` read as the
release's `ProveDog.DecisionTheory.L1MDE.OneDelta` and `ProveDog.DecisionTheory.L1MDE.OneDeltaTail`,
`IasCert.L1MDE.SubgaussianMax` as Mathlib's `ProbabilityTheory` (the release's
`ProveDog.Mathlib.Probability.Moments.SubGaussian`), and `ProveDog.DecisionTheory.VC` (EmpiricalHoeffding's `cnt` and
`integral_comp_eval`) as `ProveDog.DecisionTheory.VC.EmpiricalHoeffding`. The seven theorems are in the namespace
`ProveDog.DecisionTheory.L1MDE.OneDeltaMean`, with the Statements' `open` and `variable` lines (`coe_cpi` before the
`variable` line). Every hypothesis is the statement's own; there is no private helper. Where a proof departs from the
source's:
- `cpi` and `sdev` moved to the Defs layer. The source's open of `ProveDog.DecisionTheory` becomes the Statements' open
  of EmpiricalHoeffding's namespace, through which the source's `VC.cnt` is `cnt`. The source's seven `#print axioms`
  lines (inside the namespace) become one per theorem after `end`, by full name.
- Cited by their full release names: `VC.integral_comp_eval` as
  `ProveDog.DecisionTheory.VC.EmpiricalHoeffding.integral_comp_eval` (qualified, since
  `MeasureTheory.integral_comp_eval` is open too); `SubgaussianMax.integrable_finsetSup` and
  `SubgaussianMax.integral_sup_le_sqrt` as `ProbabilityTheory.integrable_finsetSup` and
  `ProbabilityTheory.integral_sup_le_sqrt`; `OneDelta.le_devOn` and `OneDelta.card_yatClass_le` as
  `ProveDog.DecisionTheory.L1MDE.OneDelta.le_devOn` and `.card_yatClass_le`.
- `integral_devOn_le`: the pointwise step `hpt` states its per-set bound as a `have` (`hA_le`) before the
  `Finset.sup'_le` step, and the source's `hab` moves into the first alternative of that bound's closing `first`; each
  `calc` step is a tactic block; the `Real.sq_sqrt` side condition gets its type, `(0 : ℝ) ≤ 2 * (m : ℝ)`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (a multi-tactic
  alternative ends in `done` where a later tactic could leave goals), in: `coe_cpi` (the source's four alternatives,
  each now closed by `done`, against `simp only` with the sum lemmas, then `push_cast` and `ring`);
  `hasSubgaussianMGF_sum_pi`'s last step (the source's term against the same term with `c` and `s` given);
  `integral_devOn_le`'s `hmem` and `hY` (`Finset.mem_product` against `simp` and `simpa`; `hY` states its membership
  step as a `have`, `hi1`), `hcard` (`Fintype.card_bool` against `simp`, twice), `hc` (the source's two against `h`
  itself, `NNReal.coe_pos` being `Iff.rfl`), `hpt` (`Finset.le_sup'` against `Finset.le_sup'_iff`, twice; `key` as in
  the green OneDeltaTail, `field_simp; ring` and `field_simp` against `div_eq_iff` with `ring`; the source's `abs_mul`
  and `abs_of_pos` then `le_div_iff₀` against `le_div_iff₀` on each side with `linarith` and `abs_le`; `Finset.sup'_le`
  against `Finset.sup'_le_iff`), `hL0` (`exact_mod_cast hD.card_pos` against `omega` then the cast), the `calc`'s
  first step (`integral_mono_of_nonneg` against a case split on integrability, by `integral_mono`, or by
  `integral_undef` and `integral_nonneg`), its second (`integral_div _ _` against `rw [integral_div]`), its third and
  `expect_le`'s last step (`div_le_div_of_nonneg_right` against the source's two `gcongr` forms, the first now closed by
  `done`), and the equation `e` (`div_mul_eq_mul_div` and `div_eq_iff` with `ring` against a `calc` by `ring`,
  `div_eq_iff` and a rewrite); `expect_le`'s `hD` (the source's term, then the same after `unfold`, against it after
  `unfold` with `simp` for the product membership).
- Names confirmed only at the v4.32 Mathlib (no green release module uses them), each only in a `first` alternative
  with another after it that names none of them: `abs_mul`, `div_le_div_of_nonneg_right`, `div_mul_eq_mul_div`,
  `integral_mono_of_nonneg`, `Fintype.card_bool`, `NNReal.coe_pos`, `Finset.le_sup'_iff`, `Finset.sup'_le_iff`,
  `Finset.mem_product` (the green OneDelta names the last three only in later alternatives of its own `first`s); and,
  in the last alternative of the `calc`'s first step only, `integral_undef` and `integral_nonneg`.
  `HasSubgaussianMGF.sum_of_iIndepFun` (no green release module uses it) is confirmed at the v4.36 pin by the recorded
  search of 4.1a's L1MDE.OneDeltaMean row (its `#check`); its two alternatives both name it. Every other outside name
  is used by a green release module: `iIndepFun_pi`, `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`,
  `add_sub_cancel_left`, `nnnorm_one`, `measurable_pi_apply`, `ae_of_all`, `Set.indicator_of_mem`,
  `Set.indicator_of_notMem`, `Measurable.indicator`, `measurable_one`, `integral_indicator_one`,
  `Integrable.indicator`, `integrable_const`, `integral_sub`, `integral_const`, `Measure.real`, `measure_univ`,
  `Measurable.sub`, `measurable_const`, `Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`,
  `Fintype.card_fin`, `nsmul_eq_mul` (EmpiricalHoeffding); `HasSubgaussianMGF.integrable`, `Integrable.div_const`,
  `integral_div`, `integral_mono`, `Finset.Nonempty.card_pos`, `div_pos`, `mul_pos`, `two_pos`, `mul_nonneg`,
  `div_nonneg`, `le_div_iff₀`, `div_eq_iff`, `Nat.cast_pos`, `Real.log_le_log`, `Real.sq_sqrt`, `Real.sqrt_sq` (the
  release's SubGaussian); `Finset.le_sup'`, `Finset.sup'_le`, `Finset.mem_univ`, `Real.sqrt_le_sqrt`,
  `Real.sqrt_nonneg`, `div_le_iff₀` (Aspect); `Finset.card_product` (OneDelta); `Finset.mem_image` (Depth, Trace);
  `abs_le`, `abs_of_pos`, `Real.log_nonneg` (CertifiedSearch); `abs_nonneg` (ScheffeFinite);
  `mul_pow` (SignCube); and the tactics `push_cast`, `norm_num`, `exact_mod_cast`, `field_simp`, `ring`, `linarith`,
  `positivity` and `gcongr`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaMean

open MeasureTheory ProbabilityTheory
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding
open scoped NNReal

/-- The sub-Gaussian parameter of `m` independent variables with parameter `1/4` each is `m / 4`. -/
lemma coe_cpi (m : ℕ) : (cpi m : ℝ) = m / 4 := by
  unfold cpi
  first
  | (push_cast; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring; done)
  | (push_cast; simp; ring; done)
  | (simp; ring; done)
  | (simp; done)
  | (simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     push_cast
     ring
     done)

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- **An i.i.d. sum is sub-Gaussian.** If `g` is measurable with values in `[a, a + 1]` and mean zero under `P`, then
`F x = sum_j g (x j)` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sum_pi (g : X → ℝ) (hg : Measurable g) (a : ℝ) (hga : ∀ y, g y ∈ Set.Icc a (a + 1))
    (h0 : ∫ y, g y ∂P = 0) (m : ℕ) (F : (Fin m → X) → ℝ) (hF : ∀ x, F x = ∑ j, g (x j)) :
    HasSubgaussianMGF F (cpi m) (Measure.pi fun _ : Fin m => P) := by
  have hind : iIndepFun (fun (j : Fin m) (x : Fin m → X) => g (x j)) (Measure.pi fun _ : Fin m => P) :=
    iIndepFun_pi (μ := fun _ : Fin m => P) (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hc : ((‖(a + 1) - a‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    rw [add_sub_cancel_left, nnnorm_one]
    norm_num
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (fun x : Fin m → X => g (x j)) (1 / 4) (Measure.pi fun _ : Fin m => P) := by
    intro j _
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := Measure.pi fun _ : Fin m => P) (X := fun x : Fin m → X => g (x j)) (a := a) (b := a + 1)
      (hg.comp (measurable_pi_apply j)).aemeasurable (ae_of_all _ fun x => hga (x j))
      (by rw [ProveDog.DecisionTheory.VC.EmpiricalHoeffding.integral_comp_eval P g hg m j, h0])
    rwa [hc] at h
  have hFeq : F = fun x => ∑ j, g (x j) := funext hF
  rw [hFeq]
  first
  | exact HasSubgaussianMGF.sum_of_iIndepFun hind hsub
  | exact HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ => (1 / 4 : ℝ≥0)) (s := Finset.univ) hind hsub

/-- The centred count `cnt C x - m P(C)` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_cnt_sub {C : Set X} (hC : MeasurableSet C) (m : ℕ) :
    HasSubgaussianMGF (fun x : Fin m → X => cnt C x - m * (P C).toReal) (cpi m)
      (Measure.pi fun _ : Fin m => P) := by
  have hind1 : ∀ y, C.indicator (1 : X → ℝ) y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y
    by_cases hy : y ∈ C
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  have hm1 : Measurable (C.indicator (1 : X → ℝ)) := measurable_one.indicator hC
  have hint : ∫ y, C.indicator (1 : X → ℝ) y ∂P = (P C).toReal := by
    rw [integral_indicator_one hC]
    rfl
  have hint1 : Integrable (C.indicator (1 : X → ℝ)) P := (integrable_const (1 : ℝ)).indicator hC
  have hga : ∀ y, C.indicator (1 : X → ℝ) y - (P C).toReal ∈ Set.Icc (-(P C).toReal) (-(P C).toReal + 1) := by
    intro y
    have := hind1 y
    simp only [Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have h0 : ∫ y, (C.indicator (1 : X → ℝ) y - (P C).toReal) ∂P = 0 := by
    rw [integral_sub hint1 (integrable_const _), hint, integral_const]
    simp [Measure.real, measure_univ]
  refine hasSubgaussianMGF_sum_pi P (fun y => C.indicator (1 : X → ℝ) y - (P C).toReal)
    (hm1.sub measurable_const) (-(P C).toReal) hga h0 m _ (fun x => ?_)
  simp only [cnt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The reversed centred count `m P(C) - cnt C x` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sub_cnt {C : Set X} (hC : MeasurableSet C) (m : ℕ) :
    HasSubgaussianMGF (fun x : Fin m → X => m * (P C).toReal - cnt C x) (cpi m)
      (Measure.pi fun _ : Fin m => P) := by
  have hind1 : ∀ y, C.indicator (1 : X → ℝ) y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y
    by_cases hy : y ∈ C
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  have hm1 : Measurable (C.indicator (1 : X → ℝ)) := measurable_one.indicator hC
  have hint : ∫ y, C.indicator (1 : X → ℝ) y ∂P = (P C).toReal := by
    rw [integral_indicator_one hC]
    rfl
  have hint1 : Integrable (C.indicator (1 : X → ℝ)) P := (integrable_const (1 : ℝ)).indicator hC
  have hga : ∀ y, (P C).toReal - C.indicator (1 : X → ℝ) y
      ∈ Set.Icc ((P C).toReal - 1) ((P C).toReal - 1 + 1) := by
    intro y
    have := hind1 y
    simp only [Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have h0 : ∫ y, ((P C).toReal - C.indicator (1 : X → ℝ) y) ∂P = 0 := by
    rw [integral_sub (integrable_const _) hint1, hint, integral_const]
    simp [Measure.real, measure_univ]
  refine hasSubgaussianMGF_sum_pi P (fun y => (P C).toReal - C.indicator (1 : X → ℝ) y)
    (measurable_const.sub hm1) ((P C).toReal - 1) hga h0 m _ (fun x => ?_)
  simp only [cnt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Each signed deviation `sdev P toSet m (A, b)` of a measurable set `toSet A` has a sub-Gaussian MGF with parameter
`cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sdev {α : Type*} (toSet : α → Set X) (m : ℕ) (i : α × Bool)
    (hA : MeasurableSet (toSet i.1)) :
    HasSubgaussianMGF (sdev P toSet m i) (cpi m) (Measure.pi fun _ : Fin m => P) := by
  obtain ⟨A, b⟩ := i
  cases b
  · exact hasSubgaussianMGF_sub_cnt P hA m
  · exact hasSubgaussianMGF_cnt_sub P hA m

/-- **The mean deviation over a finite class.** For a nonempty finite class `D` of measurable sets and `m > 0` i.i.d.
points from `P`, the mean of the largest deviation `max_{A ∈ D} |cnt A x / m - P(A)|` is at most
`sqrt(log(2 |D|) / (2 m))`. -/
theorem integral_devOn_le {α : Type*} [DecidableEq α] (toSet : α → Set X) (D : Finset α) (hD : D.Nonempty)
    (hmeas : ∀ A ∈ D, MeasurableSet (toSet A)) {m : ℕ} (hm : 0 < m) :
    ∫ x, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D ∂(Measure.pi fun _ : Fin m => P)
      ≤ Real.sqrt (Real.log (2 * D.card) / (2 * m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
  obtain ⟨s, hs_def⟩ : ∃ s : Finset (α × Bool), s = D ×ˢ (Finset.univ : Finset Bool) := ⟨_, rfl⟩
  have hmem : ∀ A ∈ D, ∀ b : Bool, (A, b) ∈ s := by
    intro A hA b
    rw [hs_def]
    first
    | exact Finset.mem_product.mpr ⟨hA, Finset.mem_univ b⟩
    | (simp [hA]; done)
  have hs : s.Nonempty := by
    obtain ⟨A0, hA0⟩ := hD
    exact ⟨(A0, true), hmem A0 hA0 true⟩
  have hcard : s.card = D.card * 2 := by
    first
    | (rw [hs_def, Finset.card_product, Finset.card_univ, Fintype.card_bool]; done)
    | (rw [hs_def, Finset.card_product]
       simp
       done)
    | (simp [hs_def, Finset.card_product]; done)
  have hN : 2 ≤ s.card := by
    rw [hcard]
    have := hD.card_pos
    omega
  have hcardR : (s.card : ℝ) = 2 * D.card := by
    rw [hcard]
    push_cast
    ring
  have hY : ∀ i ∈ s, HasSubgaussianMGF (sdev P toSet m i) (cpi m) (Measure.pi fun _ : Fin m => P) := by
    intro i hi
    rw [hs_def] at hi
    have hi1 : i.1 ∈ D := by
      first
      | exact (Finset.mem_product.mp hi).1
      | simpa using hi
    exact hasSubgaussianMGF_sdev P toSet m i (hmeas i.1 hi1)
  have hc : 0 < cpi m := by
    have h : (0 : ℝ) < cpi m := by
      rw [coe_cpi]
      exact div_pos hm' (by norm_num)
    first
    | exact_mod_cast h
    | exact NNReal.coe_pos.mp h
    | exact h
  -- pointwise: the largest deviation is at most `1/m` times the largest signed deviation
  have hpt : ∀ x : Fin m → X, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D
      ≤ s.sup' hs (fun i => sdev P toSet m i x) / m := by
    intro x
    have hA_le : ∀ A ∈ D,
        OneDeltaTail.empDev P (toSet A) x ≤ s.sup' hs (fun i => sdev P toSet m i x) / m := by
      intro A hA
      have h1 : cnt (toSet A) x - m * (P (toSet A)).toReal ≤ s.sup' hs (fun i => sdev P toSet m i x) := by
        first
        | exact Finset.le_sup' (fun i => sdev P toSet m i x) (hmem A hA true)
        | exact (Finset.le_sup'_iff hs).2 ⟨(A, true), hmem A hA true, le_refl _⟩
      have h2 : m * (P (toSet A)).toReal - cnt (toSet A) x ≤ s.sup' hs (fun i => sdev P toSet m i x) := by
        first
        | exact Finset.le_sup' (fun i => sdev P toSet m i x) (hmem A hA false)
        | exact (Finset.le_sup'_iff hs).2 ⟨(A, false), hmem A hA false, le_refl _⟩
      have key : cnt (toSet A) x - m * (P (toSet A)).toReal
          = m * (cnt (toSet A) x / m - (P (toSet A)).toReal) := by
        first
        | (field_simp; ring; done)
        | (field_simp; done)
        | (have hq : cnt (toSet A) x = cnt (toSet A) x / m * m := (div_eq_iff hm0).mp rfl
           calc cnt (toSet A) x - m * (P (toSet A)).toReal
               = cnt (toSet A) x / m * m - m * (P (toSet A)).toReal := by rw [← hq]
             _ = m * (cnt (toSet A) x / m - (P (toSet A)).toReal) := by ring)
      show |cnt (toSet A) x / m - (P (toSet A)).toReal| ≤ s.sup' hs (fun i => sdev P toSet m i x) / m
      first
      | (have hab : |cnt (toSet A) x - m * (P (toSet A)).toReal| ≤ s.sup' hs (fun i => sdev P toSet m i x) :=
           abs_le.mpr ⟨by linarith, h1⟩
         rw [key, abs_mul, abs_of_pos hm'] at hab
         first
         | (rw [le_div_iff₀ hm', mul_comm]; exact hab)
         | (rw [le_div_iff₀ hm']; linarith))
      | (have hu : cnt (toSet A) x / m - (P (toSet A)).toReal ≤ s.sup' hs (fun i => sdev P toSet m i x) / m :=
           (le_div_iff₀ hm').mpr (by linarith [key, h1])
         have hl : -(cnt (toSet A) x / m - (P (toSet A)).toReal)
             ≤ s.sup' hs (fun i => sdev P toSet m i x) / m :=
           (le_div_iff₀ hm').mpr (by linarith [key, h2])
         exact abs_le.mpr ⟨by linarith, hu⟩)
    unfold OneDelta.devOn
    rw [dif_pos hD]
    first
    | exact Finset.sup'_le hD _ hA_le
    | exact (Finset.sup'_le_iff hD _).2 hA_le
  have hnn : ∀ x : Fin m → X, 0 ≤ OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D := by
    intro x
    obtain ⟨A0, hA0⟩ := hD
    have h0A : 0 ≤ OneDeltaTail.empDev P (toSet A0) x := abs_nonneg _
    exact h0A.trans
      (ProveDog.DecisionTheory.L1MDE.OneDelta.le_devOn (fun A => OneDeltaTail.empDev P (toSet A) x) hA0)
  have hint : Integrable (fun x : Fin m → X => s.sup' hs (fun i => sdev P toSet m i x))
      (Measure.pi fun _ : Fin m => P) :=
    ProbabilityTheory.integrable_finsetSup s hs (sdev P toSet m) (fun i hi => (hY i hi).integrable)
  have hE := ProbabilityTheory.integral_sup_le_sqrt s hs (sdev P toSet m) (cpi m) hY hc hN
  rw [hcardR, coe_cpi] at hE
  have hL0 : 0 ≤ Real.log (2 * D.card) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ D.card := by
      first
      | exact_mod_cast hD.card_pos
      | (have h1n : 1 ≤ D.card := by
           have := hD.card_pos
           omega
         exact_mod_cast h1n)
    linarith
  calc ∫ x, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D ∂(Measure.pi fun _ : Fin m => P)
      ≤ ∫ x, s.sup' hs (fun i => sdev P toSet m i x) / m ∂(Measure.pi fun _ : Fin m => P) := by
        first
        | exact integral_mono_of_nonneg (ae_of_all _ hnn) (hint.div_const _) (ae_of_all _ hpt)
        | (by_cases hfi : Integrable
              (fun x : Fin m → X => OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D)
              (Measure.pi fun _ : Fin m => P)
           · exact integral_mono hfi (hint.div_const _) hpt
           · rw [integral_undef hfi]
             exact integral_nonneg (fun x => (hnn x).trans (hpt x)))
    _ = (∫ x, s.sup' hs (fun i => sdev P toSet m i x) ∂(Measure.pi fun _ : Fin m => P)) / m := by
        first
        | exact integral_div _ _
        | rw [integral_div]
    _ ≤ Real.sqrt (2 * (m / 4) * Real.log (2 * D.card)) / m := by
        first
        | exact div_le_div_of_nonneg_right hE hm'.le
        | (gcongr ?_ / _; done)
        | (gcongr ?_ / _; exact hE)
    _ ≤ Real.sqrt (Real.log (2 * D.card) / (2 * m)) := by
        rw [div_le_iff₀ hm']
        calc Real.sqrt (2 * (m / 4) * Real.log (2 * D.card))
            ≤ Real.sqrt ((Real.sqrt (Real.log (2 * D.card) / (2 * m)) * m) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [mul_pow, Real.sq_sqrt (div_nonneg hL0 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)))]
              have e : Real.log (2 * D.card) / (2 * (m : ℝ)) * (m : ℝ) ^ 2
                  = 2 * ((m : ℝ) / 4) * Real.log (2 * D.card) := by
                first
                | (rw [div_mul_eq_mul_div, div_eq_iff (mul_pos two_pos hm').ne']
                   ring
                   done)
                | (have hq : Real.log (2 * D.card)
                       = Real.log (2 * D.card) / (2 * (m : ℝ)) * (2 * (m : ℝ)) :=
                     (div_eq_iff (mul_pos two_pos hm').ne').mp rfl
                   calc Real.log (2 * D.card) / (2 * (m : ℝ)) * (m : ℝ) ^ 2
                       = Real.log (2 * D.card) / (2 * (m : ℝ)) * (2 * (m : ℝ)) * ((m : ℝ) / 2) := by ring
                     _ = Real.log (2 * D.card) * ((m : ℝ) / 2) := by rw [← hq]
                     _ = 2 * ((m : ℝ) / 4) * Real.log (2 * D.card) := by ring)
              exact le_of_eq e.symm
          _ = Real.sqrt (Real.log (2 * D.card) / (2 * m)) * m :=
              Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hm'.le)

/-- **Prop-OneDelta's expectation bound.** Let `T` be a nonempty finite set of states whose Yatracos sets
`toSet (yat θ θ')` are measurable, and let `x` be `m > 0` i.i.d. points from `P`. The mean deviation of the empirical
measure from `P` over the Yatracos class of `T` is at most `sqrt(log(2 |T|^2) / (2 m))`. With `T` the backtrack path
`P` (fixed by the training points) and `m = phi n` validation points, this is `E Delta_P <= sqrt(log(2 |P|^2) /
(2 phi n))`. -/
theorem expect_le {S α : Type*} [DecidableEq α] (yat : S → S → α) (toSet : α → Set X) (T : Finset S)
    (hT : T.Nonempty) (hmeas : ∀ A ∈ OneDelta.yatClass yat T, MeasurableSet (toSet A)) {m : ℕ} (hm : 0 < m) :
    ∫ x, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) (OneDelta.yatClass yat T)
        ∂(Measure.pi fun _ : Fin m => P)
      ≤ Real.sqrt (Real.log (2 * T.card ^ 2) / (2 * m)) := by
  have hD : (OneDelta.yatClass yat T).Nonempty := by
    obtain ⟨t, ht⟩ := hT
    first
    | exact ⟨yat t t, Finset.mem_image.mpr ⟨(t, t), Finset.mem_product.mpr ⟨ht, ht⟩, rfl⟩⟩
    | (unfold OneDelta.yatClass
       exact ⟨yat t t, Finset.mem_image.mpr ⟨(t, t), Finset.mem_product.mpr ⟨ht, ht⟩, rfl⟩⟩)
    | (unfold OneDelta.yatClass
       exact ⟨yat t t, Finset.mem_image.mpr ⟨(t, t), by simp [ht], rfl⟩⟩)
  refine (integral_devOn_le P toSet _ hD hmeas hm).trans ?_
  have hcardle : ((OneDelta.yatClass yat T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    exact_mod_cast ProveDog.DecisionTheory.L1MDE.OneDelta.card_yatClass_le yat T
  have hpos : (0 : ℝ) < 2 * (OneDelta.yatClass yat T).card :=
    mul_pos two_pos (Nat.cast_pos.mpr hD.card_pos)
  have hlog : Real.log (2 * (OneDelta.yatClass yat T).card) ≤ Real.log (2 * T.card ^ 2) :=
    Real.log_le_log hpos (by linarith)
  apply Real.sqrt_le_sqrt
  first
  | exact div_le_div_of_nonneg_right hlog (by positivity)
  | (gcongr ?_ / _; done)
  | (gcongr ?_ / _; exact hlog)

end ProveDog.DecisionTheory.L1MDE.OneDeltaMean

#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.coe_cpi
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.hasSubgaussianMGF_sum_pi
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.hasSubgaussianMGF_cnt_sub
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.hasSubgaussianMGF_sub_cnt
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.hasSubgaussianMGF_sdev
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.integral_devOn_le
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaMean.expect_le
