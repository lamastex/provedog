/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Inequality
public import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.VC.SignCube
public import ProveDog.ProveDog.DecisionTheory.VC.Trace
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.Mathlib.MeasureTheory.Constructions.Pi
public import ProveDog.Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# The Vapnik-Chervonenkis inequality: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Inequality. The module is the VC inequality, Devroye, Gyorfi and Lugosi 1996, Theorem 12.5. Of the three layers
(definitions, statements, proofs), this is the proof layer. The definitions (`Pn`, `devEvent`, `ghostEvent`,
`signEvent`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.Inequality`, and each theorem below is
stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.Inequality`, which this module never imports. It imports the Defs
layers the Statements import, the proof modules of VC.SignCube, VC.Trace, VC.EmpiricalHoeffding and the GhostSwap
split (`ProveDog.Mathlib.MeasureTheory.Constructions.Pi`, `ProveDog.Mathlib.MeasureTheory.Measure.Prod`), for their
frozen theorems `card_exists_signSum_ge_le`, `mem_traceOf`, `traceOf_mem_traces`, `card_traces_le_shatterCoeff`,
`card_traces_le_sum_choose`, `measure_abs_cnt_sub_ge_le`, `measurePreserving_swapAt`, `prod_preimage_fst` and
`prod_preimage_snd` (cited, never re-proved), and narrow Mathlib.

The proof is the book's, in four steps: (1) the ghost sample: for `n ε^2 ≥ 8` each set's deviation stays below
`n ε / 2` with probability at least `1/2` (`measure_abs_cnt_sub_ge_le`), so integrating the section measure over the
deviation event gives `P^n(E) ≤ 2 (P^n ⊗ P^n)(F)` (no measurable selection); (2) exchangeability: `F` has the same
measure after every coordinate swap (`measurePreserving_swapAt`), and each swapped event lies in the union of two
one-sample sign events; (3) averaging over the `2^n` sign vectors exchanges the sum and the integral; (4)
conditionally on the sample, the sign events are counts on the cube, bounded by Hoeffding
(`card_exists_signSum_ge_le`) times the number of traces. For `n ε^2 < 8` the bound exceeds `1`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/Inequality.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with SignCube,
Trace, GhostSwap and EmpiricalHoeffding) into the release's own namespace, `ProveDog.DecisionTheory.VC.Inequality`
(the source's four definitions sit in the Defs layer, which this module imports and never
redefines). The names the proofs use from the closure are read in their release homes, opened as the Statements open
them: `cnt` and `measure_abs_cnt_sub_ge_le` (`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`), `sgn`, `signSum` and
`card_exists_signSum_ge_le` (`ProveDog.DecisionTheory.VC.SignCube`), `traceOf`, `traces`, `shatterCoeff`, `VCDimLE`,
`mem_traceOf`, `traceOf_mem_traces`, `card_traces_le_shatterCoeff` and `card_traces_le_sum_choose`
(`ProveDog.DecisionTheory.VC.Trace`), and `swapAt`, `measurePreserving_swapAt`, `prod_preimage_fst` and
`prod_preimage_snd` (Mathlib's `MeasureTheory`, opened as before; the source's one import of GhostSwap is now the two
modules of its split). Every hypothesis is the statement's own; no statement's text changes. Where a proof differs
from the source's:
- Tactics outside the imports are replaced (PORT LESSON 2), all in `vc_inequality`: the trivial range's
  `by_cases hbig : 8 ≤ n ε^2` with `swap` and `push_neg at hbig` becomes `by_cases hsmall : n ε^2 < 8`, whose branch
  is the trivial range, the source's own steps, followed by `hbig` from `hsmall`; `set G := ... with hG` (`hsec`) and
  `set B : ℝ := ... with hB` (step 4) become `obtain ⟨G, hG⟩ : ∃ G, G = ... := ⟨_, rfl⟩` and likewise for `B`
  (`generalize`'s effect, with `hG` and `hB` reading as `set` gave them), so the two steps that read through the local
  definition now rewrite first: `h2` rewrites `hsubG` with `hG` before `hhalf i`, and `hB0` rewrites with `hB` before
  `positivity`; `by_contra hyG` (`h2`) becomes `by_cases hyG : y ∈ G`, whose second branch closes by
  `False.elim` on the source's own term (`(hy (hsub hyG)).elim`); `left` / `right` (`hswapSub`) become
  `refine Or.inl ?_` / `refine Or.inr ?_`, and that branch's `push_neg at ha; linarith` becomes `linarith` with
  `not_lt.mp ha`. `norm_num` stays, with its file imported.
- `hprod` (the trivial range) is given its type, `1 * (3 / 4) ≤ S * exp (-(n ε^2) / 32)`, the type the source's
  `mul_le_mul` term has, so that its fallback states the same fact; `he''` names the source's inline `he'.trans he`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON 6),
  in: `measurable_cnt` and `measurable_signSum_ind` (`Finset.measurable_sum` against `Finset.measurable_fun_sum`, the
  pointwise lambda form, and a `Finset.induction_on` proof by `Measurable.add`, as the release's
  `RegularPaving.CellIntegral` does for `measurable_hist`: the v4.32 Mathlib carries both names,
  `Mathlib/MeasureTheory/Group/Arithmetic.lean` l.823 and l.829, and the pin may have retired or restated one); and,
  in `vc_inequality`, `exact zero_le` (the empty class, `n = 0`, and `hlow`'s off-event branch; against
  `exact zero_le _`), `hprod` (`mul_le_mul` against `nlinarith`), `hbig` (`not_lt.mp` against `linarith`), `hmul`
  (`norm_num` against `simp`), `hhalf`'s last step (`ENNReal.ofReal_ofNat` against `simp`), `htri` (`abs_sub_le` with
  `simpa` against Mathlib's `abs_sub`), the two branches of `hswapSub` (`Or.inl` / `Or.inr` read through the union
  against `simp only` with `Set.mem_union`), `hsumK`'s measurability side goal (`Measurable` against
  `Measurable.aemeasurable`), `hcard`'s first step (the source's `rw` chain with `push_cast` and `ring` against
  `simp only` with `Nat.cast_pow` and `Nat.cast_ofNat`, and against `simp`), `hexpEq` (`field_simp` with `ring`
  against `field_simp` alone and `div_eq_iff` with `ring`) and `hfinal`'s last step (`field_simp` with `ring` against
  `field_simp` alone and a `ring` rewrite closed by `div_self`).
- Every other step is the source's own proof, unchanged. Every Mathlib name the source relies on is kept, and each is
  confirmed by the v4.32 source itself; the source compiled unchanged at Lean and Mathlib v4.36.0 in the JRSSB
  measurement run p9. The names the port adds are used by release proof
  modules (`not_lt`, `mul_pos`, `div_self`, `Nat.cast_pow`, `Nat.cast_ofNat`, `Finset.induction_on`,
  `Finset.sum_empty`, `Finset.sum_insert`, `Measurable.aemeasurable`), except `Finset.measurable_fun_sum`,
  `Measurable.add` (dot notation), `abs_sub` and `Set.mem_union`, read under the v4.32 Mathlib only, which stand only
  as later `first` alternatives.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Inequality

open MeasureTheory Finset Real
open scoped Classical
open scoped ENNReal
open ProveDog.DecisionTheory.VC.SignCube ProveDog.DecisionTheory.VC.Trace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] (A : ι → Set X)

/-- For a measurable set `C`, the count `cnt C x` of the sample points in `C` is a measurable function of the sample
`x` of `n` points. -/
lemma measurable_cnt {n : ℕ} {C : Set X} (hC : MeasurableSet C) :
    Measurable (fun x : Fin n → X => cnt C x) := by
  unfold cnt
  first
  | exact Finset.measurable_sum _ (fun j _ => (measurable_one.indicator hC).comp (measurable_pi_apply j))
  | exact Finset.measurable_fun_sum _ (fun j _ => (measurable_one.indicator hC).comp (measurable_pi_apply j))
  | (refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
     · simp only [Finset.sum_empty]
       exact measurable_const
     · intro a s ha ih
       simp only [Finset.sum_insert ha]
       exact ((measurable_one.indicator hC).comp (measurable_pi_apply a)).add ih)

/-- For a measurable set `C` and signs `σ`, the signed sum of the indicators of `C` at the sample points,
`signSum (fun j => 1_C (x j)) σ = ∑ j, 1_C (x j) sgn (σ j)`, is a measurable function of the sample `x` of `n`
points. -/
lemma measurable_signSum_ind {n : ℕ} {C : Set X} (hC : MeasurableSet C) (σ : Fin n → Bool) :
    Measurable (fun x : Fin n → X => signSum (fun j => C.indicator (1 : X → ℝ) (x j)) σ) := by
  unfold signSum
  first
  | exact Finset.measurable_sum _
      (fun j _ => ((measurable_one.indicator hC).comp (measurable_pi_apply j)).mul_const _)
  | exact Finset.measurable_fun_sum _
      (fun j _ => ((measurable_one.indicator hC).comp (measurable_pi_apply j)).mul_const _)
  | (refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
     · simp only [Finset.sum_empty]
       exact measurable_const
     · intro a s ha ih
       simp only [Finset.sum_insert ha]
       exact (((measurable_one.indicator hC).comp (measurable_pi_apply a)).mul_const _).add ih)

/-- For a probability measure `P` and a countable family `A` of measurable sets, the deviation event
`devEvent P A n ε` (the samples `x` of `n` points with `n ε < |cnt (A i) x - n P(A i)|` for some `i`) is measurable,
for every `n` and every `ε`. -/
lemma measurableSet_devEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) :
    MeasurableSet (devEvent P A n ε) :=
  MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_cnt (hA i)).sub measurable_const))

/-- For a countable family `A` of measurable sets, the ghost event `ghostEvent A n ε` (the pairs `(x, x')` of samples
of `n` points with `n ε / 2 < |cnt (A i) x - cnt (A i) x'|` for some `i`) is measurable, for every `n` and every `ε`.
-/
lemma measurableSet_ghostEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) :
    MeasurableSet (ghostEvent A n ε) :=
  MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (((measurable_cnt (hA i)).comp measurable_fst).sub ((measurable_cnt (hA i)).comp measurable_snd)))

/-- For a countable family `A` of measurable sets and signs `σ`, the sign event `signEvent A n ε σ` (the samples `x`
of `n` points with `n ε / 4 < |∑ j, 1_{A i} (x j) sgn (σ j)|` for some `i`) is measurable, for every `n` and every
`ε`. -/
lemma measurableSet_signEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) (σ : Fin n → Bool) :
    MeasurableSet (signEvent A n ε σ) :=
  MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_signSum_ind (hA i) σ))

/-- The swapped count difference is a difference of two one-sample signed sums. -/
lemma cnt_swapAt_sub {n : ℕ} (C : Set X) (σ : Fin n → Bool) (z : (Fin n → X) × (Fin n → X)) :
    cnt C (swapAt σ z).1 - cnt C (swapAt σ z).2
      = signSum (fun j => C.indicator (1 : X → ℝ) (z.1 j)) σ
        - signSum (fun j => C.indicator (1 : X → ℝ) (z.2 j)) σ := by
  simp only [cnt, signSum, swapAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : σ j <;> simp [h, sgn] <;> ring

/-- **The VC inequality** (Devroye, Gyorfi and Lugosi 1996, Theorem 12.5), with `S` any bound on the
number of traces of the class on `n` points. -/
theorem vc_inequality (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (S : ℕ)
    (hS : ∀ x : Fin n → X, (traces (Set.range A) x).card ≤ S) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * S * exp (-(n * ε ^ 2) / 32)) := by
  -- an empty class (S = 0)
  rcases Nat.eq_zero_or_pos S with h0 | hSpos
  · have hE : devEvent P A n ε = ∅ := by
      ext x
      simp only [devEvent, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_exists]
      intro i _
      have hmem := traceOf_mem_traces (Set.mem_range_self (f := A) i) x
      have hc := hS x
      rw [h0] at hc
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    rw [hE, measure_empty]
    first
    | exact zero_le
    | exact zero_le _
  -- no sample points (n = 0)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hE : devEvent P A 0 ε = ∅ := by
      ext x
      simp [devEvent, cnt]
    rw [hE, measure_empty]
    first
    | exact zero_le
    | exact zero_le _
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hn0 : (n : ℝ) ≠ 0 := hn.ne'
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hSpos
  show Pn P n (devEvent P A n ε) ≤ _
  -- the trivial range: the bound is at least one
  by_cases hsmall : (n : ℝ) * ε ^ 2 < 8
  · have he : exp (-(1 / 4 : ℝ)) ≤ exp (-(n * ε ^ 2) / 32) := Real.exp_le_exp.mpr (by linarith)
    have he' : (3 / 4 : ℝ) ≤ exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have he'' : (3 / 4 : ℝ) ≤ exp (-(n * ε ^ 2) / 32) := he'.trans he
    have hprod : (1 : ℝ) * (3 / 4) ≤ S * exp (-(n * ε ^ 2) / 32) := by
      first
      | exact mul_le_mul hS1 he'' (by norm_num) (by linarith : (0 : ℝ) ≤ S)
      | nlinarith [hS1, he'']
    have hR : (1 : ℝ) ≤ 8 * S * exp (-(n * ε ^ 2) / 32) := by nlinarith
    calc (Pn P n) (devEvent P A n ε) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (8 * S * exp (-(n * ε ^ 2) / 32)) := ENNReal.ofReal_le_ofReal hR
  have hbig : (8 : ℝ) ≤ n * ε ^ 2 := by
    first
    | exact not_lt.mp hsmall
    | linarith
  -- step 1: each set's ghost deviation is small with probability at least 1/2
  have hhalf : ∀ i, (Pn P n) {x | (n : ℝ) * ε / 2 ≤ |cnt (A i) x - n * (P (A i)).toReal|} ≤ 2⁻¹ := by
    intro i
    have hr : (0 : ℝ) ≤ n * ε / 2 := div_nonneg (mul_nonneg hn.le hε.le) two_pos.le
    have h := measure_abs_cnt_sub_ge_le P (hA i) n hr
    refine h.trans ?_
    have hexp : 2 * exp (-2 * (n * ε / 2) ^ 2 / n) ≤ 2⁻¹ := by
      have e1 : -2 * ((n : ℝ) * ε / 2) ^ 2 / n = -(n * ε ^ 2) / 2 := by
        rw [div_eq_iff hn0]
        ring
      rw [e1]
      have e2 : exp (-(n * ε ^ 2) / 2) ≤ exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have h4 : (5 : ℝ) ≤ exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have hmul : exp (-4) * exp 4 = 1 := by
        rw [← Real.exp_add]
        first
        | (norm_num; done)
        | (simp; done)
      have e3 : exp (-4 : ℝ) ≤ 1 / 5 := by nlinarith [Real.exp_pos (-4 : ℝ)]
      linarith
    calc ENNReal.ofReal (2 * exp (-2 * (n * ε / 2) ^ 2 / n)) ≤ ENNReal.ofReal 2⁻¹ :=
          ENNReal.ofReal_le_ofReal hexp
      _ = 2⁻¹ := by
          first
          | (rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]; done)
          | (rw [ENNReal.ofReal_inv_of_pos two_pos]; simp; done)
  -- step 1: the ghost inequality P^n(E) ≤ 2 (P^n ⊗ P^n)(F)
  have hF : MeasurableSet (ghostEvent A n ε) := measurableSet_ghostEvent A hA n ε
  have hE : MeasurableSet (devEvent P A n ε) := measurableSet_devEvent P A hA n ε
  have hsec : ∀ x ∈ devEvent P A n ε, (2⁻¹ : ℝ≥0∞) ≤ (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε) := by
    intro x hx
    simp only [devEvent, Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨G, hG⟩ : ∃ G : Set (Fin n → X),
        G = {x' : Fin n → X | (n : ℝ) * ε / 2 ≤ |cnt (A i) x' - n * (P (A i)).toReal|} := ⟨_, rfl⟩
    have hsub : Gᶜ ⊆ Prod.mk x ⁻¹' ghostEvent A n ε := by
      intro x' hx'
      simp only [hG, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hx'
      simp only [Set.mem_preimage, ghostEvent, Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨i, ?_⟩
      have htri := abs_sub_abs_le_abs_sub (cnt (A i) x - n * (P (A i)).toReal)
        (cnt (A i) x' - n * (P (A i)).toReal)
      have heq : (cnt (A i) x - n * (P (A i)).toReal) - (cnt (A i) x' - n * (P (A i)).toReal)
          = cnt (A i) x - cnt (A i) x' := by ring
      rw [heq] at htri
      linarith
    have hsecm : MeasurableSet (Prod.mk x ⁻¹' ghostEvent A n ε) := measurable_prodMk_left hF
    have h1 : (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε) + (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε)ᶜ = 1 := by
      rw [measure_add_measure_compl hsecm, measure_univ]
    have h2 : (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε)ᶜ ≤ 2⁻¹ := by
      have hsubG : (Prod.mk x ⁻¹' ghostEvent A n ε)ᶜ ⊆ G := by
        intro y hy
        by_cases hyG : y ∈ G
        · exact hyG
        · exact (hy (hsub hyG)).elim
      rw [hG] at hsubG
      exact (measure_mono hsubG).trans (hhalf i)
    have h3 : (1 : ℝ≥0∞) ≤ (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε) + 2⁻¹ :=
      calc (1 : ℝ≥0∞) = (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε) + (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε)ᶜ :=
            h1.symm
        _ ≤ (Pn P n) (Prod.mk x ⁻¹' ghostEvent A n ε) + 2⁻¹ := by gcongr
    rw [← ENNReal.one_sub_inv_two]
    exact tsub_le_iff_right.mpr h3
  have hghost : (Pn P n) (devEvent P A n ε) ≤ 2 * ((Pn P n).prod (Pn P n)) (ghostEvent A n ε) := by
    have hlow : 2⁻¹ * (Pn P n) (devEvent P A n ε) ≤ ((Pn P n).prod (Pn P n)) (ghostEvent A n ε) := by
      rw [Measure.prod_apply hF, ← lintegral_indicator_const hE]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ devEvent P A n ε
      · rw [Set.indicator_of_mem hx]
        exact hsec x hx
      · rw [Set.indicator_of_notMem hx]
        first
        | exact zero_le
        | exact zero_le _
    calc (Pn P n) (devEvent P A n ε) = 2 * (2⁻¹ * (Pn P n) (devEvent P A n ε)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]
      _ ≤ 2 * ((Pn P n).prod (Pn P n)) (ghostEvent A n ε) := by gcongr
  -- step 2: exchangeability, F ≤ 2 sign events for every σ
  have hswapSub : ∀ σ : Fin n → Bool, swapAt σ ⁻¹' ghostEvent A n ε
      ⊆ Prod.fst ⁻¹' signEvent A n ε σ ∪ Prod.snd ⁻¹' signEvent A n ε σ := by
    intro σ z hz
    simp only [Set.mem_preimage, ghostEvent, Set.mem_iUnion, Set.mem_setOf_eq] at hz
    obtain ⟨i, hi⟩ := hz
    rw [cnt_swapAt_sub (A i) σ z] at hi
    have htri : |signSum (fun j => (A i).indicator (1 : X → ℝ) (z.1 j)) σ
          - signSum (fun j => (A i).indicator (1 : X → ℝ) (z.2 j)) σ|
        ≤ |signSum (fun j => (A i).indicator (1 : X → ℝ) (z.1 j)) σ|
          + |signSum (fun j => (A i).indicator (1 : X → ℝ) (z.2 j)) σ| := by
      first
      | (have := abs_sub_le (signSum (fun j => (A i).indicator (1 : X → ℝ) (z.1 j)) σ) 0
           (signSum (fun j => (A i).indicator (1 : X → ℝ) (z.2 j)) σ)
         simpa using this)
      | exact abs_sub _ _
    by_cases ha : (n : ℝ) * ε / 4 < |signSum (fun j => (A i).indicator (1 : X → ℝ) (z.1 j)) σ|
    · first
      | (refine Or.inl ?_
         simp only [Set.mem_preimage, signEvent, Set.mem_iUnion, Set.mem_setOf_eq]
         exact ⟨i, ha⟩)
      | (simp only [Set.mem_union, Set.mem_preimage, signEvent, Set.mem_iUnion, Set.mem_setOf_eq]
         exact Or.inl ⟨i, ha⟩)
    · have ha' := not_lt.mp ha
      first
      | (refine Or.inr ?_
         simp only [Set.mem_preimage, signEvent, Set.mem_iUnion, Set.mem_setOf_eq]
         exact ⟨i, by linarith⟩)
      | (simp only [Set.mem_union, Set.mem_preimage, signEvent, Set.mem_iUnion, Set.mem_setOf_eq]
         exact Or.inr ⟨i, by linarith⟩)
  have hFσ : ∀ σ : Fin n → Bool,
      ((Pn P n).prod (Pn P n)) (ghostEvent A n ε) ≤ 2 * (Pn P n) (signEvent A n ε σ) := by
    intro σ
    have hmp := measurePreserving_swapAt P σ
    calc ((Pn P n).prod (Pn P n)) (ghostEvent A n ε)
        = ((Pn P n).prod (Pn P n)) (swapAt σ ⁻¹' ghostEvent A n ε) :=
          (hmp.measure_preimage hF.nullMeasurableSet).symm
      _ ≤ ((Pn P n).prod (Pn P n)) (Prod.fst ⁻¹' signEvent A n ε σ ∪ Prod.snd ⁻¹' signEvent A n ε σ) :=
          measure_mono (hswapSub σ)
      _ ≤ ((Pn P n).prod (Pn P n)) (Prod.fst ⁻¹' signEvent A n ε σ)
            + ((Pn P n).prod (Pn P n)) (Prod.snd ⁻¹' signEvent A n ε σ) :=
          measure_union_le _ _
      _ = (Pn P n) (signEvent A n ε σ) + (Pn P n) (signEvent A n ε σ) := by
          rw [prod_preimage_fst, prod_preimage_snd]
      _ = 2 * (Pn P n) (signEvent A n ε σ) := by rw [two_mul]
  -- step 4: conditionally on the sample, count the sign vectors
  have hsignσ : ∀ σ, MeasurableSet (signEvent A n ε σ) := fun σ => measurableSet_signEvent A hA n ε σ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = S * (2 * 2 ^ n * exp (-(n * ε / 4) ^ 2 / (2 * n))) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have hcount : ∀ x : Fin n → X,
      ((Finset.univ.filter fun σ : Fin n → Bool => x ∈ signEvent A n ε σ).card : ℝ) ≤ B := by
    intro x
    let W : Finset (Fin n → ℝ) :=
      (traces (Set.range A) x).image (fun t j => if j ∈ t then (1 : ℝ) else 0)
    have hW : ∀ w ∈ W, ∀ j, |w j| ≤ 1 := by
      intro w hw j
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
      by_cases h : j ∈ t <;> simp [h]
    have hWcard : (W.card : ℝ) ≤ S := by
      have := (Finset.card_image_le : W.card ≤ (traces (Set.range A) x).card).trans (hS x)
      exact Nat.cast_le.mpr this
    have hsub : Finset.univ.filter (fun σ : Fin n → Bool => x ∈ signEvent A n ε σ)
        ⊆ Finset.univ.filter (fun σ : Fin n → Bool => ∃ w ∈ W, (n : ℝ) * ε / 4 ≤ |signSum w σ|) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, signEvent, Set.mem_iUnion,
        Set.mem_setOf_eq] at hσ ⊢
      obtain ⟨i, hi⟩ := hσ
      refine ⟨fun j => if j ∈ traceOf (A i) x then (1 : ℝ) else 0,
        Finset.mem_image.mpr ⟨_, traceOf_mem_traces (Set.mem_range_self i) x, rfl⟩, ?_⟩
      have hw : (fun j => if j ∈ traceOf (A i) x then (1 : ℝ) else 0)
          = fun j => (A i).indicator (1 : X → ℝ) (x j) := by
        funext j
        by_cases h : x j ∈ A i
        · simp [mem_traceOf, h, Set.indicator_apply]
        · simp [mem_traceOf, h, Set.indicator_apply]
      rw [hw]
      exact hi.le
    have hr : (0 : ℝ) ≤ n * ε / 4 := div_nonneg (mul_nonneg hn.le hε.le) (by norm_num)
    calc ((Finset.univ.filter fun σ : Fin n → Bool => x ∈ signEvent A n ε σ).card : ℝ)
        ≤ ((Finset.univ.filter
            fun σ : Fin n → Bool => ∃ w ∈ W, (n : ℝ) * ε / 4 ≤ |signSum w σ|).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ W.card * (2 * 2 ^ n * exp (-(n * ε / 4) ^ 2 / (2 * n))) :=
          card_exists_signSum_ge_le hnpos W hW hr
      _ ≤ B := by
          rw [hB]
          gcongr
  -- step 3: average over the signs; the sum of the sign events' measures is at most B
  have hsumK : ∑ σ : Fin n → Bool, (Pn P n) (signEvent A n ε σ) ≤ ENNReal.ofReal B := by
    have hind : ∀ x, ∑ σ : Fin n → Bool, (signEvent A n ε σ).indicator (1 : (Fin n → X) → ℝ≥0∞) x
        ≤ ENNReal.ofReal B := by
      intro x
      have heq : ∑ σ : Fin n → Bool, (signEvent A n ε σ).indicator (1 : (Fin n → X) → ℝ≥0∞) x
          = ((Finset.univ.filter fun σ : Fin n → Bool => x ∈ signEvent A n ε σ).card : ℝ≥0∞) := by
        simp only [Set.indicator_apply, Pi.one_apply]
        rw [Finset.sum_boole]
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hcount x)
    calc ∑ σ : Fin n → Bool, (Pn P n) (signEvent A n ε σ)
        = ∑ σ : Fin n → Bool, ∫⁻ x, (signEvent A n ε σ).indicator 1 x ∂(Pn P n) :=
          Finset.sum_congr rfl (fun σ _ => (lintegral_indicator_one (hsignσ σ)).symm)
      _ = ∫⁻ x, ∑ σ : Fin n → Bool, (signEvent A n ε σ).indicator 1 x ∂(Pn P n) := by
          rw [lintegral_finsetSum]
          intro σ _
          first
          | exact measurable_one.indicator (hsignσ σ)
          | exact (measurable_one.indicator (hsignσ σ)).aemeasurable
      _ ≤ ∫⁻ _x, ENNReal.ofReal B ∂(Pn P n) := lintegral_mono hind
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  -- assemble in the reals
  have hreal1 : ((Pn P n) (devEvent P A n ε)).toReal ≤ 2 * (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top ((Pn P n).prod (Pn P n)) _)) hghost
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hreal2 : ∀ σ, (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal
      ≤ 2 * ((Pn P n) (signEvent A n ε σ)).toReal := by
    intro σ
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top (Pn P n) _)) (hFσ σ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hreal3 : ∑ σ : Fin n → Bool, ((Pn P n) (signEvent A n ε σ)).toReal ≤ B := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsumK
    rwa [ENNReal.toReal_sum (fun σ _ => measure_ne_top (Pn P n) _), ENNReal.toReal_ofReal hB0] at this
  have hcard : ((2 : ℝ) ^ n) * (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal ≤ 2 * B := by
    calc ((2 : ℝ) ^ n) * (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal
        = ∑ _σ : Fin n → Bool, (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal := by
          first
          | (rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
               Fintype.card_fin]
             push_cast
             ring
             done)
          | (simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
               Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
             done)
          | (simp; done)
      _ ≤ ∑ σ : Fin n → Bool, 2 * ((Pn P n) (signEvent A n ε σ)).toReal :=
          Finset.sum_le_sum fun σ _ => hreal2 σ
      _ = 2 * ∑ σ : Fin n → Bool, ((Pn P n) (signEvent A n ε σ)).toReal := by rw [Finset.mul_sum]
      _ ≤ 2 * B := by linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hexpEq : -((n : ℝ) * ε / 4) ^ 2 / (2 * n) = -(n * ε ^ 2) / 32 := by
    first
    | (field_simp; ring; done)
    | (field_simp; done)
    | (rw [div_eq_iff (mul_pos two_pos hn).ne']; ring; done)
  have hBeq : B = S * (2 * 2 ^ n * exp (-(n * ε ^ 2) / 32)) := by rw [hB, hexpEq]
  have hF' : (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal ≤ 2 * B / 2 ^ n := by
    rw [le_div_iff₀ h2n]
    linarith
  have hfinal : ((Pn P n) (devEvent P A n ε)).toReal ≤ 8 * S * exp (-(n * ε ^ 2) / 32) := by
    calc ((Pn P n) (devEvent P A n ε)).toReal ≤ 2 * (((Pn P n).prod (Pn P n)) (ghostEvent A n ε)).toReal := hreal1
      _ ≤ 2 * (2 * B / 2 ^ n) := by linarith
      _ = 8 * S * exp (-(n * ε ^ 2) / 32) := by
          rw [hBeq]
          first
          | (field_simp; ring; done)
          | (field_simp; done)
          | (rw [show (2 : ℝ) * (2 * (S * (2 * 2 ^ n * exp (-(n * ε ^ 2) / 32))) / 2 ^ n)
                = 8 * S * exp (-(n * ε ^ 2) / 32) * (2 ^ n / 2 ^ n) by ring, div_self h2n.ne', mul_one])
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Pn P n) (devEvent P A n ε))]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- **The VC inequality with the shatter coefficient.** -/
theorem vc_inequality_shatterCoeff (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * shatterCoeff (Set.range A) n * exp (-(n * ε ^ 2) / 32)) :=
  vc_inequality P A hA n _ (fun x => card_traces_le_shatterCoeff _ x) hε

/-- **The VC inequality for a class of VC dimension at most `d`** (with Sauer-Shelah): the
probability is at most `8 (∑ k ≤ d, n choose k) exp (-n ε^2 / 32)`. -/
theorem vc_inequality_vcDim (hA : ∀ i, MeasurableSet (A i)) {d : ℕ} (hd : VCDimLE (Set.range A) d)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * (∑ k ∈ Finset.Iic d, n.choose k : ℕ) * exp (-(n * ε ^ 2) / 32)) :=
  vc_inequality P A hA n _ (fun x => card_traces_le_sum_choose hd x) hε

end ProveDog.DecisionTheory.VC.Inequality

#print axioms ProveDog.DecisionTheory.VC.Inequality.measurable_cnt
#print axioms ProveDog.DecisionTheory.VC.Inequality.measurable_signSum_ind
#print axioms ProveDog.DecisionTheory.VC.Inequality.measurableSet_devEvent
#print axioms ProveDog.DecisionTheory.VC.Inequality.measurableSet_ghostEvent
#print axioms ProveDog.DecisionTheory.VC.Inequality.measurableSet_signEvent
#print axioms ProveDog.DecisionTheory.VC.Inequality.cnt_swapAt_sub
#print axioms ProveDog.DecisionTheory.VC.Inequality.vc_inequality
#print axioms ProveDog.DecisionTheory.VC.Inequality.vc_inequality_shatterCoeff
#print axioms ProveDog.DecisionTheory.VC.Inequality.vc_inequality_vcDim
