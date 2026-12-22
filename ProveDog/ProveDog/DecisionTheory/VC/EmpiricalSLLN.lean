/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Filter.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The strong law for empirical cell frequencies: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no definition,
so it has no Defs layer of its own: the two definitions its statements use, `cnt` and `firstN`, live in the Defs layers
`ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding` and `ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.EmpiricalSLLN`, which this module never imports. It imports those two
Defs layers, the proof module of VC.GlivenkoCantelli (the source's one import; no theorem of it is cited), and narrow
Mathlib.

For i.i.d. `ξ i` with law `P` and a measurable set `C`, `cnt C (firstN ξ n ω) / n → P(C)` almost surely
(`cnt_div_tendsto`, from Mathlib's `ProbabilityTheory.strong_law_ae_real` applied to the indicators `1_C ∘ ξ i`); and
simultaneously for a countable family of sets (`cnt_div_tendsto_all`, by `ae_all_iff`). This is the step of the
monograph's proof of Thm-Coarsen (c) that bounds `μ(U_n)` by `μ_n(U_n)` plus the deviations on the finitely many
shallow cells (Lean step 6 (4), C1a of the Thm-Coarsen plan).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/EmpiricalSLLN.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
EmpiricalHoeffding, GlivenkoCantelli and the rest of the VC trunk) into the release's own namespace,
`ProveDog.DecisionTheory.VC.EmpiricalSLLN`. The names the proofs use from the closure are read in their release homes,
opened as the Statements open them: `cnt` (`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`) and `firstN`
(`ProveDog.DecisionTheory.VC.GlivenkoCantelli`). Every hypothesis is the statement's own; no statement's text changes;
there is no private helper. Where a proof differs from the source's:
- `hindep` (`cnt_div_tendsto`): the source's type `Pairwise ((· ⟂ᵢ[μ] ·) on fun i => 1_C ∘ ξ i)` is written out as the
  `IndepFun` it denotes, `Pairwise (fun i j => IndepFun (1_C ∘ ξ i) (1_C ∘ ξ j) μ)` (the two agree up to
  `Function.onFun`, an `abbrev`, and beta, so the strong law takes it as before). The scoped `notation3` `⟂ᵢ[μ]` of
  `Mathlib.Probability.Independence.Basic` is parsed by no release module at v4.36 yet, and a parse failure, unlike an
  elaboration failure, cannot be caught by `first`. The proof term is the source's, unchanged.
- `hident`: the source's term `fun i => { aemeasurable_fst := ..., aemeasurable_snd := ..., map_eq := ... }` becomes
  `intro i` and a `first` whose first alternative is that structure instance, unchanged (`Measure.map_map` with
  `hlaw i`, `hlaw 0`), against `IdentDistrib.comp hmI` of a new local `hξid : IdentDistrib (ξ i) (ξ 0) μ μ`, built by
  the anonymous constructor from `(hξ i).aemeasurable`, `(hξ 0).aemeasurable` and `rw [hlaw i, hlaw 0]`.
- `hE`: a `first` whose first alternative is the source's step unchanged (`integral_map (μ := μ)`, then
  `rw [hlaw 0, integral_indicator_one hC, measureReal_def] at h` and `h.symm`), against a second that drops the named
  argument `(μ := μ)` (the measure is fixed by `h`'s stated type instead), rewrites only `hlaw 0` and closes with
  `h.symm.trans hIC`, where the new local `hIC : ∫ y, 1_C y ∂P = (P C).toReal` is the green release EmpiricalHoeffding's
  own step for the same fact (`rw [integral_indicator_one hC]`, then `all_goals rfl`, PORT LESSON 5).
- The strong-law step: the source's `filter_upwards [strong_law_ae_real ...] with ω hω` and `rw [hE] at hω` move into a
  new `have hslln`, the strong law's own conclusion with the limit `(P C).toReal`, so that its form can carry a `first`:
  the source's two steps closed by `exact hω` (and, against the `rw`, `exact hE ▸ hω`), against Mathlib's Banach-space
  form `strong_law_ae` (`(n : ℝ)⁻¹ • ∑ ...`), read back as the source's `(∑ ...) / n` by `smul_eq_mul` and
  `div_eq_inv_mul` (against `simp only` with the same two names, and against `div_eq_inv_mul.symm` read up to
  definitional unfolding). The proof then runs `filter_upwards [hslln] with ω hω` and the source's
  `refine hω.congr (fun n => ?_)`, unchanged.
- The last step: a `first` whose first alternative is the source's (`simp only [cnt, firstN, Function.comp_apply]`,
  then `rw [Fin.sum_univ_eq_sum_range (fun i => 1_C (ξ i ω)) n]`), with `done`, against `exact congrArg (· / (n : ℝ))`
  of the same `Fin.sum_univ_eq_sum_range` instance, reversed, read up to definitional unfolding of `cnt`, `firstN` and
  `Function.comp`, and against a `show` of the unfolded goal closed by `rw [Finset.sum_range]`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON 6),
  also in: `hIP` (`integrable_indicator_iff` with `integrableOn_const (C := (1 : ℝ))` against
  `(integrable_const (1 : ℝ)).indicator hC`, the term the green release EmpiricalHoeffding uses for this fact; the named
  argument `C` is dropped there), `hint` (`Integrable.comp_measurable` against `(integrable_map_measure ...).mp`), and
  `cnt_div_tendsto_all`, which becomes a tactic proof (`ae_all_iff.mpr`, the source's term, against
  `eventually_countable_forall.mpr`, the filter lemma `ae_all_iff` is proved from, read through `∀ᵐ` as `∀ᶠ` in `ae μ`).
- Every other step is the source's own proof, unchanged. The names the port relies on are confirmed, in this order of
  trust: used by a green release proof module (`measurable_one`, `Measurable.indicator`, `Measurable.comp`,
  `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `measure_ne_top`, `integrable_const`,
  `Integrable.indicator`, `integral_indicator_one`, `iIndepFun`, `Fin.sum_univ_eq_sum_range` (release
  `Probability.FiniteMarkovChain.BirthDeathStationary`, the same argument order), `Function.comp_apply`, `smul_eq_mul`);
  used by the v4.32 source (`integrable_indicator_iff`, `integrableOn_const`, `Integrable.comp_measurable`,
  `iIndepFun.indepFun`, `IndepFun.comp`, `IdentDistrib`, `Measure.map_map`, `integral_map`, `measureReal_def`,
  `strong_law_ae_real`, `Filter.Tendsto.congr`, `ae_all_iff`; of these, `strong_law_ae_real` and `ae_all_iff`, with
  `strong_law_ae` and `Fin.sum_univ_eq_sum_range`, are also `#check`ed at the v4.36 pin by the recorded search
  `provedog/release/search/ClassifyDecisionVCEmpiricalSLLN.lean`); read under the v4.32 Mathlib only, standing only as
  later `first` alternatives (`integrable_map_measure`, `Integrable.aestronglyMeasurable`, `IdentDistrib.comp`,
  `strong_law_ae`'s argument shape, `div_eq_inv_mul`, `Finset.sum_range`, `eventually_countable_forall`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.EmpiricalSLLN

open MeasureTheory ProbabilityTheory Filter Finset Topology Function
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **The strong law for one cell**: the empirical frequency of a measurable set converges to its probability. -/
theorem cnt_div_tendsto {C : Set X} (hC : MeasurableSet C) {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cnt C (firstN ξ n ω) / n) atTop (𝓝 (P C).toReal) := by
  have hmI : Measurable (C.indicator (1 : X → ℝ)) := measurable_one.indicator hC
  have hYm : ∀ i, Measurable (C.indicator (1 : X → ℝ) ∘ ξ i) := fun i => hmI.comp (hξ i)
  have hIP : Integrable (C.indicator (1 : X → ℝ)) P := by
    first
    | exact (integrable_indicator_iff hC).mpr (integrableOn_const (C := (1 : ℝ)) (measure_ne_top P C))
    | exact (integrable_const (1 : ℝ)).indicator hC
  have hint : Integrable (C.indicator (1 : X → ℝ) ∘ ξ 0) μ := by
    have h : Integrable (C.indicator (1 : X → ℝ)) (μ.map (ξ 0)) := by
      rw [hlaw 0]
      exact hIP
    first
    | exact h.comp_measurable (hξ 0)
    | exact (integrable_map_measure h.aestronglyMeasurable (hξ 0).aemeasurable).mp h
  have hindep : Pairwise (fun i j => IndepFun (C.indicator (1 : X → ℝ) ∘ ξ i) (C.indicator (1 : X → ℝ) ∘ ξ j) μ) :=
    fun i j hij => (hind.indepFun hij).comp hmI hmI
  have hident : ∀ i, IdentDistrib (C.indicator (1 : X → ℝ) ∘ ξ i) (C.indicator (1 : X → ℝ) ∘ ξ 0) μ μ := by
    intro i
    first
    | exact
        { aemeasurable_fst := (hYm i).aemeasurable
          aemeasurable_snd := (hYm 0).aemeasurable
          map_eq := by
            rw [← Measure.map_map hmI (hξ i), ← Measure.map_map hmI (hξ 0), hlaw i, hlaw 0] }
    | (have hξid : IdentDistrib (ξ i) (ξ 0) μ μ :=
         ⟨(hξ i).aemeasurable, (hξ 0).aemeasurable, by rw [hlaw i, hlaw 0]⟩
       exact hξid.comp hmI)
  have hE : ∫ ω, (C.indicator (1 : X → ℝ) ∘ ξ 0) ω ∂μ = (P C).toReal := by
    first
    | (have h := integral_map (μ := μ) (hξ 0).aemeasurable hmI.aestronglyMeasurable
       rw [hlaw 0, integral_indicator_one hC, measureReal_def] at h
       exact h.symm)
    | (have hIC : ∫ y, C.indicator (1 : X → ℝ) y ∂P = (P C).toReal := by
         rw [integral_indicator_one hC]
         all_goals rfl
       have h : ∫ y, C.indicator (1 : X → ℝ) y ∂(μ.map (ξ 0)) = ∫ x, C.indicator (1 : X → ℝ) (ξ 0 x) ∂μ :=
         integral_map (hξ 0).aemeasurable hmI.aestronglyMeasurable
       rw [hlaw 0] at h
       exact h.symm.trans hIC)
  have hslln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (C.indicator (1 : X → ℝ) ∘ ξ i) ω) / n)
      atTop (𝓝 (P C).toReal) := by
    first
    | (filter_upwards [strong_law_ae_real (fun i => C.indicator (1 : X → ℝ) ∘ ξ i) hint hindep hident] with ω hω
       first
       | (rw [hE] at hω
          exact hω)
       | exact hE ▸ hω)
    | (filter_upwards [strong_law_ae (fun i => C.indicator (1 : X → ℝ) ∘ ξ i) hint hindep hident] with ω hω
       rw [hE] at hω
       refine hω.congr (fun n => ?_)
       first
       | (rw [smul_eq_mul, div_eq_inv_mul]; done)
       | (simp only [smul_eq_mul, div_eq_inv_mul]; done)
       | exact div_eq_inv_mul.symm)
  filter_upwards [hslln] with ω hω
  refine hω.congr (fun n => ?_)
  first
  | (simp only [cnt, firstN, Function.comp_apply]
     rw [Fin.sum_univ_eq_sum_range (fun i => C.indicator (1 : X → ℝ) (ξ i ω)) n]
     done)
  | exact congrArg (· / (n : ℝ)) (Fin.sum_univ_eq_sum_range (fun i => C.indicator (1 : X → ℝ) (ξ i ω)) n).symm
  | (show (∑ i ∈ Finset.range n, C.indicator (1 : X → ℝ) (ξ i ω)) / (n : ℝ)
         = (∑ j : Fin n, C.indicator (1 : X → ℝ) (ξ j ω)) / (n : ℝ)
     rw [Finset.sum_range])

/-- **The strong law for a countable family of cells, simultaneously.** -/
theorem cnt_div_tendsto_all {κ : Type*} [Countable κ] (C : κ → Set X) (hC : ∀ k, MeasurableSet (C k))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n : ℕ => cnt (C k) (firstN ξ n ω) / n) atTop (𝓝 (P (C k)).toReal) := by
  first
  | exact ae_all_iff.mpr (fun k => cnt_div_tendsto P μ (hC k) hξ hind hlaw)
  | exact eventually_countable_forall.mpr (fun k => cnt_div_tendsto P μ (hC k) hξ hind hlaw)

end ProveDog.DecisionTheory.VC.EmpiricalSLLN

#print axioms ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto
#print axioms ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto_all
