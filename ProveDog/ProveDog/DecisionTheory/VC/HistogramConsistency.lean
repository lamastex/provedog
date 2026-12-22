/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramDensity
public import ProveDog.ProveDog.DecisionTheory.VC.Summability
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Theorem 1 of Lugosi and Nobel (1996): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency (three layers: definitions, statements, proofs). Of
the three layers, this is the proof layer. The two definitions, the `γ`-small cell `smallCell` and the coarse region
`coarse` of a partition, live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramConsistency`, which this module never imports. It imports the
Defs layers the Statements import (HistogramConsistency, HistogramDev, EmpiricalHoeffding, LugosiNobel,
GlivenkoCantelli) and those of HistogramOp (for `histOp`) and HistogramApprox; the proof modules of HistogramDev
(`histDev_le_partDev`), HistogramOp (`histOp_contraction`), HistogramApprox (`integral_abs_sub_histOp_le`),
HistogramDensity (`integrable_histo`, `histOp_eq_histo_of_law`, `sum_setIntegral_le`) and Summability
(`lugosi_nobel_corollary1_ab`), for their frozen theorems, cited by their full names, never re-proved; exactly the
Statements' Mathlib files; and two tactic files (`linarith` with `nlinarith`, and `positivity`). `filter_upwards` comes
with the imported closure, as in the green VC.GlivenkoCantelli.

Lugosi and Nobel (1996), Theorem 1 (p.693), the step T1-D: strong L1-consistency of histogram density estimates on
data-driven partitions. On a proper metric space `X` with a regular reference measure `ν` (Lebesgue measure on `ℝ^d` in
the paper), let `f ≥ 0` be an integrable density of the law `P` (`(P s).toReal = ∫_s f dν`). For each `n` a countable
family `pt n` of partitions, each with at most `m n` disjoint measurable cells of finite measure (null cells allowed,
difference (1) below), and a choice `I n ω` of one partition per sample (ANY choice: the bound of Corollary 1 is uniform
over the family, so no measurability of the choice is needed). Under the paper's (a) `m n / n → 0`, (b)
`log Δ*_n / n → 0`, and (c) for every `γ > 0`, almost surely `P(coarse) → 0`, where `coarse` is the union of the chosen
partition's cells of diameter at least `γ` and the region its cells leave uncovered, the histogram `f_n` satisfies
`∫ |f - f_n| dν → 0` almost surely. `integral_abs_sub_histo_le_g` is decomposition (10) on one partition, with `g` kept
on the coarse cells and the uncovered region; `lugosi_nobel_theorem1` takes `g` continuous with compact support and the
fine cells those that are `γ`-small and meet its support.

Differences from the paper, stated plainly: (1) cells have finite reference measure (null cells, e.g. empty padding
cells, are allowed) and at most `m n` of them carry the histogram; the cells of infinite measure of the paper are the
uncovered region here, and (c) is asked of it too (the paper's (c) is about `μ{x : diam π_n[x] > γ}`, which counts the
infinite cells as coarse as well). (2) "Diameter at least `γ`" is "some two points at distance `≥ γ`" (`smallCell`).
(3) Constants differ from the paper's (we move `g` back to `f` with `∫ |f - g|`), which does not change the limit.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/HistogramConsistency.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there
with the rest of the VC trunk) into the release's per-module namespace,
`ProveDog.DecisionTheory.VC.HistogramConsistency`, with the Statements' `section`, `variable` and `open` lines. The
source's two definitions sit in the Defs layer, which this module imports and never redefines. Every hypothesis is the
statement's own; no statement's text changes; the theorems keep the source's order (which is the Statements' order);
there is no private helper, no renamed bound variable and no dropped named argument. Where a proof differs from the
source's:
- The Statements open neither HistogramOp, HistogramApprox, HistogramDensity nor Summability, so the names the proofs
  take from them are written in full, and no `open` line is added (every statement elaborates in the Statements' own
  context): `ProveDog.DecisionTheory.VC.HistogramOp.histOp` (in the types of `iHf`, `iHg`, `ha`, `hb` and their inner
  `have`s, `show`s and `calc` steps) and `ProveDog.DecisionTheory.VC.HistogramOp.histOp_contraction` (`hcon`);
  `ProveDog.DecisionTheory.VC.HistogramApprox.integral_abs_sub_histOp_le` (`hc`);
  `ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo` (`iHf`, `iHg`, `iHn`, `iHP`),
  `ProveDog.DecisionTheory.VC.HistogramDensity.histOp_eq_histo_of_law` (`hHf`) and
  `ProveDog.DecisionTheory.VC.HistogramDensity.sum_setIntegral_le` (`hGc`); and
  `ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab` (`hC`). The names from HistogramDev (`histo`,
  `histDev_le_partDev`), EmpiricalHoeffding (`cnt`), LugosiNobel (`partDev`, `cellTraces`) and GlivenkoCantelli
  (`firstN`) are read through the Statements' `open` lines, and `smallCell`, `coarse`, `measurableSet_coarse` and
  `integral_abs_sub_histo_le_g` through this module's own namespace, as in the source.
- The drift fix of the JRSSB port plan's sec 6: `HasSubset.Subset.eventuallyLE Set.subset_union_right` (source l.231,
  the third argument of `setIntegral_mono_set` in `hUc`'s `h2`), removed at v4.36, becomes
  `Filter.Eventually.of_forall (fun _ hx => Set.subset_union_right hx)`, the form the measurement run p9 compiled; it
  sits first in a `first` (a tactic block in that argument), against `Filter.Eventually.of_forall` of `Or.inr` and
  against `ae_of_all` of `Set.mem_union_right`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `measurableSet_coarse` (the source's term, now under `exact`, against `unfold coarse` then `MeasurableSet.union` of
  the same two facts); and in `lugosi_nobel_theorem1`: `hfg'` (`simpa [Real.norm_eq_abs]` against `exact hfg`,
  `‖r‖ = |r|` on `ℝ` by definition), `hgf` (`simpa` of `norm_sub_le` against `abs_sub_le` at `0` with `abs_sub_comm`,
  `simp only [sub_zero]` and `linarith`), `hVfin` (`hgK` read as `IsCompact (tsupport g)` against
  `HasCompactSupport.isCompact hgK`) and `hptw`'s `hyc` (`Or.inl` against `Set.mem_union_left`). The source's terms
  `hVfin` and `hyc` become tactic blocks to carry them.
- The source's `#print axioms` lines, inside its namespace, follow `end` here, one per Statements theorem, fully
  qualified, in the Statements' order.
- Every other step is the source's own proof, unchanged. The source compiled at Lean and Mathlib v4.36.0 with the
  drift fix above as its only change in the JRSSB measurement run p9, so every name the source relies on stands at the pin. The names the port adds are used by green
  release proof modules (`ae_of_all`, `abs_sub_le`, `abs_sub_comm`, `sub_zero`) or are core (`Or.inr`), except
  `Set.mem_union_left`, `Set.mem_union_right` and `HasCompactSupport.isCompact`, read under the v4.32 Mathlib
  (81a5d257) only, which stand only as later `first` alternatives.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramConsistency

open MeasureTheory ProbabilityTheory Filter Finset Real Function Topology Metric
open scoped ENNReal Classical
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.EmpiricalHoeffding
  ProveDog.DecisionTheory.VC.LugosiNobel ProveDog.DecisionTheory.VC.GlivenkoCantelli

section Deterministic

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- **Decomposition (10) on one partition, with `g` kept on the coarse cells and the uncovered region.** -/
theorem integral_abs_sub_histo_le_g (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i))
    {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hP : ∀ k, (P (pt i k)).toReal = ∫ y in pt i k, f y ∂ν)
    (G : Finset (Fin m)) {δ : ℝ} (hosc : ∀ k ∈ G, ∀ y ∈ pt i k, ∀ z ∈ pt i k, |g y - g z| ≤ δ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ 2 * ∫ y, |f y - g y| ∂ν + δ * ∑ k ∈ G, (ν (pt i k)).toReal
        + 2 * ∑ k ∈ Gᶜ, ∫ y in pt i k, |g y| ∂ν + ∫ y in (⋃ k, pt i k)ᶜ, |g y| ∂ν
        + partDev P pt i x / n := by
  have hHf := ProveDog.DecisionTheory.VC.HistogramDensity.histOp_eq_histo_of_law ν (pt i) P hP
  have iHf : Integrable (ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f) ν :=
    ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo ν (pt i) hm htop _
  have iHg : Integrable (ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g) ν :=
    ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo ν (pt i) hm htop _
  have iHn : Integrable (histo ν (pt i) (fun k => cnt (pt i k) x / n)) ν :=
    ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo ν (pt i) hm htop _
  have iHP : Integrable (histo ν (pt i) (fun k => (P (pt i k)).toReal)) ν :=
    ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo ν (pt i) hm htop _
  have K1 : Integrable (fun y => |f y - g y|) ν := (hf.sub hg).abs
  have ha : ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ ∫ y, |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y| ∂ν
        + partDev P pt i x / n := by
    have I1 : Integrable (fun y => |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y|) ν := (hf.sub iHn).abs
    have I3 : Integrable (fun y => |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|) ν :=
      (hf.sub iHf).abs
    have I4 : Integrable (fun y => |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
        - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|) ν := (iHn.sub iHP).abs
    calc ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
        ≤ ∫ y, (|f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|
            + |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
              - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|) ∂ν := by
          refine integral_mono I1 (I3.add I4) (fun y => ?_)
          have e : ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y
              = histo ν (pt i) (fun k => (P (pt i k)).toReal) y := congrFun hHf y
          show |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y|
            ≤ |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|
              + |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
                - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|
          rw [← e, abs_sub_comm (histo ν (pt i) (fun k => cnt (pt i k) x / n) y)]
          exact abs_sub_le _ _ _
      _ = ∫ y, |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y| ∂ν
            + ∫ y, |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
              - histo ν (pt i) (fun k => (P (pt i k)).toReal) y| ∂ν := integral_add I3 I4
      _ ≤ ∫ y, |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y| ∂ν
            + partDev P pt i x / n :=
          add_le_add le_rfl (histDev_le_partDev ν P pt i hm htop hdisj hn x)
  have hb : ∫ y, |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y| ∂ν
      ≤ 2 * ∫ y, |f y - g y| ∂ν
        + ∫ y, |g y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y| ∂ν := by
    have J2 : Integrable (fun y => |g y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y|) ν :=
      (hg.sub iHg).abs
    have J3 : Integrable (fun y => |ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y
        - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|) ν := (iHg.sub iHf).abs
    have J12 : Integrable (fun y => |f y - g y|
        + |g y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y|) ν := K1.add J2
    have hcon := ProveDog.DecisionTheory.VC.HistogramOp.histOp_contraction ν (pt i) hm htop hdisj hg hf
    have hsym : ∫ y, |g y - f y| ∂ν = ∫ y, |f y - g y| ∂ν := by
      congr 1
      funext y
      exact abs_sub_comm _ _
    have hle : ∫ y, |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y| ∂ν
        ≤ ∫ y, (|f y - g y| + |g y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y|
          + |ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y
            - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|) ∂ν := by
      refine integral_mono (hf.sub iHf).abs (J12.add J3) (fun y => ?_)
      have h1 := abs_sub_le (f y) (g y) (ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y)
      have h2 := abs_sub_le (g y) (ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y)
        (ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y)
      show |f y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|
        ≤ |f y - g y| + |g y - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y|
          + |ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) g y
            - ProveDog.DecisionTheory.VC.HistogramOp.histOp ν (pt i) f y|
      linarith
    rw [integral_add J12 J3, integral_add K1 J2] at hle
    linarith
  have hc := ProveDog.DecisionTheory.VC.HistogramApprox.integral_abs_sub_histOp_le ν (pt i) hm htop hdisj hg G hosc
  linarith

end Deterministic

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

lemma measurableSet_coarse {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k)) (γ : ℝ) :
    MeasurableSet (coarse A γ) := by
  first
  | exact (Finset.measurableSet_biUnion _ (fun k _ => hm k)).union (MeasurableSet.iUnion hm).compl
  | (unfold coarse
     exact MeasurableSet.union (Finset.measurableSet_biUnion _ (fun k _ => hm k)) (MeasurableSet.iUnion hm).compl)

/-- **Theorem 1 of Lugosi and Nobel (1996)**: under (a), (b) and (c), the histogram density estimates on the
data-driven partitions are strongly consistent in L1. -/
theorem lugosi_nobel_theorem1 (ν : Measure X) [ν.Regular] {ι : Type*} [Countable ι] {m : ℕ → ℕ}
    (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (htop : ∀ n i k, ν (pt n i k) ≠ ∞)
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f ν) (hf0 : ∀ y, 0 ≤ f y)
    (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hc : ∀ γ > 0, ∀ᵐ ω ∂μ, Tendsto (fun n => (P (coarse (pt n (I n ω)) γ)).toReal) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (pt n (I n ω))
        (fun k => cnt (pt n (I n ω) k) (firstN ξ n ω) / n) y| ∂ν) atTop (𝓝 0) := by
  have hC := ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab P μ pt hm hdisj D hD hD1 ha hb hξ
    hind hlaw
  have hcj : ∀ᵐ ω ∂μ, ∀ j : ℕ,
      Tendsto (fun n => (P (coarse (pt n (I n ω)) (1 / ((j : ℝ) + 1)))).toReal) atTop (𝓝 0) :=
    ae_all_iff.mpr (fun j => hc _ (by positivity))
  filter_upwards [hC, hcj] with ω hω hωc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη0 : 0 < ε / 20 := by positivity
  -- (1) a continuous, compactly supported g within ε/20 of f in L1
  obtain ⟨g, hgK, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le hη0
  have hfg' : ∫ y, |f y - g y| ∂ν ≤ ε / 20 := by
    first
    | simpa [Real.norm_eq_abs] using hfg
    | exact hfg
  have K1 : Integrable (fun y => |f y - g y|) ν := (hf.sub hgi).abs
  have hgf : ∀ y, |g y| ≤ |f y| + |f y - g y| := fun y => by
    first
    | simpa [Real.norm_eq_abs] using norm_sub_le (f y) (f y - g y)
    | (have h1 := abs_sub_le (g y) (f y) 0
       have h2 := abs_sub_comm (g y) (f y)
       simp only [sub_zero] at h1
       linarith)
  -- (2) the oscillation level δ, with δ ν(1-blowup of supp g) ≤ ε/20
  have hVfin : ν (cthickening 1 (tsupport g)) ≠ ∞ := by
    first
    | exact (IsCompact.cthickening (r := 1) hgK).measure_lt_top.ne
    | exact (IsCompact.cthickening (r := 1) (HasCompactSupport.isCompact hgK)).measure_lt_top.ne
  obtain ⟨δ, hδ0, hδV⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (ν (cthickening 1 (tsupport g))).toReal ≤ ε / 20 := by
    have hV0 : 0 ≤ (ν (cthickening 1 (tsupport g))).toReal := ENNReal.toReal_nonneg
    refine ⟨ε / 20 / ((ν (cthickening 1 (tsupport g))).toReal + 1), div_pos hη0 (by linarith), ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  -- (3) the scale γ from the uniform continuity of g
  obtain ⟨γ0, hγ0, hγ0'⟩ := Metric.uniformContinuous_iff.mp (hgK.uniformContinuous_of_continuous hgc) δ hδ0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hγ0 one_pos)
  obtain ⟨γ, hγ1, hγγ0, hcγ⟩ : ∃ γ : ℝ, γ ≤ 1 ∧ γ < γ0 ∧
      Tendsto (fun n => (P (coarse (pt n (I n ω)) γ)).toReal) atTop (𝓝 0) :=
    ⟨1 / ((j : ℝ) + 1), (lt_of_lt_of_le hj (min_le_right _ _)).le, lt_of_lt_of_le hj (min_le_left _ _), hωc j⟩
  -- (4) eventually: the deviation and the coarse mass are at most ε/20
  have hE := (hω (ε / 20) hη0).and ((hcγ.eventually (gt_mem_nhds hη0)).and (eventually_gt_atTop 0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hdev, hcoarse, hn0⟩ := hN n hn
  have hcm := measurableSet_coarse (pt n (I n ω)) (hm n (I n ω)) γ
  -- the cells where g oscillates by at most δ: small ones meeting the support of g
  have hosc : ∀ k ∈ univ.filter (fun k => smallCell (pt n (I n ω)) γ k ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty),
      ∀ y ∈ pt n (I n ω) k, ∀ z ∈ pt n (I n ω) k, |g y - g z| ≤ δ := by
    intro k hk y hy z hz
    have hs := (Finset.mem_filter.mp hk).2.1
    have h := hγ0' (lt_trans (hs y hy z hz) hγγ0)
    rw [Real.dist_eq] at h
    exact h.le
  have hdet := integral_abs_sub_histo_le_g ν P (pt n) (I n ω) (hm n (I n ω)) (htop n (I n ω))
    (hdisj n (I n ω)) hf hgi (fun k => hP _ (hm n (I n ω) k)) _ hosc hn0 (firstN ξ n ω)
  -- the fine cells lie in the 1-blowup of the support of g
  have hGV : ∑ k ∈ univ.filter (fun k => smallCell (pt n (I n ω)) γ k ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty),
      (ν (pt n (I n ω) k)).toReal ≤ (ν (cthickening 1 (tsupport g))).toReal := by
    rw [← ENNReal.toReal_sum (fun k _ => htop n (I n ω) k),
      ← measure_biUnion_finset ((hdisj n (I n ω)).set_pairwise _) (fun k _ => hm n (I n ω) k)]
    refine ENNReal.toReal_mono hVfin (measure_mono ?_)
    intro y hy
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hs, z, hzA, hzK⟩ := (Finset.mem_filter.mp hk).2
    exact mem_cthickening_of_dist_le y z 1 (tsupport g) hzK ((hs y hyk z hzA).le.trans hγ1)
  -- the coarse mass
  have hcf : ∫ y in coarse (pt n (I n ω)) γ, |f y| ∂ν = (P (coarse (pt n (I n ω)) γ)).toReal := by
    rw [hP _ hcm]
    exact setIntegral_congr_fun hcm (fun y _ => abs_of_nonneg (hf0 y))
  have hIc : Integrable ((coarse (pt n (I n ω)) γ).indicator (fun y => |f y|)) ν := hf.abs.indicator hcm
  -- the other cells: on a cell that is not fine, |g| ≤ 1_coarse |f| + |f - g|
  have hptw : ∀ k ∈ (univ.filter (fun k => smallCell (pt n (I n ω)) γ k
        ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty))ᶜ, ∀ y ∈ pt n (I n ω) k,
      |g y| ≤ (coarse (pt n (I n ω)) γ).indicator (fun y => |f y|) y + |f y - g y| := by
    intro k hk y hy
    have hkG : ¬ (smallCell (pt n (I n ω)) γ k ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty) := by
      intro h
      exact (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
    by_cases hs : smallCell (pt n (I n ω)) γ k
    · have hyK : y ∉ tsupport g := fun hyK => hkG ⟨hs, y, hy, hyK⟩
      have hg0 : g y = 0 := Function.notMem_support.mp (fun h => hyK (subset_tsupport g h))
      rw [hg0, abs_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) (abs_nonneg _)
    · have hyc : y ∈ coarse (pt n (I n ω)) γ := by
        first
        | exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨mem_univ k, hs⟩, hy⟩)
        | exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨mem_univ k, hs⟩, hy⟩)
      rw [Set.indicator_of_mem hyc]
      exact hgf y
  have hGc : ∑ k ∈ (univ.filter (fun k => smallCell (pt n (I n ω)) γ k
        ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty))ᶜ, ∫ y in pt n (I n ω) k, |g y| ∂ν
      ≤ (P (coarse (pt n (I n ω)) γ)).toReal + ∫ y, |f y - g y| ∂ν := by
    have hφi : Integrable (fun y => (coarse (pt n (I n ω)) γ).indicator (fun y => |f y|) y + |f y - g y|) ν :=
      hIc.add K1
    calc _ ≤ ∑ k ∈ (univ.filter (fun k => smallCell (pt n (I n ω)) γ k
              ∧ (pt n (I n ω) k ∩ tsupport g).Nonempty))ᶜ,
            ∫ y in pt n (I n ω) k, ((coarse (pt n (I n ω)) γ).indicator (fun y => |f y|) y + |f y - g y|) ∂ν :=
          Finset.sum_le_sum (fun k hk => setIntegral_mono_on hgi.abs.integrableOn hφi.integrableOn
            (hm n (I n ω) k) (fun y hy => hptw k hk y hy))
      _ ≤ ∫ y, ((coarse (pt n (I n ω)) γ).indicator (fun y => |f y|) y + |f y - g y|) ∂ν :=
          ProveDog.DecisionTheory.VC.HistogramDensity.sum_setIntegral_le ν (pt n (I n ω)) (hm n (I n ω))
            (hdisj n (I n ω)) hφi
            (fun y => add_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) (abs_nonneg _)) _
      _ = (P (coarse (pt n (I n ω)) γ)).toReal + ∫ y, |f y - g y| ∂ν := by
          rw [integral_add hIc K1, integral_indicator hcm, hcf]
  -- the uncovered region lies in the coarse region
  have hUc : ∫ y in (⋃ k, pt n (I n ω) k)ᶜ, |g y| ∂ν
      ≤ (P (coarse (pt n (I n ω)) γ)).toReal + ∫ y, |f y - g y| ∂ν := by
    have h1 : ∫ y in (⋃ k, pt n (I n ω) k)ᶜ, |g y| ∂ν
        ≤ ∫ y in (⋃ k, pt n (I n ω) k)ᶜ, (|f y| + |f y - g y|) ∂ν :=
      setIntegral_mono hgi.abs.integrableOn (Integrable.add hf.abs.integrableOn K1.integrableOn)
        (fun y => hgf y)
    rw [integral_add hf.abs.integrableOn K1.integrableOn] at h1
    have h2 : ∫ y in (⋃ k, pt n (I n ω) k)ᶜ, |f y| ∂ν ≤ ∫ y in coarse (pt n (I n ω)) γ, |f y| ∂ν :=
      setIntegral_mono_set hf.abs.integrableOn (Filter.Eventually.of_forall (fun y => abs_nonneg _))
        (by
          first
          | exact Filter.Eventually.of_forall (fun _ hx => Set.subset_union_right hx)
          | exact Filter.Eventually.of_forall (fun _ hx => Or.inr hx)
          | exact ae_of_all _ (fun _ hx => Set.mem_union_right _ hx))
    have h3 : ∫ y in (⋃ k, pt n (I n ω) k)ᶜ, |f y - g y| ∂ν ≤ ∫ y, |f y - g y| ∂ν :=
      setIntegral_le_integral K1 (Filter.Eventually.of_forall (fun y => abs_nonneg _))
    linarith
  -- the deviation term
  have hpd : partDev P (pt n) (I n ω) (firstN ξ n ω) / n ≤ ε / 20 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn0), mul_comm]
    exact hdev (I n ω)
  have hδG := mul_le_mul_of_nonneg_left hGV hδ0.le
  have hnn : 0 ≤ ∫ y, |f y - histo ν (pt n (I n ω)) (fun k => cnt (pt n (I n ω) k) (firstN ξ n ω) / n) y| ∂ν :=
    integral_nonneg (fun y => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hcl := hcoarse.le
  linarith

end ProveDog.DecisionTheory.VC.HistogramConsistency

#print axioms ProveDog.DecisionTheory.VC.HistogramConsistency.integral_abs_sub_histo_le_g
#print axioms ProveDog.DecisionTheory.VC.HistogramConsistency.measurableSet_coarse
#print axioms ProveDog.DecisionTheory.VC.HistogramConsistency.lugosi_nobel_theorem1
