/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyCube
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
public import ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDog.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDog.ProveDog.RegularPaving.Cube
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.DecisionTheory.VC.Trace
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Thm-Consistency and Thm-Coarsen on the book's cube root box: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`toBox`, `ofBox`, `boxHomeo`, `boxCell`, `boxOcell`, `boxPpt`, `bookCmap`, `BookTerminal`) and the
eight theorems `boxHomeo`'s fields need (`toBox_apply`, `ofBox_apply`, `side_half_mul`, `half_side_mul`, `toBox_ofBox`,
`ofBox_toBox`, `continuous_toBox`, `continuous_ofBox`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyCube`, and are cited here, never restated. Each of the 36
results below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyCube`, which this module never imports.

It imports the Statements' own Defs layers and Mathlib files; the proof modules of ConsistencyDinf (`nodeCnt_eq_cnt`,
`exists_sebTerminalD`, `thm_consistency_dinf`), CorCoarsen (`mem_cell_iff`, `mem_oshallow`, `measurableSet_ocell`,
`leafLab_mem`, `disjoint_ppt`, `cover_ppt`, `card_cellTraces_le`, `atDepth_cmap`, `mass_cmap`, `cnt_nonneg_rp`) and
Coarsen (`consistency_of_coarsening`), the three ported in parallel and cited by their frozen Statements names; the
green proof modules of Cube (`measurableSet_cell`, `dist_lt_of_mem`, `small_of_deep`), ThresholdPaving
(`card_leavesOf`) and Trace (`mem_traceOf`), cited by their frozen Statements names, never re-proved; and three tactic
files (`Mathlib.Tactic.Linarith` for `linarith` / `nlinarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`).

THE ROUTE (the source's). The affine bijection `A y = xlo + (s/2)(y + 1)` maps CorCoarsen's cube `[-1,1)^d` onto the
root box, so the book's cells are the images of the cube's cells. Thm-Consistency: ConsistencyDinf's
`thm_consistency_dinf` for `ν.map A⁻¹`, `P.map A⁻¹`, `f ∘ A` and the points `A⁻¹ X_i`, read back by `l1_error_map`.
Thm-Coarsen: Coarsen's `consistency_of_coarsening` on the book's padded cells `boxOcell`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/ConsistencyCube.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.ConsistencyCube`, unchanged). The source's shared namespaces are read at their release
homes, opened exactly as the Statements open them: `VC.RP`'s `box`, `cell`, `measurableSet_cell`, `dist_lt_of_mem`,
`small_of_deep` (the old `VC.RegularPaving`) as `ProveDog.RegularPaving.Cube`'s; `VC.RP`'s `locate`, `mem_cell_iff`,
`ocell`, `odep`, `oshallow`, `mem_oshallow`, `measurableSet_ocell`, `Good`, `sel`, `leafLab`, `leafLab_mem`, `plab`,
`ppt`, `disjoint_ppt`, `cover_ppt`, `card_cellTraces_le`, `cmap`, `atDepth_cmap`, `mass_cmap`, `cnt_nonneg_rp` as
`ProveDog.DecisionTheory.VC.CorCoarsen`'s; `VC`'s `consistency_of_coarsening`, `nodeUnion`, `shallowNodes` as
`ProveDog.DecisionTheory.VC.Coarsen`'s, and `cnt`, `firstN`, `histo`, `cellTraces`, `traceOf`, `mem_traceOf` as
EmpiricalHoeffding's, GlivenkoCantelli's, HistogramDev's, LugosiNobel's and Trace's; `IasCert.L1MDE.ThresholdPaving`'s
`leavesOf`, `card_leavesOf` and `IasCert.L1MDE.CountMap`'s `CountMap`, `AtDepth`, `mass` as the release
`ProveDog.RegularPaving.ThresholdPaving`'s and `ProveDog.RegularPaving.CountMap`'s. Every hypothesis is the statement's
own; no statement's text changes. Where a proof departs from the source's:
- OPEN: the Statements' exact `open` lines, plus one selective `open` of ConsistencyDinf for the three theorems the
  proofs cite (`nodeCnt_eq_cnt`, `exists_sebTerminalD`, `thm_consistency_dinf`; the Statements open `nodeCnt` only).
  `mem_boxCell` and `mem_boxCell_nil` write the source's `RP.box` as `Cube.box`, as the Statements do.
- One private helper, `consistencyCube_pow_le_pow_aux` (`a ≤ b → a ^ n ≤ b ^ n` in `ℝ≥0∞`), holds `volume_le_of_dist`'s
  `pow_le_pow_left₀ zero_le` step, a verbatim copy (renamed) of the green Cube port's private `cube_pow_le_pow_aux`
  and its `first`: the source's step first, then `pow_le_pow_left₀ (by simp)`, `pow_le_pow_left'` and an induction.
- `scale_iff`: the source's two `by_contra` become `by_cases` with `exfalso` (PORT LESSON 2); each direction's source
  steps (`mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `not_le`, `not_lt`, `linarith`) stand first in a
  `first`, against `nlinarith`.
- `dist_lt_of_ofBox`: the coordinate bound `hi` is a `have` with a `first` (the source's `dist_le_pi_dist` with
  `lt_of_le_of_lt`, against `(dist_pi_lt_iff hr).1 h i`, the green Cube's `dist_pi_lt_iff`); the last step is a
  `first` (the source's `abs_mul`, `abs_of_pos`, `mul_lt_mul_of_pos_left`, against `abs_lt` both ways with
  `nlinarith`).
- `cnt_preimage`: the source's `rw [...] <;> rfl` becomes `rw [...]` then `all_goals rfl` (PORT LESSON 5).
- `traceOf_preimage`, `l1_error_map`, `mem_boxCell_nil` and `thm_consistency_book`'s `hP'`: each `simp only [...] <;>
  rfl` ending becomes a `first` (the `simp only` closing with `done`; the `simp only` then `all_goals rfl`), with a
  direct alternative after it in `traceOf_preimage` (`mem_traceOf` both ways), `l1_error_map` (`rfl`, the two counts
  agreeing by unfolding) and `mem_boxCell_nil` (`forall_congr'` with `rw [ha i, hb i, hc]`).
- `cnt_mono`: a `first` (the source's term with `Set.indicator_le_indicator_apply_of_subset`, against a case split
  with the green `Set.indicator_of_mem` / `Set.indicator_of_notMem`).
- `boxOcell_small`, `nodeUnion_subset` (the padding case) and `boxOcell_ne_top`: the source's `simp [boxOcell, ocell]`
  closings stand first in a `first`, against `(h : False).elim` (the padding cell is empty by definition) and, in
  `boxOcell_ne_top`, `measure_empty`; `boxOcell_ne_top`'s two pattern-matching equations become `intro v` and
  `cases v`.
- `disjoint_boxPpt`: the source's term becomes `intro` and a `first` (the source's `Disjoint.preimage`, against
  `Set.disjoint_left` both ways).
- `card_cellTraces_box_le`: the `cellTraces` equation is the port plan's drift fix (sec 6), first: `classical`,
  `unfold cellTraces`, `Finset.filter_congr` with `simp only [boxPpt, traceOf_preimage]`; the source's `ext` and
  `simp only` second, ending `all_goals rfl`.
- `nodeUnion_subset`: `hsel` is a `first` (`unfold sel` with `simp [hS]`, against the source's `if_pos hS`, PORT
  LESSON 8); the source's `simp only [shallowNodes, ...] at hv` moves into a `have hv'` with a `first` (it, against
  `unfold shallowNodes` with `Finset.mem_image` and `Finset.mem_filter`).
- `volume_boxCell_ne_top` and `volume_boxCell_small`: the green Cube port's `volume_cell_ne_top` /
  `volume_cell_small` shape, `first` blocks copied verbatim: the bound is a `have` (`hle`), `pow_le_one₀` against
  `pow_right_anti₀` with `pow_zero`, `ne_top_of_le_ne_top` against `ne_of_lt` with `ENNReal.ofReal_lt_top`,
  `pow_le_of_le_one` against `pow_right_anti₀` with `pow_one`.
- `thm_consistency_book`: `Measure.isProbabilityMeasure_map` is removed at the pin (port plan sec 6), so the instance
  for `P.map A⁻¹` is built first by `Measure.map_apply`, `Set.preimage_univ`, `measure_univ`, the source's term second.
- `thm_coarsen_book`: `Nonempty Ω` is a `have` with a `first` (the source's `nonempty_of_isProbabilityMeasure`, against
  `isEmpty_or_nonempty` with `measure_univ`, `Set.univ_eq_empty_iff`, `measure_empty`); `he` is a `first` (the source's
  `push_cast`, `Real.log_pow`, `ring`, against `Nat.cast_pow` first); `hb`'s `simpa` is a `first` (against
  `rw [mul_zero]`); `hM2'`'s two bounds are `have`s (`hlo`, `hup`), `hup` a `first` (the source's
  `div_le_div_of_nonneg_right`, against `div_eq_mul_inv` with `mul_le_mul_of_nonneg_right` and `inv_nonneg`); the
  source's `Nat.one_le_pow` is the `have hD1` with a `first` (against `Nat.pos_of_ne_zero` with `pow_ne_zero`).
- Every other step is the source's own, unchanged.
Names the proofs rely on, by trust: used by a green release proof module (Cube: `Metric.ediam_le`, `edist_dist`,
`ENNReal.ofReal_le_ofReal`, `Real.volume_pi_le_diam_pow`, `Fintype.card_fin`, `ENNReal.ofReal_pow`, `dist_pi_lt_iff`,
`Real.dist_eq`, `half_pos`, `lt_min`, `min_le_left`, `min_le_right`, `ENNReal.toReal_pos`,
`ENNReal.ofReal_lt_iff_lt_toReal`, `ENNReal.ofReal_lt_top`; GlivenkoCantelli and EmpiricalSLLN: `Measure.map_apply`,
`Measure.map_map`, `Filter.Tendsto.congr`, `filter_upwards`; others: `Set.indicator_of_mem`,
`Set.indicator_of_notMem`, `Set.mem_iUnion`, `Set.mem_iUnion₂`, `Finset.sum_congr`, `Finset.sum_le_sum`,
`Finset.mem_image`, `Finset.mem_filter`, `Finset.mem_univ`, `integral_congr_ae`, `div_nonneg`, `Nat.cast_nonneg`,
`Real.log_pow`, `abs_of_pos`, `MeasurableSet.univ`, `measure_univ`); used by the v4.32 source (`Continuous.measurable`,
`Homeomorph.measurableEmbedding`, `Measure.Regular.map`, `MeasurableEmbedding.map_apply`,
`MeasurableEmbedding.integral_map`, `MeasurableEmbedding.setIntegral_map`, `MeasurableEmbedding.integrable_map_iff`,
`iIndepFun.comp`, `nonempty_of_isProbabilityMeasure`, `Set.preimage_compl`, `Set.compl_subset_compl`,
`measure_mono_null`, `Filter.Eventually.of_forall`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`,
`tendsto_const_nhds`, `Filter.Tendsto.const_mul`, `Nat.one_le_pow`, `Disjoint.preimage`, `dist_le_pi_dist`, `abs_mul`,
`mul_lt_mul_of_pos_left`, `mul_le_mul_of_nonneg_left`, `div_le_div_of_nonneg_right`,
`Set.indicator_le_indicator_apply_of_subset`); read under the v4.32 Mathlib only, standing only as later `first`
alternatives (`abs_lt`, `Set.disjoint_left`, `forall_congr'`, `isEmpty_or_nonempty`, `Set.univ_eq_empty_iff`,
`ENNReal.zero_ne_top`, `Nat.cast_pow`, `div_eq_mul_inv`, `mul_le_mul_of_nonneg_right`, `inv_nonneg`,
`pow_le_pow_left'`, and the removed `Measure.isProbabilityMeasure_map`); and `Finset.filter_congr`,
`Set.preimage_univ` (the port plan's drift fixes, sec 6). `not_le`, `not_lt`, `nlinarith` and `abs_lt` appear only in
`scale_iff` / `dist_lt_of_ofBox` (the first two as the source's names, the last two only in later alternatives).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ConsistencyCube

open MeasureTheory ProbabilityTheory Filter Topology
open ProveDog.RegularPaving ProveDog.RegularPaving.Cube ProveDog.DecisionTheory.VC.CorCoarsen
  ProveDog.DecisionTheory.VC.Coarsen ProveDog.DecisionTheory.VC.EmpiricalHoeffding
  ProveDog.DecisionTheory.VC.GlivenkoCantelli ProveDog.DecisionTheory.VC.HistogramDev
  ProveDog.DecisionTheory.VC.LugosiNobel ProveDog.DecisionTheory.VC.Trace
open ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.ConsistencyDinf (nodeCnt)
open scoped ENNReal

open ProveDog.DecisionTheory.L1MDE.ConsistencyDinf (nodeCnt_eq_cnt exists_sebTerminalD thm_consistency_dinf)

/-! ### Helpers (private to this proof module) -/

/-- `a ≤ b → a ^ n ≤ b ^ n` in `ℝ≥0∞` (the source's `pow_le_pow_left₀ zero_le` step of `volume_le_of_dist`; the green
Cube port's `cube_pow_le_pow_aux`, copied). -/
private theorem consistencyCube_pow_le_pow_aux {a b : ENNReal} (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  first
  | exact pow_le_pow_left₀ zero_le hab n
  | exact pow_le_pow_left₀ (by simp) hab n
  | exact pow_le_pow_left' hab n
  | (induction n with
     | zero => exact le_of_eq (by rw [pow_zero, pow_zero])
     | succ n ih =>
       rw [pow_succ, pow_succ]
       exact mul_le_mul' ih hab)

/-! ### The affine bijection `A y = xlo + (s/2)(y + 1)` from `[-1,1)^d` onto the cube root box -/

section Affine

variable {d : ℕ}

/-- For every corner `xlo`, every side `s ≠ 0` and every function `g : ℝ^d → ℝ`, composing `g ∘ A` with `A⁻¹` gives
back `g`: `(g ∘ toBox xlo s) ∘ ofBox xlo s = g`. -/
theorem comp_toBox_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (g : (Fin d → ℝ) → ℝ) :
    (fun y => g (toBox xlo s y)) ∘ ofBox xlo s = g := by
  funext x
  show g (toBox xlo s (ofBox xlo s x)) = g x
  rw [toBox_ofBox xlo hs x]

/-- `A⁻¹ = ofBox xlo s` is measurable, for every corner `xlo` and every real `s`. -/
theorem measurable_ofBox (xlo : Fin d → ℝ) (s : ℝ) : Measurable (ofBox xlo s) :=
  (continuous_ofBox xlo s).measurable

/-- For a side `s ≠ 0`, the homeomorphism `boxHomeo xlo hs`, as a function, is `A⁻¹ = ofBox xlo s`. -/
theorem coe_boxHomeo (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) : ⇑(boxHomeo xlo hs) = ofBox xlo s := rfl

/-- For a side `s ≠ 0`, `A⁻¹ = ofBox xlo s` is a measurable embedding of `ℝ^d` into itself. -/
theorem measurableEmbedding_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) : MeasurableEmbedding (ofBox xlo s) := by
  have h := (boxHomeo xlo hs).measurableEmbedding
  rwa [coe_boxHomeo] at h

/-- One coordinate of `A` with scale `c = s/2 > 0`: `u ∈ [a, a + w)` iff
`x0 + c(u + 1) ∈ [x0 + c(a + 1), x0 + c(a + 1) + c w)`. -/
theorem scale_iff {c a w u x0 : ℝ} (hc : 0 < c) :
    (a ≤ u ∧ u < a + w) ↔ (x0 + c * (a + 1) ≤ x0 + c * (u + 1) ∧ x0 + c * (u + 1) < x0 + c * (a + 1) + c * w) := by
  constructor
  · rintro ⟨h1, h2⟩
    first
    | (have e1 := mul_le_mul_of_nonneg_left h1 hc.le
       have e2 := mul_lt_mul_of_pos_left h2 hc
       constructor <;> linarith)
    | (constructor <;> nlinarith)
  · rintro ⟨h1, h2⟩
    constructor
    · by_cases hn : a ≤ u
      · exact hn
      · exfalso
        first
        | (have e := mul_lt_mul_of_pos_left (not_le.1 hn) hc
           linarith)
        | nlinarith
    · by_cases hn : u < a + w
      · exact hn
      · exfalso
        first
        | (have e := mul_le_mul_of_nonneg_left (not_lt.1 hn) hc.le
           linarith)
        | nlinarith

/-- `A` scales distances by `s/2`: if `A⁻¹ y` and `A⁻¹ z` are closer than `r`, then `y` and `z` are closer than
`(s/2) r` (the sup metric). -/
theorem dist_lt_of_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {y z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (h : dist (ofBox xlo s y) (ofBox xlo s z) < r) : dist y z < s / 2 * r := by
  have hs2 : 0 < s / 2 := half_pos hs
  rw [dist_pi_lt_iff (mul_pos hs2 hr)]
  intro i
  have hi : dist (ofBox xlo s y i) (ofBox xlo s z i) < r := by
    first
    | exact lt_of_le_of_lt (dist_le_pi_dist (ofBox xlo s y) (ofBox xlo s z) i) h
    | exact (dist_pi_lt_iff hr).1 h i
  rw [Real.dist_eq] at hi ⊢
  have e : y i - z i = s / 2 * (ofBox xlo s y i - ofBox xlo s z i) := by
    rw [ofBox_apply, ofBox_apply]
    calc y i - z i = s / 2 * (2 / s) * (y i - z i) := by rw [side_half_mul hs.ne', one_mul]
      _ = s / 2 * (2 / s * (y i - xlo i) - 1 - (2 / s * (z i - xlo i) - 1)) := by ring
  rw [e]
  first
  | (rw [abs_mul, abs_of_pos hs2]
     exact mul_lt_mul_of_pos_left hi hs2)
  | (obtain ⟨hi1, hi2⟩ := abs_lt.1 hi
     refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith)

/-- Counting the points of `e⁻¹ C` is counting the images in `C`. -/
theorem cnt_preimage {n : ℕ} (e : (Fin d → ℝ) → Fin d → ℝ) (C : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) :
    cnt (e ⁻¹' C) x = cnt C (fun j => e (x j)) := by
  unfold cnt
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : e (x j) ∈ C
  · have h' : x j ∈ e ⁻¹' C := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    all_goals rfl
  · have h' : x j ∉ e ⁻¹' C := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-- The trace of `e⁻¹ C` on a sample is the trace of `C` on the images. -/
theorem traceOf_preimage {n : ℕ} (e : (Fin d → ℝ) → Fin d → ℝ) (C : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) :
    traceOf (e ⁻¹' C) x = traceOf C (fun j => e (x j)) := by
  ext j
  first
  | (simp only [mem_traceOf, Set.mem_preimage]; done)
  | (simp only [mem_traceOf, Set.mem_preimage]
     all_goals rfl)
  | exact ⟨fun h => mem_traceOf.2 (mem_traceOf.1 h), fun h => mem_traceOf.2 (mem_traceOf.1 h)⟩

/-- Counting is monotone in the set: if `C ⊆ C'`, then `cnt C x ≤ cnt C' x` for every sample `x` of `n` points of
`ℝ^d`. -/
theorem cnt_mono {n : ℕ} {C C' : Set (Fin d → ℝ)} (h : C ⊆ C') (x : Fin n → Fin d → ℝ) : cnt C x ≤ cnt C' x := by
  unfold cnt
  first
  | exact Finset.sum_le_sum fun j _ => Set.indicator_le_indicator_apply_of_subset h zero_le_one
  | (refine Finset.sum_le_sum fun j _ => ?_
     by_cases hx : x j ∈ C
     · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h hx)]
       all_goals exact le_refl _
     · rw [Set.indicator_of_notMem hx]
       by_cases hx' : x j ∈ C'
       · rw [Set.indicator_of_mem hx']
         exact zero_le_one
       · rw [Set.indicator_of_notMem hx']
         all_goals exact le_refl _)

/-- **The histogram is carried by a measurable embedding**: the histogram of the cells `A` for the pushed measure, at
`e z`, is the histogram of the cells `e⁻¹ A` for the original measure, at `z`. -/
theorem histo_map_apply {e : (Fin d → ℝ) → Fin d → ℝ} (he : MeasurableEmbedding e) (ν : Measure (Fin d → ℝ))
    {m : ℕ} (A : Fin m → Set (Fin d → ℝ)) (c : Fin m → ℝ) (z : Fin d → ℝ) :
    histo (ν.map e) A c (e z) = histo ν (fun k => e ⁻¹' A k) c z := by
  unfold histo
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show (A k).indicator (fun _ => c k / ((ν.map e) (A k)).toReal) (e z)
    = (e ⁻¹' A k).indicator (fun _ => c k / (ν (e ⁻¹' A k)).toReal) z
  rw [he.map_apply]
  by_cases h : e z ∈ A k
  · have h' : z ∈ e ⁻¹' A k := h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : z ∉ e ⁻¹' A k := h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- **The `L_1` error is invariant under `A`**: the error of the density `f ∘ A` against the histogram of the cells `A`,
with counts of the points `A⁻¹ x`, for the pushed-back measure `ν.map A⁻¹`, is the error of `f` against the histogram of
the cells `A⁻¹ ⁻¹' A k = A '' A k`, with counts of the points `x`, for `ν` (change of variables,
`MeasurableEmbedding.integral_map`). -/
theorem l1_error_map (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (ν : Measure (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    {m n : ℕ} (A : Fin m → Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) :
    ∫ y, |f (toBox xlo s y) - histo (ν.map (ofBox xlo s)) A
        (fun k => cnt (A k) (fun j => ofBox xlo s (x j)) / n) y| ∂(ν.map (ofBox xlo s))
      = ∫ z, |f z - histo ν (fun k => ofBox xlo s ⁻¹' A k)
        (fun k => cnt (ofBox xlo s ⁻¹' A k) x / n) z| ∂ν := by
  rw [(measurableEmbedding_ofBox xlo hs).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show |f (toBox xlo s (ofBox xlo s z)) - histo (ν.map (ofBox xlo s)) A
      (fun k => cnt (A k) (fun j => ofBox xlo s (x j)) / n) (ofBox xlo s z)|
    = |f z - histo ν (fun k => ofBox xlo s ⁻¹' A k) (fun k => cnt (ofBox xlo s ⁻¹' A k) x / n) z|
  rw [toBox_ofBox xlo hs z, histo_map_apply (measurableEmbedding_ofBox xlo hs)]
  first
  | (simp only [cnt_preimage]; done)
  | (simp only [cnt_preimage]
     all_goals rfl)
  | rfl

/-- A set whose points are closer than `γ` has volume at most `γ^d` (Cube's `volume_cell_le_of_dist`, for any
set; Mathlib's `Real.volume_pi_le_diam_pow`). -/
theorem volume_le_of_dist {S : Set (Fin d → ℝ)} {γ : ℝ} (hγ : 0 < γ) (h : ∀ y ∈ S, ∀ z ∈ S, dist y z < γ) :
    volume S ≤ ENNReal.ofReal (γ ^ d) := by
  have hdiam : Metric.ediam S ≤ ENNReal.ofReal γ :=
    Metric.ediam_le (fun y hy z hz => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (h y hy z hz).le)
  calc volume S ≤ Metric.ediam S ^ Fintype.card (Fin d) := Real.volume_pi_le_diam_pow _
    _ = Metric.ediam S ^ d := by rw [Fintype.card_fin]
    _ ≤ ENNReal.ofReal γ ^ d := consistencyCube_pow_le_pow_aux hdiam d
    _ = ENNReal.ofReal (γ ^ d) := (ENNReal.ofReal_pow hγ.le d).symm

end Affine

variable {d : ℕ} [NeZero d]

/-! ### The book's cells of the cube root box -/

/-- Every book cell `boxCell xlo s q` is measurable, for every corner `xlo`, every real `s` and every label `q`. -/
theorem measurableSet_boxCell (xlo : Fin d → ℝ) (s : ℝ) (q : List Bool) : MeasurableSet (boxCell xlo s q) :=
  measurable_ofBox xlo s (measurableSet_cell q)

/-- Every padded book cell `boxOcell xlo s v` (the empty set for `v = none`) is measurable, for every corner `xlo` and
every real `s`. -/
theorem measurableSet_boxOcell (xlo : Fin d → ℝ) (s : ℝ) (v : Option (List Bool)) :
    MeasurableSet (boxOcell xlo s v) :=
  measurable_ofBox xlo s (measurableSet_ocell v)

/-- Every cell `boxPpt xlo s m I j` of the partition of `I` on the cube root box is measurable, for every corner
`xlo`, every real `s`, every number `m` of cells, every finite set `I` of labels and every index `j`. -/
theorem measurableSet_boxPpt (xlo : Fin d → ℝ) (s : ℝ) (m : ℕ) (I : Finset (List Bool)) (j : Fin m) :
    MeasurableSet (boxPpt xlo s m I j) :=
  measurable_ofBox xlo s (measurableSet_ocell (plab m I j))

/-- **`A` maps the cells of `[-1,1)^d` onto the book's cells**: `boxCell q = A '' cell q`. -/
theorem boxCell_eq_image (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (q : List Bool) :
    boxCell xlo s q = toBox xlo s '' cell (d := d) q := by
  ext x
  constructor
  · intro hx
    exact ⟨ofBox xlo s x, hx, toBox_ofBox xlo hs x⟩
  · rintro ⟨y, hy, rfl⟩
    show ofBox xlo s (toBox xlo s y) ∈ cell (d := d) q
    rw [ofBox_toBox xlo hs y]
    exact hy

/-- **The book's cells, explicitly** (Dfn-RP on the cube root box): the cell of `q` is the half-open box with lower
corner `xlo + (s/2)((box q).1 + 1)` and widths `(s/2)(box q).2 = s 2^(-nsplit)` (RegularPaving's `width_eq`), the
regular scheme's box of `q` (midpoint bisection, the axes round-robin, which is the first-widest rule on a cube). -/
theorem mem_boxCell (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (q : List Bool) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s q ↔ ∀ i, xlo i + s / 2 * ((Cube.box q).1 i + 1) ≤ x i ∧
      x i < xlo i + s / 2 * ((Cube.box q).1 i + 1) + s / 2 * (Cube.box q).2 i := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hx : ∀ i, x i = xlo i + s / 2 * (ofBox xlo s x i + 1) := fun i =>
    (congrFun (toBox_ofBox xlo hs.ne' x) i).symm
  show (∀ i, (Cube.box q).1 i ≤ ofBox xlo s x i ∧ ofBox xlo s x i < (Cube.box q).1 i + (Cube.box q).2 i) ↔ _
  constructor
  · intro h i
    have h' := (scale_iff (x0 := xlo i) hs2).1 (h i)
    rwa [← hx i] at h'
  · intro h i
    refine (scale_iff (x0 := xlo i) hs2).2 ?_
    rw [← hx i]
    exact h i

/-- **The book's root cell is the cube root box** `[xlo_1, xlo_1 + s) x ... x [xlo_d, xlo_d + s)`. -/
theorem mem_boxCell_nil (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s [] ↔ ∀ i, xlo i ≤ x i ∧ x i < xlo i + s := by
  rw [mem_boxCell xlo hs]
  have ha : ∀ i, xlo i + s / 2 * ((Cube.box (d := d) []).1 i + 1) = xlo i := fun i => by
    first
    | (show xlo i + s / 2 * (-1 + 1) = xlo i
       ring)
    | (simp [Cube.box]; done)
  have hb : ∀ i, (Cube.box (d := d) []).2 i = 2 := fun _ => by
    first
    | rfl
    | (simp [Cube.box]; done)
  have hc : s / 2 * 2 = s := by ring
  first
  | (simp only [ha, hb, hc]; done)
  | (simp only [ha, hb, hc]
     all_goals rfl)
  | exact forall_congr' fun i => by rw [ha i, hb i, hc]

/-- **Labels go to labels**: a point lies in the book's cell of `q` exactly when it lies in the root box and `q` is the
depth-`|q|` label of its image under `A⁻¹` (CorCoarsen's `mem_cell_iff`). -/
theorem mem_boxCell_iff (xlo : Fin d → ℝ) (s : ℝ) (q : List Bool) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s q ↔ x ∈ boxCell xlo s [] ∧ q = locate (ofBox xlo s x) q.length :=
  mem_cell_iff q (ofBox xlo s x)

/-- **The book's deep cells are small** (Lem-Aspect (iv) on the cube root box, through RegularPaving's `small_of_deep`).
-/
theorem boxCell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y ∈ boxCell xlo s q, ∀ z ∈ boxCell xlo s q, dist y z < γ := by
  intro γ hγ
  have hr : 0 < 2 / s * γ := mul_pos (div_pos two_pos hs) hγ
  obtain ⟨k, hk⟩ := small_of_deep (d := d) (2 / s * γ) hr
  refine ⟨k, fun q hq y hy z hz => ?_⟩
  have h := dist_lt_of_ofBox xlo hs hr (hk q hq (ofBox xlo s y) hy (ofBox xlo s z) hz)
  rwa [← mul_assoc, side_half_mul hs.ne', one_mul] at h

/-- For a side `s > 0`, the deep padded book cells are small: for every `γ > 0` there is a depth `k` such that, for
every `v` with `k ≤ odep v`, any two points of `boxOcell xlo s v` are at distance less than `γ`. -/
theorem boxOcell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : ∀ γ > 0, ∃ k, ∀ v, k ≤ odep v →
    ∀ y ∈ boxOcell xlo s v, ∀ z ∈ boxOcell xlo s v, dist y z < γ := by
  intro γ hγ
  obtain ⟨k, hk⟩ := boxCell_small xlo hs γ hγ
  refine ⟨k, fun v hv y hy z hz => ?_⟩
  cases v with
  | none =>
    first
    | (simp [boxOcell, ocell] at hy; done)
    | exact (hy : False).elim
  | some q => exact hk q hv y hy z hz

/-- If every book cell `boxCell xlo s q` has finite `ν`-measure, then so has every padded book cell:
`ν (boxOcell xlo s v) ≠ ∞` for every `v`. -/
theorem boxOcell_ne_top (xlo : Fin d → ℝ) (s : ℝ) (ν : Measure (Fin d → ℝ))
    (hcellfin : ∀ q, ν (boxCell xlo s q) ≠ ∞) : ∀ v, ν (boxOcell xlo s v) ≠ ∞ := by
  intro v
  cases v with
  | none =>
    first
    | (simp [boxOcell, ocell]; done)
    | (rw [show boxOcell xlo s none = (∅ : Set (Fin d → ℝ)) from rfl, measure_empty]
       exact ENNReal.zero_ne_top)
  | some q => exact hcellfin q

/-- The cells of a partition of the cube root box are disjoint (CorCoarsen's `disjoint_ppt`, carried by `A`). -/
theorem disjoint_boxPpt (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    Pairwise (Function.onFun Disjoint (boxPpt xlo s m I)) := by
  intro j j' hjj'
  have h := disjoint_ppt (d := d) hm1 I hjj'
  first
  | exact Disjoint.preimage (ofBox xlo s) h
  | exact Set.disjoint_left.2 fun y hy hy' =>
      Set.disjoint_left.1 h (show ofBox xlo s y ∈ ppt (d := d) m I j from hy) hy'

/-- The cells of a partition cover the cube root box (CorCoarsen's `cover_ppt`, carried by `A`). -/
theorem boxCell_subset_iUnion (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    boxCell xlo s [] ⊆ ⋃ j, boxPpt xlo s m I j := by
  intro x hx
  obtain ⟨j, hj⟩ :=
    Set.mem_iUnion.1 (cover_ppt (d := d) hm1 I (show ofBox xlo s x ∈ cell (d := d) [] from hx))
  exact Set.mem_iUnion.2 ⟨j, hj⟩

/-- **Condition (b) on the cube root box**: the partitions have at most `8^m` labelled traces on any sample
(CorCoarsen's `card_cellTraces_le` on the images). -/
theorem card_cellTraces_box_le (xlo : Fin d → ℝ) (s : ℝ) {m n : ℕ} (hm1 : 1 ≤ m) (x : Fin n → Fin d → ℝ) :
    (cellTraces (fun I : Finset (List Bool) => boxPpt xlo s m I) x).card ≤ 8 ^ m := by
  have h : cellTraces (fun I : Finset (List Bool) => boxPpt xlo s m I) x
      = cellTraces (fun I : Finset (List Bool) => ppt (d := d) m I) (fun j => ofBox xlo s (x j)) := by
    first
    | (classical
       unfold cellTraces
       exact Finset.filter_congr (fun t _ => by simp only [boxPpt, traceOf_preimage]))
    | (ext τ
       simp only [cellTraces, Finset.mem_filter, Finset.mem_univ, true_and, boxPpt, traceOf_preimage]
       all_goals rfl)
  rw [h]
  exact card_cellTraces_le hm1 _

/-- The padded shallow cells of the partition of a tree `S` with at most `m` leaves lie in the union of the book's cells
of the leaves of depth `< k` (the book's `U_n`). -/
theorem nodeUnion_subset (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} {S : Finset (List Bool)} (hS : Good m S) (k : ℕ) :
    nodeUnion (boxOcell xlo s) (shallowNodes odep (plab m S) k)
      ⊆ ⋃ u ∈ (leavesOf S).filter (fun u => u.length < k), boxCell xlo s u := by
  have hsel : sel m S = S := by
    first
    | (unfold sel
       simp [hS]
       done)
    | exact if_pos hS
  intro y hy
  unfold nodeUnion at hy
  obtain ⟨v, hv, hyv⟩ := Set.mem_iUnion₂.1 hy
  have hv' : ∃ j, odep (plab m S j) < k ∧ plab m S j = v := by
    first
    | (simp only [shallowNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
       exact hv)
    | (unfold shallowNodes at hv
       obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 hv
       exact ⟨j, (Finset.mem_filter.1 hj).2, hjv⟩)
  obtain ⟨j, hjk, rfl⟩ := hv'
  rcases h : plab m S j with _ | u
  · rw [h] at hyv
    first
    | (simp [boxOcell, ocell] at hyv; done)
    | exact (hyv : False).elim
  · rw [h] at hjk hyv
    have hl : leafLab (sel m S) j.1 = some u := h
    rw [hsel] at hl
    exact Set.mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨leafLab_mem hl, hjk⟩, hyv⟩

/-- **Every book cell has finite volume.** -/
theorem volume_boxCell_ne_top (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (q : List Bool) :
    volume (boxCell xlo s q) ≠ ∞ := by
  have hle : volume (boxCell xlo s q) ≤ ENNReal.ofReal ((s / 2 * 2) ^ d) := by
    refine volume_le_of_dist (γ := s / 2 * 2) (mul_pos (half_pos hs) two_pos) ?_
    intro y hy z hz
    have h1 := dist_lt_of_mem q (y := ofBox xlo s y) (z := ofBox xlo s z) hy hz
    have h2 : (1 / 2 : ℝ) ^ (q.length / d) ≤ 1 := by
      first
      | exact pow_le_one₀ (by norm_num) (by norm_num)
      | (have h3 : (1 / 2 : ℝ) ^ (q.length / d) ≤ (1 / 2 : ℝ) ^ 0 :=
           pow_right_anti₀ (by norm_num) (by norm_num) (Nat.zero_le _)
         rw [pow_zero] at h3
         exact h3)
    exact dist_lt_of_ofBox xlo hs two_pos (by linarith)
  first
  | exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  | exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)

/-- **Lebesgue measure satisfies `hνsmall` on the book's cells**: the deep cells have small volume (Cube's
`volume_cell_small`, on the cube root box). -/
theorem volume_boxCell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → volume (boxCell xlo s q) < δ := by
  intro δ hδ
  obtain ⟨γ, hγ, hγδ⟩ : ∃ γ : ℝ, 0 < γ ∧ ENNReal.ofReal (γ ^ d) < δ := by
    by_cases htop : δ = ⊤
    · refine ⟨1, one_pos, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      have hm0 : 0 < min (1 / 2 : ℝ) (δ.toReal / 4) := lt_min (by norm_num) (div_pos hδr (by norm_num))
      refine ⟨min (1 / 2 : ℝ) (δ.toReal / 4), hm0, ?_⟩
      have hm1 := min_le_left (1 / 2 : ℝ) (δ.toReal / 4)
      have hm2 := min_le_right (1 / 2 : ℝ) (δ.toReal / 4)
      have hpow : (min (1 / 2 : ℝ) (δ.toReal / 4)) ^ d ≤ min (1 / 2 : ℝ) (δ.toReal / 4) := by
        first
        | exact pow_le_of_le_one (by linarith) (by linarith) (NeZero.ne d)
        | (have h1d : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
           have h3 : (min (1 / 2 : ℝ) (δ.toReal / 4)) ^ d ≤ (min (1 / 2 : ℝ) (δ.toReal / 4)) ^ 1 :=
             pow_right_anti₀ (by linarith) (by linarith) h1d
           rw [pow_one] at h3
           exact h3)
      rw [ENNReal.ofReal_lt_iff_lt_toReal (pow_nonneg (by linarith) d) htop]
      linarith
  obtain ⟨k, hk⟩ := boxCell_small xlo hs γ hγ
  exact ⟨k, fun q hq => lt_of_le_of_lt (volume_le_of_dist hγ (hk q hq)) hγδ⟩

/-! ### The book's counts, and SEBTreeMC on the cube root box -/

/-- **The count table counts the book's cells**: for points in the root box and `|u| <= D`, `mass = #(u)`, the number of
points in the book's cell of `u` (CorCoarsen's `mass_cmap`). -/
theorem mass_bookCmap {n D : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ)
    (hx : ∀ j, x j ∈ boxCell xlo s []) {u : List Bool} (hu : u.length ≤ D) :
    ((mass (bookCmap xlo s D x) u : ℕ) : ℝ) = cnt (boxCell xlo s u) x :=
  (mass_cmap (fun j => ofBox xlo s (x j)) hx hu).trans (cnt_preimage (ofBox xlo s) (cell (d := d) u) x).symm

/-- With no depth cap, the all-depth counts are the book's cell counts (ConsistencyDinf's `nodeCnt_eq_cnt`). -/
theorem nodeCnt_box_eq_cnt {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ)
    (hx : ∀ j, x j ∈ boxCell xlo s []) (u : List Bool) :
    ((nodeCnt (fun j => ofBox xlo s (x j)) u : ℕ) : ℝ) = cnt (boxCell xlo s u) x :=
  (nodeCnt_eq_cnt (fun j => ofBox xlo s (x j)) hx u).trans (cnt_preimage (ofBox xlo s) (cell (d := d) u) x).symm

/-- A terminal state exists for every depth cap (`thm_consistency_book`'s `hT` is instantiable). -/
theorem exists_bookTerminal {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ) {cap mbar : ℕ}
    (hmbar : 1 ≤ mbar) (Dopt : Option ℕ) : ∃ S, BookTerminal xlo s Dopt cap mbar x S :=
  exists_sebTerminalD (fun j => ofBox xlo s (x j)) hmbar Dopt

/-! ### Thm-Consistency and Thm-Coarsen on the cube root box -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Thm-Consistency on the book's root box** (Sainudiin-Teng 2019, Thm 1; depth cap `D_n ≤ ∞`). The root box is the
cube `[xlo, xlo + s)^d`, any side `s > 0` (the power-of-two cube is `s = 2^k`). Let `X 0, X 1, ...` be i.i.d. with law
`P`, a law on the root box with density `f` with respect to `ν` (a regular measure whose book cells have finite mass
shrinking with depth). For each `n` and `ω` let `T n ω` be the terminal state of a run of SEBTreeMC on the book's counts
of the first `n` points with count limit `cap n`, leaf cap `mbar n` and depth cap `Dn n` (any tie-breaking, either
stop). If `cap n / n -> 0`, `mbar n -> oo`, `mbar n / n -> 0` and `Dn n -> oo` (for every `H`, eventually `Dn n = ∞` or
`Dn n >= H`), the histogram on the book's cells of the leaves of `T n ω` satisfies `int |f - f_n| dν -> 0` almost
surely. Proof: ConsistencyDinf's `thm_consistency_dinf` for `ν.map A⁻¹`, `P.map A⁻¹`, `f ∘ A` and the points `A⁻¹ X_i`,
and `l1_error_map`. -/
theorem thm_consistency_book (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (boxCell xlo s q) ≠ ∞)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (boxCell xlo s q) < δ)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ x, 0 ≤ f x) (hP : ∀ C, MeasurableSet C → (P C).toReal = ∫ x in C, f x ∂ν)
    (hroot : P (boxCell xlo s [])ᶜ = 0)
    (cap mbar : ℕ → ℕ) (Dn : ℕ → Option ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D)
    {X : ℕ → Ω → Fin d → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, BookTerminal xlo s (Dn n) (cap n) (mbar n) (firstN X n ω) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, |f x - histo ν (boxPpt xlo s (mbar n) (T n ω))
        (fun k => cnt (boxPpt xlo s (mbar n) (T n ω) k) (firstN X n ω) / n) x| ∂ν)
      atTop (𝓝 0) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hmeas : Measurable (ofBox xlo s) := measurable_ofBox xlo s
  have hemb : MeasurableEmbedding (ofBox xlo s) := measurableEmbedding_ofBox xlo hs0
  haveI : (ν.map (ofBox xlo s)).Regular := by
    have h : (Measure.map (boxHomeo xlo hs0) ν).Regular := Measure.Regular.map (boxHomeo xlo hs0)
    rwa [coe_boxHomeo] at h
  haveI : IsProbabilityMeasure (P.map (ofBox xlo s)) := by
    first
    | exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    | exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
  -- the cells' masses for the pushed-back measure are the book cells' masses
  have hcellfin' : ∀ q, (ν.map (ofBox xlo s)) (cell (d := d) q) ≠ ∞ := fun q => by
    rw [Measure.map_apply hmeas (measurableSet_cell (d := d) q)]
    exact hcellfin q
  have hνsmall' : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length →
      (ν.map (ofBox xlo s)) (cell (d := d) q) < δ := by
    intro δ hδ
    obtain ⟨k, hk⟩ := hνsmall δ hδ
    refine ⟨k, fun q hq => ?_⟩
    rw [Measure.map_apply hmeas (measurableSet_cell (d := d) q)]
    exact hk q hq
  -- the density `f ∘ A` of the pushed-back law, by change of variables
  have hf' : Integrable (fun y => f (toBox xlo s y)) (ν.map (ofBox xlo s)) := by
    rw [hemb.integrable_map_iff, comp_toBox_ofBox xlo hs0 f]
    exact hf
  have hP' : ∀ C, MeasurableSet C →
      ((P.map (ofBox xlo s)) C).toReal = ∫ y in C, f (toBox xlo s y) ∂(ν.map (ofBox xlo s)) := by
    intro C hC
    rw [Measure.map_apply hmeas hC, hemb.setIntegral_map, hP _ (hmeas hC)]
    first
    | (simp only [toBox_ofBox xlo hs0]; done)
    | (simp only [toBox_ofBox xlo hs0]
       all_goals rfl)
  have hroot' : (P.map (ofBox xlo s)) (cell (d := d) [])ᶜ = 0 := by
    rw [Measure.map_apply hmeas (measurableSet_cell (d := d) []).compl, Set.preimage_compl]
    exact hroot
  -- the points `A⁻¹ X_i`: i.i.d. with the pushed-back law
  have hξ : ∀ i, Measurable (fun ω => ofBox xlo s (X i ω)) := fun i => hmeas.comp (hX i)
  have hind' : iIndepFun (fun i ω => ofBox xlo s (X i ω)) μ := hind.comp (fun _ => ofBox xlo s) (fun _ => hmeas)
  have hlaw' : ∀ i, μ.map (fun ω => ofBox xlo s (X i ω)) = P.map (ofBox xlo s) := fun i => by
    rw [← hlaw i]
    exact (Measure.map_map hmeas (hX i)).symm
  have h := thm_consistency_dinf (ν.map (ofBox xlo s)) hcellfin' hνsmall' (P.map (ofBox xlo s))
    (f := fun y => f (toBox xlo s y)) hf' (fun y => hf0 (toBox xlo s y)) hP' hroot' cap mbar Dn hmbar1 hcap
    hmbar hmbarn hD (ξ := fun i ω => ofBox xlo s (X i ω)) hξ hind' hlaw' T (fun n ω => hT n ω)
  filter_upwards [h] with ω hω
  refine Filter.Tendsto.congr (fun n => ?_) hω
  exact l1_error_map xlo hs0 ν f (ppt (d := d) (mbar n) (T n ω)) (firstN X n ω)

/-- **Thm-Consistency on the book's root box, for Lebesgue measure**, the monograph's setting: `f` is a density with
respect to Lebesgue measure on the cube root box, and the book cells' volumes are finite and shrink with depth
(`volume_boxCell_ne_top`, `volume_boxCell_small`). -/
theorem thm_consistency_book_volume (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x, 0 ≤ f x) (hP : ∀ C, MeasurableSet C → (P C).toReal = ∫ x in C, f x)
    (hroot : P (boxCell xlo s [])ᶜ = 0)
    (cap mbar : ℕ → ℕ) (Dn : ℕ → Option ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D)
    {X : ℕ → Ω → Fin d → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, BookTerminal xlo s (Dn n) (cap n) (mbar n) (firstN X n ω) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, |f x - histo volume (boxPpt xlo s (mbar n) (T n ω))
        (fun k => cnt (boxPpt xlo s (mbar n) (T n ω) k) (firstN X n ω) / n) x|)
      atTop (𝓝 0) :=
  thm_consistency_book xlo hs volume (volume_boxCell_ne_top xlo hs) (volume_boxCell_small xlo hs) P hf hf0 hP hroot
    cap mbar Dn hmbar1 hcap hmbar hmbarn hD hX hind hlaw T hT

/-- **Thm-Coarsen on the book's root box** (consistency by coarsening). The root box is the cube `[xlo, xlo + s)^d`, any
side `s > 0`. Let `X 0, X 1, ...` be i.i.d. with law `P`, a law on the root box with density `f` with respect to `ν` (a
regular measure giving the book's cells finite mass). For each `n` and `ω` let `Rn n ω` be the internal nodes of an RP
of the root box (any function of the outcome: a merge rule applied to the count table, ties broken at random). If (M1)
every `Rn n ω` is a tree with at most `mbar n` leaves and `mbar n / n -> 0`, and (M2) for every `k` the empirical mass
of the book's cells of the leaves of depth `< k` tends to `0` almost surely, then `int |f - f_n| dν -> 0` almost surely,
for the histogram on the book's cells of the leaves of `Rn n ω`. Proof: VC.Coarsen's `consistency_of_coarsening` on the
book's cells. -/
theorem thm_coarsen_book (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (boxCell xlo s q) ≠ ∞)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ x, 0 ≤ f x) (hP : ∀ C, MeasurableSet C → (P C).toReal = ∫ x in C, f x ∂ν)
    (hroot : P (boxCell xlo s [])ᶜ = 0)
    (mbar : ℕ → ℕ) (Rn : ℕ → Ω → Finset (List Bool)) (hM1 : ∀ n ω, Good (mbar n) (Rn n ω))
    (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    {X : ℕ → Ω → Fin d → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (⋃ u ∈ (leavesOf (Rn n ω)).filter (fun u => u.length < k),
        boxCell xlo s u) (firstN X n ω) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, |f x - histo ν (boxPpt xlo s (mbar n) (Rn n ω))
        (fun k => cnt (boxPpt xlo s (mbar n) (Rn n ω) k) (firstN X n ω) / n) x| ∂ν)
      atTop (𝓝 0) := by
  -- an RP has a leaf, so (M1) gives `mbar_n >= 1`
  have hne : Nonempty Ω := by
    first
    | exact nonempty_of_isProbabilityMeasure μ
    | (refine (isEmpty_or_nonempty Ω).elim (fun hE => ?_) id
       exfalso
       have h1 : μ Set.univ = 1 := measure_univ
       rw [Set.univ_eq_empty_iff.2 hE, measure_empty] at h1
       exact zero_ne_one h1)
  obtain ⟨ω₀⟩ := hne
  have hmbar1 : ∀ n, 1 ≤ mbar n := fun n => by
    have hL := card_leavesOf (hM1 n ω₀).1
    have h2 := (hM1 n ω₀).2
    omega
  -- (b): log (8^mbar_n) / n -> 0
  have hb : Tendsto (fun n : ℕ => Real.log ((8 ^ mbar n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have he : (fun n : ℕ => Real.log ((8 ^ mbar n : ℕ) : ℝ) / n)
        = fun n : ℕ => Real.log 8 * (((mbar n : ℕ) : ℝ) / n) := by
      funext n
      first
      | (push_cast
         rw [Real.log_pow]
         ring)
      | (rw [Nat.cast_pow, Real.log_pow]
         push_cast
         ring)
    rw [he]
    have hc := hmbarn.const_mul (Real.log 8)
    first
    | simpa using hc
    | (rw [mul_zero] at hc
       exact hc)
  -- (M2) in the padded form
  have hM2' : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion (boxOcell xlo s)
      (shallowNodes odep (plab (mbar n) (Rn n ω)) k)) (firstN X n ω) / n) atTop (𝓝 0) := by
    filter_upwards [hM2] with ω hω k
    have hlo : ∀ n : ℕ, 0 ≤ cnt (nodeUnion (boxOcell xlo s) (shallowNodes odep (plab (mbar n) (Rn n ω)) k))
        (firstN X n ω) / n := fun n => div_nonneg (cnt_nonneg_rp _ _) (Nat.cast_nonneg _)
    have hup : ∀ n : ℕ, cnt (nodeUnion (boxOcell xlo s) (shallowNodes odep (plab (mbar n) (Rn n ω)) k))
        (firstN X n ω) / n ≤ cnt (⋃ u ∈ (leavesOf (Rn n ω)).filter (fun u => u.length < k), boxCell xlo s u)
        (firstN X n ω) / n := by
      intro n
      have hc := cnt_mono (nodeUnion_subset xlo s (hM1 n ω) k) (firstN X n ω)
      first
      | exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
      | (rw [div_eq_mul_inv, div_eq_mul_inv]
         exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (Nat.cast_nonneg _)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hω k)
      (Eventually.of_forall hlo) (Eventually.of_forall hup)
  -- (b)'s count bound is at least one
  have hD1 : ∀ n, 1 ≤ 8 ^ mbar n := fun n => by
    first
    | exact Nat.one_le_pow _ _ (by norm_num)
    | exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  exact consistency_of_coarsening ν (boxOcell xlo s) (measurableSet_boxOcell xlo s) odep oshallow mem_oshallow
    (boxOcell_small xlo hs) (fun n I => boxPpt xlo s (mbar n) I) (fun n I => plab (mbar n) I)
    (fun _ _ _ => rfl) (fun n I j => measurableSet_boxPpt xlo s (mbar n) I j)
    (fun n I => disjoint_boxPpt xlo s (hmbar1 n) I)
    (fun n I j => boxOcell_ne_top xlo s ν hcellfin (plab (mbar n) I j)) P hf hf0 hP
    (fun n I => measure_mono_null (Set.compl_subset_compl.2 (boxCell_subset_iUnion xlo s (hmbar1 n) I)) hroot)
    (fun n => 8 ^ mbar n) (fun n x => card_cellTraces_box_le xlo s (hmbar1 n) x)
    hD1 hmbarn hb hX hind hlaw Rn hM2'

/-- **Thm-Coarsen on the book's root box, for Lebesgue measure** (the book cells' volumes are finite:
`volume_boxCell_ne_top`). -/
theorem thm_coarsen_book_volume (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x, 0 ≤ f x) (hP : ∀ C, MeasurableSet C → (P C).toReal = ∫ x in C, f x)
    (hroot : P (boxCell xlo s [])ᶜ = 0)
    (mbar : ℕ → ℕ) (Rn : ℕ → Ω → Finset (List Bool)) (hM1 : ∀ n ω, Good (mbar n) (Rn n ω))
    (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    {X : ℕ → Ω → Fin d → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (⋃ u ∈ (leavesOf (Rn n ω)).filter (fun u => u.length < k),
        boxCell xlo s u) (firstN X n ω) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, |f x - histo volume (boxPpt xlo s (mbar n) (Rn n ω))
        (fun k => cnt (boxPpt xlo s (mbar n) (Rn n ω) k) (firstN X n ω) / n) x|)
      atTop (𝓝 0) :=
  thm_coarsen_book xlo hs volume (volume_boxCell_ne_top xlo hs) P hf hf0 hP hroot mbar Rn hM1 hmbarn hX hind hlaw hM2

/-- **Thm-Coarsen for a merge rule at depth `D_n`**, as the book states it: `π_n` is the RP returned by a rule applied
to the depth-`D_n` count table of the first `n` points on the book's cells (`bookCmap`); (M1) every RP the rule can
return (on any depth-`D_n` count table) is a tree with at most `mbar_n` leaves. -/
theorem thm_coarsen_book_rule (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (boxCell xlo s q) ≠ ∞)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ x, 0 ≤ f x) (hP : ∀ C, MeasurableSet C → (P C).toReal = ∫ x in C, f x ∂ν)
    (hroot : P (boxCell xlo s [])ᶜ = 0)
    (D mbar : ℕ → ℕ) (rule : ℕ → CountMap → Finset (List Bool))
    (hM1 : ∀ n c, AtDepth (D n) c → Good (mbar n) (rule n c))
    (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    {X : ℕ → Ω → Fin d → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (⋃ u ∈ (leavesOf (rule n (bookCmap xlo s (D n) (firstN X n ω)))).filter
        (fun u => u.length < k), boxCell xlo s u) (firstN X n ω) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, |f x - histo ν (boxPpt xlo s (mbar n) (rule n (bookCmap xlo s (D n) (firstN X n ω))))
        (fun k => cnt (boxPpt xlo s (mbar n) (rule n (bookCmap xlo s (D n) (firstN X n ω))) k)
          (firstN X n ω) / n) x| ∂ν)
      atTop (𝓝 0) :=
  thm_coarsen_book xlo hs ν hcellfin P hf hf0 hP hroot mbar
    (fun n ω => rule n (bookCmap xlo s (D n) (firstN X n ω)))
    (fun n ω => hM1 n _ (atDepth_cmap (D n) (fun j => ofBox xlo s (firstN X n ω j)))) hmbarn hX hind hlaw hM2

end Main

end ProveDog.DecisionTheory.L1MDE.ConsistencyCube

#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.comp_toBox_ofBox
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.measurable_ofBox
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.coe_boxHomeo
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.measurableEmbedding_ofBox
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.scale_iff
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.dist_lt_of_ofBox
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.cnt_preimage
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.traceOf_preimage
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.cnt_mono
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.histo_map_apply
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.l1_error_map
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.volume_le_of_dist
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.measurableSet_boxCell
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.measurableSet_boxOcell
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.measurableSet_boxPpt
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.boxCell_eq_image
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.mem_boxCell
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.mem_boxCell_nil
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.mem_boxCell_iff
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.boxCell_small
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.boxOcell_small
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.boxOcell_ne_top
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.disjoint_boxPpt
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.boxCell_subset_iUnion
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.card_cellTraces_box_le
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.nodeUnion_subset
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.volume_boxCell_ne_top
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.volume_boxCell_small
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.mass_bookCmap
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.nodeCnt_box_eq_cnt
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.exists_bookTerminal
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.thm_consistency_book
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.thm_consistency_book_volume
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.thm_coarsen_book
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.thm_coarsen_book_volume
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyCube.thm_coarsen_book_rule
