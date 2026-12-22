/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorMergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDog.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN
public import ProveDog.ProveDog.RegularPaving.Cube
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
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
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cor-MergeNoG (i), the merge without condition (G) is consistent: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CorMergeNoG. Of the three layers
(definitions, statements, proofs), this is the proof layer. The one definition, `thrStar` (the internal nodes of
`pi*_{D_n}`), lives in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorMergeNoG`, and each theorem below
is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CorMergeNoG`, which this module never imports. It imports the Defs
layers the Statements import (this module's, MergeNoG, CorCoarsen, Cube, Labels, CountMap, ThresholdPaving, Coarsen,
EmpiricalHoeffding, GlivenkoCantelli, HistogramDev) and MergeWalk's; the proof modules of MergeNoG (for `mem_starSet`),
MergeWalk (for `exists_of_mass_pos`, `mass_eq_of_sub`), Labels (for `truncate_length`, `ancOrSelf_refl`,
`ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_truncate`, `enc_bounds`, `enc_injective`), CountMap (for
`le_maxCnt`), ThresholdPaving (for `mass_le_mass_truncate`, `mem_internalSet_iff`, `card_leavesOf`,
`card_internalSet_le`, `mass_eq_apply_of_depth`, `mem_leavesOf`), Cube (for `measurableSet_cell`, `mem_upTo`,
`volume_cell_ne_top`, `volume_cell_small`), EmpiricalSLLN (for `cnt_div_tendsto_all`), and, ported in parallel, Coarsen
(for `consistency_of_coarsening`) and CorCoarsen (for `atDepth_cmap`, `total_cmap`, `mass_cmap`, `leafLab_mem`,
`cnt_nonneg_rp`, `cnt_biUnion_le_rp`, `cell_prob_small`, `measurableSet_ocell`, `mem_oshallow`, `osmall`,
`ocell_ne_top`, `disjoint_ppt`, `cover_ppt`, `card_cellTraces_le`), every one cited by its frozen Statements name, never
re-proved; the Statements' Mathlib files; and four tactic files (`linarith` / `nlinarith`, `norm_num`, `positivity`,
`ring`).

The proof is `CorCoarsen.cor_coarsen`'s with `starSet` in place of `internalSet`: `I*` is ancestor-closed
(`ancClosed_starSet`) and inside `S_#` cut at `D_n` (`starSet_subset`), so `pi*_{D_n}` has at most
`1 + D_n floor(n / (cap_n + 1))` leaves (`card_leaves_starSet_le`); a shallow leaf holds at most `cap_n` points or the
points of one stored cell (`mass_le_maxCnt_of_oneCell`), so the shallow leaves hold at most `2^k (cap_n + M_n)` points
(`shallow_cnt_le_star`); and `M_n / n -> 0` almost surely, since each depth-`D_n` cell lies in its depth-`k` ancestor
(`maxCnt_le_cnt`), the strong law holds for the countably many cells at once (`cnt_div_tendsto_all`), and deep cells
have small probability (`cell_prob_small`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/CorMergeNoG.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.CorMergeNoG`, unchanged). The source's `open ProveDog.DecisionTheory.VC
ProveDog.DecisionTheory.VC.RP` and `IasCert.L1MDE.{Labels, CountMap, ThresholdPaving, PavingCount, MergeNoG}` are read as
the Statements' `open` lines, kept exactly; no further namespace is opened, so MergeWalk's `exists_of_mass_pos` and
`mass_eq_of_sub` and EmpiricalSLLN's `cnt_div_tendsto_all` are cited fully qualified, and the source's
`IasCert.L1MDE.MergeWalk.ancOrSelf_trans` / `ancOrSelf_truncate` / `ancOrSelf_of_truncate_eq` are Labels' (opened). Five
source declarations are not here: `maxCnt` (now CountMap's Defs) and `le_maxCnt` (CountMap), `cell_prob_small`
(CorCoarsen), `volume_cell_le_of_dist`, `volume_cell_ne_top`, `volume_cell_small` (Cube); they are cited at their homes.
`thrStar` is in the Defs layer; this module defines nothing. Every hypothesis is the statement's own; no statement's text
changes; the order is the Statements'. Where a proof departs from the source's:
- `ancClosed_starSet`: the source's `lt_of_lt_of_le` on `ℕ` becomes `Nat.lt_of_lt_of_le`.
- Named implicits: `ancClosed_starSet (cap := cap)` (`card_leaves_starSet_le`, `shallow_star_mass_le`) and
  `shallow_star_mass_le (cap := cap)` (`shallow_cnt_le_star`), so the cap is fixed before the rewrite / cast step.
- `mass_le_maxCnt_of_oneCell`: the inner `rw [hl0 l' hl' hul']` then `exact ancOrSelf_refl l0` in a `first`, against
  the same `rw` closing the goal on its own (`done`), and against `▸` with `ancOrSelf_refl l0`.
- `shallow_star_mass_le`, as the green ThresholdPaving port's `shallow_leaves_mass_le`: `set` becomes `generalize`;
  `by_contra` with `not_le.1` becomes a `Nat.lt_or_ge` split and a `by_cases` on `OneCell`; `norm_num` (for `0 < 2`)
  becomes `omega`; the image-subset step is a `have` (`hsub`); `Nat.mul_le_mul hcard le_rfl` becomes
  `Nat.mul_le_mul_right`.
- `shallow_cnt_le_star`: `hsel` is a `first` (the source's `if_pos hgood`, against `unfold sel` and `simp [hgood]`);
  `h0` is a `first` (the source's `simp [ocell, cnt]`, against `unfold cnt` and `simp [ocell]`); `hsub`'s
  `simp only [shallowNodes, ...] at hv` moves into a new `hv'` with a `first` (against `unfold shallowNodes` with
  `Finset.mem_image.1` and `Finset.mem_filter.1`); its `rw [h] at hjk` moves into a new `hjk'` (against `exact hjk`,
  in case `rcases` already rewrote it); the inline `(by simp)` of `Finset.sum_insert` becomes the `have hnone` with a
  `first` (`simp`, against `Finset.mem_image.1` and `cases` on `some a = none`); the `rw [...]; rfl` ending becomes
  `all_goals rfl` (PORT LESSON 5).
- `maxCnt_le_cnt`: `h1` is a `first` (the source's `unfold maxCnt` and `rw`, against `rw` and `exact hsup`, read up to
  unfolding `maxCnt`); `List.length_replicate ..` is a `first` against `simp`; `h0` is a `first` (the source's
  `simp [maxCnt, hne]`, against `show` of the unfolded `sup`, `rw [hne]` and `rfl`).
- `cor_mergeNoG`: `first` keeps the source's step first and a direct proof after it, each closing its goal on its own
  (PORT LESSON 6), in: `hm1` (`unfold mb` and `omega` against `Nat.le_add_right`); both `hn'` (`exact_mod_cast` against
  `Nat.cast_pos.mpr` with `omega`); `hmb`'s `h2` (`div_le_div_iff₀` and `nlinarith` against `div_le_iff₀`,
  `mul_div_right_comm`, `le_div_iff₀` and `nlinarith`, the steps `div_le_div_iff₀` is proved by); `hmb`'s last step
  (`unfold mb` against `show` of the unfolded leaf bound); `ha`'s `hup` (`simpa using` against `rw [add_zero] at h`);
  `ha`'s nonnegativity, the source's inline `fun n => by positivity`, now the `have hnn` (`positivity` against
  `div_nonneg` with `Nat.cast_nonneg`); `he` (`push_cast`, `Real.log_pow`, `ring` against `Nat.cast_pow`, `Real.log_pow`,
  `Nat.cast_ofNat`, `ring`); `hb`'s last step (`simpa using` against `rw [mul_zero] at h`); `hε2` (`positivity` against
  `half_pos hε`); `hF` (the source's `(Filter.eventually_all_finset _).mpr`, against `rw [Filter.eventually_all_finset]`
  and against its alias `Finset.eventually_all`, as the parallel Coarsen port does); `hM2`'s `hup` (`simpa using`
  against `rw [add_zero, mul_zero] at h`). The source's inline `fun n => Nat.one_le_pow _ _ (by norm_num)` becomes the
  `have h8`, a `first` against `by omega` and against `Nat.pow_le_pow_left` with `Nat.one_pow`.
- `cor_mergeNoG_volume`: the source's term becomes a tactic `first`: the source's term, against the same term after a
  `have` of the instance `(volume : Measure (Fin d → ℝ)).Regular` by
  `Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`.
- Every other step is the source's own proof, unchanged. The names the port relies on are confirmed, in this order of
  trust: used by a green release proof module (`Nat.lt_of_lt_of_le`, `Nat.lt_or_ge`, `Nat.pow_le_pow_right`,
  `Nat.mul_le_mul_right`, `Nat.le_add_right`, `Finset.card_le_card`, `Finset.card_image_of_injective`,
  `Finset.card_range`, `Finset.mem_image`, `Finset.mem_range`, `Finset.mem_filter`, `Finset.sum_le_sum`,
  `Finset.sum_const`, `smul_eq_mul`, `Finset.exists_mem_eq_sup`, `Finset.mem_insert_self`, `Finset.sum_insert`,
  `Finset.sum_le_sum_of_subset_of_nonneg`, `Option.some.inj`, `Nat.cast_sum`, `Nat.cast_nonneg`, `Nat.cast_pos`,
  `Nat.cast_zero`, `Nat.cast_pow`, `zero_add`, `add_zero`, `mul_zero`, `add_div`, `div_nonneg`,
  `div_le_div_of_nonneg_right`, `abs_of_nonneg`, `abs_lt`, `half_pos`, `sub_zero`, `Real.dist_eq`, `Real.log_pow`,
  `Metric.tendsto_atTop`, `Measure.map_apply`, `ae_all_iff`, `Filter.Eventually.and`, `filter_upwards`, `funext`);
  used by the v4.32 source (`div_le_div_iff₀`, `Nat.div_mul_le_self`, `tendsto_one_div_atTop_nhds_zero_nat`,
  `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`,
  `tendsto_const_nhds`, `Filter.Eventually.of_forall`, `Filter.eventually_ge_atTop`,
  `Filter.Tendsto.eventually_ge_atTop`, `Filter.eventually_atTop`, `Filter.eventually_all_finset`,
  `Metric.tendsto_nhds`, `ae_iff`, `Finset.sum_image`, `Finset.mem_insert_of_mem`,
  `Finset.not_nonempty_iff_eq_empty`, `List.length_replicate`, `measure_mono_null`, `Set.compl_subset_compl`,
  `Nat.one_le_pow`, `if_pos`); read under the v4.32 Mathlib only, standing only as later `first` alternatives
  (`Finset.eventually_all`, `Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`). The other names that
  stand only in later alternatives (`Nat.cast_ofNat`, `Nat.pow_le_pow_left`, `Nat.one_pow`, `div_le_iff₀`,
  `le_div_iff₀`, `mul_div_right_comm`) are used by green release proof modules (GDepthBound, VC.Inequality,
  RegularPaving.Numbers, RegularPaving.NeighbourLabels).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.CorMergeNoG

open MeasureTheory ProbabilityTheory Filter Finset Topology
open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Cube ProveDog.DecisionTheory.VC.Coarsen
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli
  ProveDog.DecisionTheory.VC.HistogramDev
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeNoG
open scoped ENNReal Classical

variable {d : ℕ} [NeZero d]

/-! ### `I*` as a tree -/

/-- **`I*` is ancestor-closed**: an ancestor of a node of `I*` is shallower, holds at least its points, and cannot
have all its points in one cell when the node does not. -/
lemma ancClosed_starSet {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) :
    AncClosed (· ∈ starSet D cap c) := by
  intro j u hu
  change u ∈ starSet D cap c at hu
  show truncate j u ∈ starSet D cap c
  rw [mem_starSet hc] at hu ⊢
  obtain ⟨hlen, hcap, hone⟩ := hu
  refine ⟨?_, Nat.lt_of_lt_of_le hcap (mass_le_mass_truncate hc j u), ?_⟩
  · rw [truncate_length]
    omega
  · rintro ⟨l0, hl0⟩
    apply hone
    refine ⟨l0, fun l hl hul => hl0 l hl ?_⟩
    exact ancOrSelf_trans (ancOrSelf_truncate j u) hul

/-- `I*` is part of `S_#` cut at depth `D`. -/
lemma starSet_subset {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) : starSet D cap c ⊆ internalSet cap c D := by
  intro u hu
  rw [mem_starSet hc] at hu
  rw [mem_internalSet_iff hc]
  exact ⟨hu.2.1, hu.1⟩

/-- **(M1) for `pi*_D`**: at most `1 + D floor(n / (cap + 1))` leaves. -/
lemma card_leaves_starSet_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) :
    (leavesOf (starSet D cap c)).card ≤ 1 + D * (total c / (cap + 1)) := by
  rw [card_leavesOf (ancClosed_starSet (cap := cap) hc)]
  have h1 := Finset.card_le_card (starSet_subset (cap := cap) hc)
  have h2 := card_internalSet_le cap c D
  omega

/-! ### The largest cell count, and the shallow leaves of `pi*_D` -/

/-- A node whose points all lie in one stored cell holds at most the largest cell count. -/
lemma mass_le_maxCnt_of_oneCell {D : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label} (h : OneCell c u) :
    mass c u ≤ maxCnt c := by
  obtain ⟨l0, hl0⟩ := h
  by_cases hpos : 0 < mass c u
  · obtain ⟨l, hl, hul⟩ := ProveDog.DecisionTheory.L1MDE.MergeWalk.exists_of_mass_pos hpos
    have hll := hl0 l hl (ancOrSelf_of_truncate_eq hul)
    rw [hll] at hl hul
    have hm : mass c u = mass c l0 :=
      ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_eq_of_sub (ancOrSelf_of_truncate_eq hul)
        (fun l' hl' hul' => by
          first
          | (rw [hl0 l' hl' hul']
             exact ancOrSelf_refl l0)
          | (rw [hl0 l' hl' hul']
             done)
          | exact (hl0 l' hl' hul') ▸ ancOrSelf_refl l0)
    rw [hm, mass_eq_apply_of_depth hc (hc l0 hl)]
    exact le_maxCnt c l0
  · omega

/-- **The shallow leaves of `pi*_D`**: the leaves of depth `< k <= D` hold at most `2^k (cap + M)` points, `M` the
largest cell count; each holds at most `cap` points or the points of one cell. -/
lemma shallow_star_mass_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {k : ℕ} (hk : k ≤ D) :
    ∑ u ∈ (leavesOf (starSet D cap c)).filter (fun u => u.length < k), mass c u ≤ 2 ^ k * (cap + maxCnt c) := by
  generalize hs : (leavesOf (starSet D cap c)).filter (fun u => u.length < k) = s
  have hmass : ∀ u ∈ s, mass c u ≤ cap + maxCnt c := by
    intro u hu
    rw [← hs, Finset.mem_filter, mem_leavesOf (ancClosed_starSet (cap := cap) hc)] at hu
    have hlt : u.length < k := hu.2
    have hnot : u ∉ starSet D cap c := hu.1.1
    rw [mem_starSet hc] at hnot
    rcases Nat.lt_or_ge cap (mass c u) with hm | hm
    · by_cases hone : OneCell c u
      · have := mass_le_maxCnt_of_oneCell hc hone
        omega
      · exact False.elim (hnot ⟨by omega, hm, hone⟩)
    · omega
  have hsub : s.image enc ⊆ Finset.range (2 ^ k) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [Finset.mem_range]
    rw [← hs, Finset.mem_filter] at hu
    have hlen : u.length < k := hu.2
    have hb := (enc_bounds u).2
    have hp : 2 ^ (u.length + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard : s.card ≤ 2 ^ k := by
    rw [← Finset.card_image_of_injective s enc_injective]
    calc (s.image enc).card ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card hsub
      _ = 2 ^ k := Finset.card_range _
  calc ∑ u ∈ s, mass c u ≤ ∑ _u ∈ s, (cap + maxCnt c) := Finset.sum_le_sum hmass
    _ = s.card * (cap + maxCnt c) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ k * (cap + maxCnt c) := Nat.mul_le_mul_right (cap + maxCnt c) hcard

/-- **(M2) for one sample, for `pi*_D`**: the cells of depth less than `k` of the partition hold at most
`2^k (cap + M)` points, once `k <= D`. -/
lemma shallow_cnt_le_star {n D cap k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) :
    cnt (nodeUnion ocell (shallowNodes odep
      (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) k)) x
      ≤ (2 : ℝ) ^ k * (cap + maxCnt (cmap D x)) := by
  have hcD : AtDepth D (cmap D x) := atDepth_cmap D x
  have hgood : Good (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x)) := by
    refine ⟨ancClosed_starSet hcD, ?_⟩
    have h := card_leaves_starSet_le (cap := cap) hcD
    rw [total_cmap] at h
    exact h
  have hsel : sel (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x)) = starSet D cap (cmap D x) := by
    first
    | exact if_pos hgood
    | (unfold sel
       simp [hgood])
  have h0 : cnt (ocell (d := d) none) x = 0 := by
    first
    | (simp [ocell, cnt]; done)
    | (unfold cnt
       simp [ocell])
  have hsub : shallowNodes odep (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) k
      ⊆ insert none (((leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k)).image some) := by
    intro v hv
    have hv' : ∃ j : Fin (1 + D * (n / (cap + 1))),
        odep (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x)) j) < k ∧
          plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x)) j = v := by
      first
      | (simp only [shallowNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
         exact hv)
      | (unfold shallowNodes at hv
         obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 hv
         exact ⟨j, (Finset.mem_filter.1 hj).2, hjv⟩)
    obtain ⟨j, hjk, rfl⟩ := hv'
    rcases h : plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x)) j with _ | u
    · exact Finset.mem_insert_self _ _
    · have hjk' : u.length < k := by
        first
        | (rw [h] at hjk
           exact hjk)
        | exact hjk
      have hl : leafLab (sel (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) j.1 = some u := h
      rw [hsel] at hl
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨leafLab_mem hl, hjk'⟩, rfl⟩)
  have hnone : none ∉ ((leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k)).image some := by
    first
    | (simp; done)
    | (intro hmem
       obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hmem
       cases ha)
  calc cnt (nodeUnion ocell (shallowNodes odep
        (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) k)) x
      ≤ ∑ v ∈ shallowNodes odep (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) k,
          cnt (ocell v) x := cnt_biUnion_le_rp ocell _ x
    _ ≤ ∑ v ∈ insert none (((leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k)).image some),
          cnt (ocell v) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => cnt_nonneg_rp _ _)
    _ = ∑ u ∈ (leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k), cnt (cell u) x := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h), h0, zero_add]
        all_goals rfl
    _ = ∑ u ∈ (leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k),
          ((mass (cmap D x) u : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun u hu => (mass_cmap x hx ?_).symm)
        have := (Finset.mem_filter.1 hu).2
        omega
    _ = ((∑ u ∈ (leavesOf (starSet D cap (cmap D x))).filter (fun u => u.length < k),
          mass (cmap D x) u : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ ≤ (2 : ℝ) ^ k * (cap + maxCnt (cmap D x)) := by
        exact_mod_cast shallow_star_mass_le (cap := cap) hcD hk

/-- **The largest cell count is at most the count of one depth-`k` cell**, for `k <= D`: each depth-`D` cell lies in
its depth-`k` ancestor. -/
lemma maxCnt_le_cnt {n D k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) []) (hk : k ≤ D) :
    ∃ w : List Bool, w.length = k ∧ ((maxCnt (cmap D x) : ℕ) : ℝ) ≤ cnt (cell (d := d) w) x := by
  have hcD := atDepth_cmap D x
  by_cases hne : (cmap D x).support.Nonempty
  · obtain ⟨l, hl, hsup⟩ := Finset.exists_mem_eq_sup _ hne (cmap D x)
    have hlD : l.length = D := hcD l hl
    refine ⟨truncate k l, by rw [truncate_length]; omega, ?_⟩
    have h1 : maxCnt (cmap D x) = mass (cmap D x) l := by
      first
      | (unfold maxCnt
         rw [hsup, mass_eq_apply_of_depth hcD hlD]
         done)
      | (rw [mass_eq_apply_of_depth hcD hlD]
         exact hsup)
    have h2 : mass (cmap D x) l ≤ mass (cmap D x) (truncate k l) := mass_le_mass_truncate hcD k l
    have h3 : ((mass (cmap D x) (truncate k l) : ℕ) : ℝ) = cnt (cell (d := d) (truncate k l)) x :=
      mass_cmap x hx (by rw [truncate_length]; omega)
    rw [h1, ← h3]
    exact_mod_cast h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨List.replicate k false, ?_, ?_⟩
    · first
      | exact List.length_replicate ..
      | simp
    · have h0 : maxCnt (cmap D x) = 0 := by
        first
        | (simp [maxCnt, hne]; done)
        | (show (cmap D x).support.sup (cmap D x) = 0
           rw [hne]
           rfl)
      rw [h0, Nat.cast_zero]
      exact cnt_nonneg_rp _ _

/-! ### Cor-MergeNoG (i) -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Cor-MergeNoG (i): the merge without (G) is consistent on a fixed root box.** If the cells' `ν`-mass shrinks
with depth (Lebesgue measure), `D_n -> oo`, `D_n / (cap_n + 1) -> 0` and `cap_n / n -> 0`, the histogram on the
leaves of `pi*_{D_n}` (the paving the merge walk returns without (G), on one machine or distributed:
`MergeNoG.lem_mergeNoG_iii`, `MergeNoGDist.lem_mergeNoG_iv_walks`) satisfies `int |f - f_n| dν -> 0` almost surely,
for every density `f` of a law on the root box. -/
theorem cor_mergeNoG (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (cell (d := d) q) ≠ ∞)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (D cap : ℕ → ℕ) (hD : Tendsto D atTop atTop)
    (hDcap : Tendsto (fun n => (D n : ℝ) / (cap n + 1)) atTop (𝓝 0))
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (ppt (mb D cap n) (thrStar D cap ξ n ω))
        (fun k => cnt (ppt (d := d) (mb D cap n) (thrStar D cap ξ n ω) k) (firstN ξ n ω) / n) y| ∂ν)
      atTop (𝓝 0) := by
  have hm1 : ∀ n, 1 ≤ mb D cap n := fun n => by
    first
    | (unfold mb
       omega)
    | exact Nat.le_add_right _ _
  -- (a): m_n / n -> 0
  have hmb : ∀ n : ℕ, 1 ≤ n → ((mb D cap n : ℕ) : ℝ) / n ≤ 1 / n + (D n : ℝ) / (cap n + 1) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by
      first
      | exact_mod_cast hn
      | exact Nat.cast_pos.mpr (by omega)
    have hq : ((n / (cap n + 1) : ℕ) : ℝ) * ((cap n : ℝ) + 1) ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n (cap n + 1)
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    have h2 : (D n : ℝ) * ((n / (cap n + 1) : ℕ) : ℝ) / n ≤ (D n : ℝ) / (cap n + 1) := by
      first
      | (rw [div_le_div_iff₀ hn' (by positivity)]
         nlinarith)
      | (rw [div_le_iff₀ hn', ← mul_div_right_comm, le_div_iff₀ (by positivity)]
         nlinarith)
    first
    | (unfold mb
       push_cast
       rw [add_div]
       linarith)
    | (show ((1 + D n * (n / (cap n + 1)) : ℕ) : ℝ) / n ≤ 1 / n + (D n : ℝ) / (cap n + 1)
       push_cast
       rw [add_div]
       linarith)
  have ha : Tendsto (fun n : ℕ => ((mb D cap n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => 1 / (n : ℝ) + (D n : ℝ) / (cap n + 1)) atTop (𝓝 0) := by
      first
      | simpa using tendsto_one_div_atTop_nhds_zero_nat.add hDcap
      | (have h := tendsto_one_div_atTop_nhds_zero_nat.add hDcap
         rw [add_zero] at h
         exact h)
    have hnn : ∀ n : ℕ, (0 : ℝ) ≤ ((mb D cap n : ℕ) : ℝ) / n := fun n => by
      first
      | positivity
      | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup (Eventually.of_forall hnn) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using hmb n hn
  -- (b): log (8^m_n) / n -> 0
  have hb : Tendsto (fun n : ℕ => Real.log ((8 ^ mb D cap n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have he : (fun n : ℕ => Real.log ((8 ^ mb D cap n : ℕ) : ℝ) / n)
        = fun n : ℕ => Real.log 8 * (((mb D cap n : ℕ) : ℝ) / n) := by
      funext n
      first
      | (push_cast
         rw [Real.log_pow]
         ring)
      | (rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
         ring)
    rw [he]
    first
    | simpa using ha.const_mul (Real.log 8)
    | (have h := ha.const_mul (Real.log 8)
       rw [mul_zero] at h
       exact h)
  -- almost surely every point lies in the root box
  have hin : ∀ᵐ ω ∂μ, ∀ i, ξ i ω ∈ cell (d := d) [] := by
    rw [ae_all_iff]
    intro i
    have h : μ (ξ i ⁻¹' (cell (d := d) [])ᶜ) = 0 := by
      rw [← Measure.map_apply (hξ i) (measurableSet_cell []).compl, hlaw i, hroot]
    exact ae_iff.2 h
  -- the new fact: the largest cell count over n tends to 0
  have hsmallP := cell_prob_small ν P hf hP hνsmall
  have hSL := ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto_all P μ
    (fun q : List Bool => cell (d := d) q) (fun q => measurableSet_cell (d := d) q) hξ hind hlaw
  have hMax : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ((maxCnt (cmap (D n) (firstN ξ n ω)) : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    filter_upwards [hin, hSL] with ω hω hsl
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by
      first
      | positivity
      | exact half_pos hε
    obtain ⟨k, hk⟩ := hsmallP (ε / 2) hε2
    have hF : ∀ᶠ n in atTop, ∀ w ∈ upTo k,
        dist (cnt (cell (d := d) w) (firstN ξ n ω) / n) (P (cell (d := d) w)).toReal < ε / 2 := by
      first
      | exact (Filter.eventually_all_finset _).mpr (fun w _ => (Metric.tendsto_nhds.mp (hsl w)) (ε / 2) hε2)
      | (rw [Filter.eventually_all_finset]
         exact fun w _ => (Metric.tendsto_nhds.mp (hsl w)) (ε / 2) hε2)
      | exact (Finset.eventually_all _).mpr (fun w _ => (Metric.tendsto_nhds.mp (hsl w)) (ε / 2) hε2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and ((hD.eventually_ge_atTop k).and (eventually_ge_atTop 1)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hFn, hkD, hn1⟩ := hN n hn
    have hn' : (0 : ℝ) < n := by
      first
      | exact_mod_cast hn1
      | exact Nat.cast_pos.mpr (by omega)
    obtain ⟨w, hwk, hw⟩ := maxCnt_le_cnt (firstN ξ n ω) (fun j => hω j) hkD
    have h1 := hFn w ((mem_upTo k w).2 hwk.le)
    have h2 := hk w hwk.ge
    rw [Real.dist_eq] at h1
    have h3 := (abs_lt.mp h1).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn'.le)]
    calc ((maxCnt (cmap (D n) (firstN ξ n ω)) : ℕ) : ℝ) / n ≤ cnt (cell (d := d) w) (firstN ξ n ω) / n :=
          div_le_div_of_nonneg_right hw hn'.le
      _ < ε := by linarith
  -- (M2)
  have hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion ocell (shallowNodes odep
      (plab (mb D cap n) (thrStar D cap ξ n ω)) k)) (firstN ξ n ω) / n) atTop (𝓝 0) := by
    filter_upwards [hin, hMax] with ω hω hmax k
    have hup : Tendsto (fun n : ℕ => (2 : ℝ) ^ k * ((cap n : ℝ) / n
        + ((maxCnt (cmap (D n) (firstN ξ n ω)) : ℕ) : ℝ) / n)) atTop (𝓝 0) := by
      first
      | simpa using (hcap.add hmax).const_mul ((2 : ℝ) ^ k)
      | (have h := (hcap.add hmax).const_mul ((2 : ℝ) ^ k)
         rw [add_zero, mul_zero] at h
         exact h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall (fun n => div_nonneg (cnt_nonneg_rp _ _) (Nat.cast_nonneg _))) ?_
    filter_upwards [hD.eventually_ge_atTop k, eventually_ge_atTop 1] with n hkD hn
    have hn' : (0 : ℝ) < n := by
      first
      | exact_mod_cast hn
      | exact Nat.cast_pos.mpr (by omega)
    have h := shallow_cnt_le_star (cap := cap n) (firstN ξ n ω) (fun j => hω j) hkD
    calc cnt (nodeUnion ocell (shallowNodes odep (plab (mb D cap n) (thrStar D cap ξ n ω)) k)) (firstN ξ n ω) / n
        ≤ (2 : ℝ) ^ k * ((cap n : ℝ) + ((maxCnt (cmap (D n) (firstN ξ n ω)) : ℕ) : ℝ)) / n :=
          div_le_div_of_nonneg_right h hn'.le
      _ = (2 : ℝ) ^ k * ((cap n : ℝ) / n + ((maxCnt (cmap (D n) (firstN ξ n ω)) : ℕ) : ℝ) / n) := by ring
  have h8 : ∀ n, 1 ≤ 8 ^ mb D cap n := fun n => by
    first
    | exact Nat.one_le_pow _ _ (by norm_num)
    | exact Nat.one_le_pow _ _ (by omega)
    | (have h := Nat.pow_le_pow_left (show 1 ≤ 8 by omega) (mb D cap n)
       rw [Nat.one_pow] at h
       exact h)
  exact consistency_of_coarsening ν ocell measurableSet_ocell odep oshallow mem_oshallow osmall
    (fun n I => ppt (mb D cap n) I) (fun n I => plab (mb D cap n) I) (fun _ _ _ => rfl)
    (fun _ _ _ => measurableSet_ocell _) (fun n I => disjoint_ppt (hm1 n) I)
    (fun _ _ _ => ocell_ne_top ν hcellfin _) P hf hf0 hP
    (fun n I => measure_mono_null (Set.compl_subset_compl.2 (cover_ppt (hm1 n) I)) hroot)
    (fun n => 8 ^ mb D cap n) (fun n x => card_cellTraces_le (hm1 n) x)
    h8 ha hb hξ hind hlaw (thrStar D cap ξ) hM2

/-- **Cor-MergeNoG (i) for Lebesgue measure**, the monograph's setting: `hνsmall` and the finite cells are discharged
(`volume_cell_small`, `volume_cell_ne_top`), so the hypotheses are the statement's own. -/
theorem cor_mergeNoG_volume
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (D cap : ℕ → ℕ) (hD : Tendsto D atTop atTop)
    (hDcap : Tendsto (fun n => (D n : ℝ) / (cap n + 1)) atTop (𝓝 0))
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo volume (ppt (mb D cap n) (thrStar D cap ξ n ω))
        (fun k => cnt (ppt (d := d) (mb D cap n) (thrStar D cap ξ n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) := by
  first
  | exact cor_mergeNoG volume volume_cell_ne_top volume_cell_small P hf hf0 hP hroot D cap hD hDcap hcap hξ hind
      hlaw
  | (have hreg : (volume : Measure (Fin d → ℝ)).Regular :=
       Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
     exact cor_mergeNoG volume volume_cell_ne_top volume_cell_small P hf hf0 hP hroot D cap hD hDcap hcap hξ hind
       hlaw)

end Main

end ProveDog.DecisionTheory.L1MDE.CorMergeNoG

#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.ancClosed_starSet
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.starSet_subset
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.card_leaves_starSet_le
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.mass_le_maxCnt_of_oneCell
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.shallow_star_mass_le
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.shallow_cnt_le_star
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.maxCnt_le_cnt
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.cor_mergeNoG
#print axioms ProveDog.DecisionTheory.L1MDE.CorMergeNoG.cor_mergeNoG_volume
