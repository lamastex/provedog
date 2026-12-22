/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorMergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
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

/-!
# Cor-MergeNoG (i), the merge without condition (G) is consistent: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CorMergeNoG (the consistency of the paper's own merge without (G)).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. It imports only Defs layers (this module's, and those of MergeNoG, CorCoarsen, Cube, Labels, CountMap,
ThresholdPaving, Coarsen, EmpiricalHoeffding, GlivenkoCantelli and HistogramDev) and Mathlib, never a proof module, and
it is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof
module's (less its tactic files), and the source's `variable`, `open` and `section Main` scaffolding is kept, so each
statement elaborates as it does there.

Split from the v4.32 development's module at this home, in this same namespace; the statements are restated here with
their names and statement text unchanged. Five of the source's declarations are not here: they moved to their own homes,
and are stated there: `le_maxCnt` (with the definition `maxCnt`) in `ProveDog.RegularPaving.CountMap`; `cell_prob_small`
in `ProveDog.DecisionTheory.VC.CorCoarsen`; and `volume_cell_le_of_dist`, `volume_cell_ne_top` and `volume_cell_small`
in `ProveDog.RegularPaving.Cube`. The statements below name only definitions, and the closure's definitions now live in
per-module namespaces, which this file opens in place of the source's shared `ProveDog.DecisionTheory.VC` and
`ProveDog.DecisionTheory.VC.RP` and ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`,
`L1MDE.ThresholdPaving` and `L1MDE.MergeNoG`: CorCoarsen's `ocell`, `odep`, `plab`, `ppt`, `cmap` and `mb`
(`ProveDog.DecisionTheory.VC.CorCoarsen`), the geometric cell's `cell` (`ProveDog.RegularPaving.Cube`, whose definitions
have no alias), `nodeUnion` and `shallowNodes` (`ProveDog.DecisionTheory.VC.Coarsen`), `cnt` (`EmpiricalHoeffding`),
`firstN` (`GlivenkoCantelli`), `histo` (`HistogramDev`), `Label` (`ProveDog.RegularPaving.Labels`), `CountMap`,
`AtDepth`, `mass`, `total` and `maxCnt` (`ProveDog.RegularPaving.CountMap`), `AncClosed`, `leavesOf` and `internalSet`
(`ProveDog.RegularPaving.ThresholdPaving`), and `OneCell` and `starSet` (`ProveDog.DecisionTheory.L1MDE.MergeNoG`).
`ProveDog.DecisionTheory.VC.RP` is not opened: it holds only deprecated aliases of old theorem names, and the
definitions these statements name are reached through the opens above.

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
  sorry

/-- `I*` is part of `S_#` cut at depth `D`. -/
lemma starSet_subset {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) : starSet D cap c ⊆ internalSet cap c D := by
  sorry

/-- **(M1) for `pi*_D`**: at most `1 + D floor(n / (cap + 1))` leaves. -/
lemma card_leaves_starSet_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) :
    (leavesOf (starSet D cap c)).card ≤ 1 + D * (total c / (cap + 1)) := by
  sorry

/-! ### The largest cell count, and the shallow leaves of `pi*_D` -/

/-- A node whose points all lie in one stored cell holds at most the largest cell count. -/
lemma mass_le_maxCnt_of_oneCell {D : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label} (h : OneCell c u) :
    mass c u ≤ maxCnt c := by
  sorry

/-- **The shallow leaves of `pi*_D`**: the leaves of depth `< k <= D` hold at most `2^k (cap + M)` points, `M` the
largest cell count; each holds at most `cap` points or the points of one cell. -/
lemma shallow_star_mass_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {k : ℕ} (hk : k ≤ D) :
    ∑ u ∈ (leavesOf (starSet D cap c)).filter (fun u => u.length < k), mass c u ≤ 2 ^ k * (cap + maxCnt c) := by
  sorry

/-- **(M2) for one sample, for `pi*_D`**: the cells of depth less than `k` of the partition hold at most
`2^k (cap + M)` points, once `k <= D`. -/
lemma shallow_cnt_le_star {n D cap k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) :
    cnt (nodeUnion ocell (shallowNodes odep
      (plab (1 + D * (n / (cap + 1))) (starSet D cap (cmap D x))) k)) x
      ≤ (2 : ℝ) ^ k * (cap + maxCnt (cmap D x)) := by
  sorry

/-- **The largest cell count is at most the count of one depth-`k` cell**, for `k <= D`: each depth-`D` cell lies in
its depth-`k` ancestor. -/
lemma maxCnt_le_cnt {n D k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) []) (hk : k ≤ D) :
    ∃ w : List Bool, w.length = k ∧ ((maxCnt (cmap D x) : ℕ) : ℝ) ≤ cnt (cell (d := d) w) x := by
  sorry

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
  sorry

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
  sorry

end Main

end ProveDog.DecisionTheory.L1MDE.CorMergeNoG
