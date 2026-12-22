/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise

/-!
# Thm-Consistency, SEBTreeMC is `L_1`-consistent: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's, and
those of SEB, PQThreshold, CorCoarsen, Cube, Labels, CountMap, ThresholdPaving, Coarsen, EmpiricalHoeffding,
GlivenkoCantelli and HistogramDev) and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's (less its tactic files), and the
source's `variable`, `open`, `section Run` and `section Main` scaffolding is kept, so each statement elaborates as it
does there.

Split from the v4.32 development's module at this home, after the proofs; the namespace and the names are unchanged. The
statements name only definitions, and the closure's definitions now live in per-module namespaces, which this file opens
in place of the source's shared `ProveDog.DecisionTheory.VC` and `ProveDog.DecisionTheory.VC.RP` and ProveDog's v4.32
development modules `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving`: CorCoarsen's `Good`, `ocell`, `odep`,
`plab`, `ppt` and `cmap` (`ProveDog.DecisionTheory.VC.CorCoarsen`), the geometric cell's `cell`
(`ProveDog.RegularPaving.Cube`, whose definitions have no alias), `nodeUnion` and `shallowNodes`
(`ProveDog.DecisionTheory.VC.Coarsen`: `shallow_cnt_le_of_bound`'s statement names them by their short names,
unchanged), `cnt` (`EmpiricalHoeffding`), `firstN` (`GlivenkoCantelli`), `histo` (`HistogramDev`), `Label`
(`ProveDog.RegularPaving.Labels`), `CountMap`, `AtDepth`, `mass` and `total` (`ProveDog.RegularPaving.CountMap`),
`AncClosed`, `leavesOf`, `Internal` and `internalSet` (`ProveDog.RegularPaving.ThresholdPaving`). The selective opens of
PQThreshold and SEB keep only their definitions (`SplitRun`, `PrioMono`; `CountCrit`, `psiD`): the theorems the source
opened beside them are used by the proofs only. `ProveDog.DecisionTheory.VC.RP` is not opened (it holds only deprecated
aliases of old theorem names).

One statement's text changes, to the same constant: `exists_maxLeaf_psiD` writes PQThreshold's `IsMaxLeaf` in full
by its new name, `ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf` (the source's full name
`ProveDog.L1MDE.PQThreshold.IsMaxLeaf` is the old namespace's, where the definition has no alias).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Consistency

open MeasureTheory ProbabilityTheory Filter Finset Topology
open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Cube ProveDog.DecisionTheory.VC.Coarsen
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli
  ProveDog.DecisionTheory.VC.HistogramDev
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun PrioMono)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open scoped ENNReal Classical

variable {d : ℕ} [NeZero d]

/-! ### SEBTreeMC's terminal states, and how much a shallow leaf holds -/

section Run

variable {D cap mbar : ℕ} {c : CountMap}

/-- **`ψ_D` is a monotone priority** (PQThreshold's `PrioMono`): a child of depth `< D` holds at most its parent's
points, and a deeper child has priority `-1`. -/
theorem prioMono_psiD (hc : AtDepth D c) : PrioMono (psiD D c) := by
  sorry

/-- Along a run of SEBTreeMC with leaf cap `mbar ≥ 1`, the number of splits stays below `mbar`: each split is made with
fewer than `mbar` leaves, one more than the splits before it (the step of SEB's `lem_seb_noG`). -/
theorem sebRun_lt_mbar (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {k : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) : k < mbar := by
  sorry

/-- **Thm-Consistency's partitions, (a) and (b).** A terminal state of SEBTreeMC with leaf cap `mbar ≥ 1` is a tree
with at most `mbar` leaves (CorCoarsen's `Good`), whatever the tie-breaking and whichever rule stopped it. -/
theorem sebTerminal_good (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) : Good mbar S := by
  sorry

/-- **Thm-Consistency's proof, "how many points a shallow leaf holds"** (no `c_n`). Let `l` be a leaf of depth `< D`
of a terminal state `S`. If the count criterion stopped the run, `l` holds at most `cap` points. Otherwise the leaf
cap stopped it after `mbar - 1` splits, and `l` with the split nodes are `mbar` distinct nodes of depth `< D`, each
holding at least the points of `l` (Prop-PQThreshold (i): no leaf has a larger `ψ_D` than a split node). -/
theorem sebTerminal_leaf (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) {l : Label} (hl : l ∈ leavesOf S) (hlD : l.length < D) :
    mass c l ≤ cap ∨
      ((insert l S).card = mbar ∧ ∀ u ∈ insert l S, mass c l ≤ mass c u ∧ u.length < D) := by
  sorry

/-- A node of depth `< H <= D` holding more than `cap` points lies in `internalSet cap c H` (ThresholdPaving's
`mem_internalSet_iff`, read at a depth `H` shallower than the count map's). -/
theorem mem_internalSet_of_lt (hc : AtDepth D c) {H : ℕ} (hHD : H ≤ D) {u : Label} (hint : Internal cap c u)
    (hu : u.length < H) : u ∈ internalSet cap c H := by
  sorry

/-- **Thm-Consistency's proof, the bound on a shallow leaf** (no `c_n`). If every node of depth `>= H` (`H <= D`)
holds at most `t` points, and `mbar > H * floor(n / (t + 1))`, then every leaf of depth `< D` of a terminal state
holds at most `cap` or at most `t` points: otherwise the `mbar` nodes of `sebTerminal_leaf` would all hold more than
`t` points, so all have depth `< H`, and there are at most `H * floor(n / (t + 1))` such nodes (Lem-Threshold (i)). -/
theorem sebTerminal_leaf_le (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) {H t : ℕ} (hHD : H ≤ D)
    (hdeep : ∀ u : Label, H ≤ u.length → mass c u ≤ t) (hcount : H * (total c / (t + 1)) < mbar)
    {l : Label} (hl : l ∈ leavesOf S) (hlD : l.length < D) : mass c l ≤ cap ∨ mass c l ≤ t := by
  sorry

/-- **SEBTreeMC can always take a step while the count criterion fails**: the leaves form a nonempty finite set, so a
leaf of largest `ψ_D` exists (any of the tied ones), and it lies in `S_{cap,D}` (SEB's `maxLeaf_mem_internalSet`). -/
theorem exists_maxLeaf_psiD (hc : AtDepth D c) {S : Finset Label} (hcc : ¬ CountCrit D cap c S) :
    ∃ u, ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u ∧ u ∈ internalSet cap c D := by
  sorry

/-- **A run of SEBTreeMC can always be continued to a stop.** From an ancestor-closed state `S ⊆ S_{cap,D}` with
`|S_{cap,D}| <= |S| + m`, the `ψ_D` queue has a run that splits a leaf of largest `ψ_D` while the count criterion fails
and the paving has fewer than `mbar` leaves, and that stops, by the count criterion or by the leaf cap, within `m`
splits: each split adds a new node of `S_{cap,D}` (`exists_maxLeaf_psiD`, as in SEB's `sebRun_card_le`), so the
splits cannot outrun `|S_{cap,D}|`. -/
theorem sebRun_exists_aux (hc : AtDepth D c) (m : ℕ) :
    ∀ S : Finset Label, (internalSet cap c D).card ≤ S.card + m → S ⊆ internalSet cap c D →
      AncClosed (· ∈ S) →
      ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) S k θ x ∧
        (∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) ∧
        (CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) := by
  sorry

/-- **A terminal state of SEBTreeMC exists** (the non-vacuity of `thm_consistency`'s `hT`): from the root, split a leaf
of largest `ψ_D` while the count criterion fails and the paving has fewer than `mbar` leaves; the run stops, by one of
the two rules, after at most `|S_{cap,D}|` splits (`sebRun_exists_aux` from `S = ∅`). Which run (the law of the ties)
is not chosen here. -/
theorem exists_sebTerminal (hc : AtDepth D c) : ∃ S, SEBTerminal D cap mbar c S := by
  sorry

end Run

/-! ### (M2) for one sample, for any tree with at most `m` leaves -/

/-- **The shallow cells of a partition, counted** (CorCoarsen's `shallow_cnt_le`, with the bound on each leaf as a
hypothesis): if every leaf of depth `< k` of a tree with at most `m` leaves holds at most `B` points, the cells of depth
`< k` of its partition hold at most `2^k B` points, once `k <= D`. -/
lemma shallow_cnt_le_of_bound {n D m k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) {S : Finset (List Bool)} (hS : Good m S) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u ∈ leavesOf S, u.length < k → ((mass (cmap D x) u : ℕ) : ℝ) ≤ B) :
    cnt (nodeUnion ocell (shallowNodes odep (plab m S) k)) x ≤ (2 : ℝ) ^ k * B := by
  sorry

/-! ### Thm-Consistency -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Thm-Consistency: SEBTreeMC is `L_1`-consistent** (Sainudiin-Teng 2019, Thm 1). Let `ξ 0, ξ 1, ...` be i.i.d.
with law `P`, a law on the root box with density `f` with respect to `ν` (a regular measure whose cells have finite
mass shrinking with depth: Lebesgue measure). For each `n` and `ω` let `T n ω` be the terminal state of a run of
SEBTreeMC on the first `n` points with count limit `cap n`, leaf cap `mbar n` and depth cap `D n` (any tie-breaking,
either stop). If `cap n / n -> 0`, `mbar n -> oo`, `mbar n / n -> 0` and `D n -> oo`, the histogram on the leaves of
`T n ω` satisfies `int |f - f_n| dν -> 0` almost surely. `hT` is instantiable (`exists_sebTerminal`):
`T := fun n ω => Classical.choose (exists_sebTerminal (atDepth_cmap (D n) (firstN ξ n ω)))`. -/
theorem thm_consistency (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (cell (d := d) q) ≠ ∞)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar D : ℕ → ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : Tendsto D atTop atTop)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminal (D n) (cap n) (mbar n) (cmap (D n) (firstN ξ n ω)) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y| ∂ν)
      atTop (𝓝 0) := by
  sorry

/-- **Thm-Consistency for Lebesgue measure**, the monograph's setting: `hνsmall` and the finite cells are discharged
(the geometric cell's `volume_cell_small`, `volume_cell_ne_top`, in `ProveDog.RegularPaving.Cube`). -/
theorem thm_consistency_volume
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar D : ℕ → ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : Tendsto D atTop atTop)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminal (D n) (cap n) (mbar n) (cmap (D n) (firstN ξ n ω)) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo volume (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) := by
  sorry

end Main

end ProveDog.DecisionTheory.L1MDE.Consistency
