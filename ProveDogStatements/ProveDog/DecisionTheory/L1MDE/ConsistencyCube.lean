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

/-!
# Thm-Consistency and Thm-Coarsen on the book's cube root box: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube. This is the `ProveDogStatements` layer: every theorem
of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's,
for `toBox`, `ofBox`, `boxHomeo`, `boxCell`, `boxOcell`, `boxPpt`, `bookCmap` and `BookTerminal`; ConsistencyDinf's, for
`nodeCnt`; CorCoarsen's, for `locate`, `odep`, `plab` and `Good`; Coarsen's, for `nodeUnion` and `shallowNodes`; Cube's,
for `cell` and `box`; CountMap's, for `CountMap`, `AtDepth` and `mass`; ThresholdPaving's, for `leavesOf`;
EmpiricalHoeffding's, for `cnt`; GlivenkoCantelli's, for `firstN`; HistogramDev's, for `histo`; LugosiNobel's, for
`cellTraces`; Trace's, for `traceOf`) and Mathlib, never a proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. Its Mathlib imports are the proof module's, less its tactic files:
ConsistencyDinf's list (since `thm_consistency_book` restates `thm_consistency_dinf` on the book's cells and is proved
by applying it, so each statement here elaborates with the instances theirs do), with the source's own Mathlib imports
and the files of the lemmas the proofs add. The source's `variable`, `open`, `section Affine` and `section Main`
scaffolding is kept.

Split from the v4.32 development's module `ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube` (already at its home;
the namespace `ProveDog.DecisionTheory.L1MDE.ConsistencyCube` is unchanged), after the proofs. Eight of its 44 theorems
sit in the Defs layer, beside the definition whose body uses them (`toBox_apply`, `ofBox_apply`, `side_half_mul`,
`half_side_mul`, `toBox_ofBox`, `ofBox_toBox`, `continuous_toBox`, `continuous_ofBox`: the fields of `boxHomeo` and
their proofs' lemmas), so 36 are here.

The statements' text is the source's, with one change, in `mem_boxCell` only: the source's `RP.box` (three times; the
old `VC.RegularPaving`'s `box`, reached through the source's `open ProveDog.DecisionTheory.VC`) is written `Cube.box`,
which `open ProveDog.RegularPaving` resolves to the same constant, `ProveDog.RegularPaving.Cube.box`. Every other name
is the source's short name, which the opens below resolve to the same constants. The opens move from the source's shared
`ProveDog.DecisionTheory.VC` and `ProveDog.DecisionTheory.VC.RP` to the per-module namespaces
`ProveDog.RegularPaving.Cube`, `ProveDog.DecisionTheory.VC.CorCoarsen`, `ProveDog.DecisionTheory.VC.Coarsen`,
`EmpiricalHoeffding`, `GlivenkoCantelli`, `HistogramDev`, `LugosiNobel` and `Trace` (`ProveDog.DecisionTheory.VC.RP` is
not opened: it holds only deprecated aliases of old theorem names), and from ProveDog's v4.32 development modules
`L1MDE.CountMap` and `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.CountMap` and
`ProveDog.RegularPaving.ThresholdPaving`; the v4.32 development module `L1MDE.Labels`, whose names no statement or proof
uses, is not opened. The selective open of ConsistencyDinf keeps only the definition a statement names (`nodeCnt`):
`SEBTerminalD` is named only in the Defs layer's `BookTerminal`, and the theorems the source opened beside them are used
by the proofs only. GDepthFinite's `cmap`, Locate's `locate` and Aspect's `cell` and `box`, of the same spellings and in
the closure, are not opened. Two theorem docstrings re-point a cited lemma to its new home: `volume_le_of_dist` and
`volume_boxCell_small` cite Cube's `volume_cell_le_of_dist` and `volume_cell_small`, where the lemmas now live (the
source cited CorMergeNoG's names, which remain there only as deprecated aliases of Cube's).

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

/-! ### The affine bijection `A y = xlo + (s/2)(y + 1)` from `[-1,1)^d` onto the cube root box -/

section Affine

variable {d : ℕ}

/-- For every corner `xlo`, every side `s ≠ 0` and every function `g : ℝ^d → ℝ`, composing `g ∘ A` with `A⁻¹` gives
back `g`: `(g ∘ toBox xlo s) ∘ ofBox xlo s = g`. -/
theorem comp_toBox_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (g : (Fin d → ℝ) → ℝ) :
    (fun y => g (toBox xlo s y)) ∘ ofBox xlo s = g := by
  sorry

/-- `A⁻¹ = ofBox xlo s` is measurable, for every corner `xlo` and every real `s`. -/
theorem measurable_ofBox (xlo : Fin d → ℝ) (s : ℝ) : Measurable (ofBox xlo s) := by
  sorry

/-- For a side `s ≠ 0`, the homeomorphism `boxHomeo xlo hs`, as a function, is `A⁻¹ = ofBox xlo s`. -/
theorem coe_boxHomeo (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) : ⇑(boxHomeo xlo hs) = ofBox xlo s := by
  sorry

/-- For a side `s ≠ 0`, `A⁻¹ = ofBox xlo s` is a measurable embedding of `ℝ^d` into itself. -/
theorem measurableEmbedding_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) : MeasurableEmbedding (ofBox xlo s) := by
  sorry

/-- One coordinate of `A` with scale `c = s/2 > 0`: `u ∈ [a, a + w)` iff
`x0 + c(u + 1) ∈ [x0 + c(a + 1), x0 + c(a + 1) + c w)`. -/
theorem scale_iff {c a w u x0 : ℝ} (hc : 0 < c) :
    (a ≤ u ∧ u < a + w) ↔ (x0 + c * (a + 1) ≤ x0 + c * (u + 1) ∧ x0 + c * (u + 1) < x0 + c * (a + 1) + c * w) := by
  sorry

/-- `A` scales distances by `s/2`: if `A⁻¹ y` and `A⁻¹ z` are closer than `r`, then `y` and `z` are closer than
`(s/2) r` (the sup metric). -/
theorem dist_lt_of_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {y z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (h : dist (ofBox xlo s y) (ofBox xlo s z) < r) : dist y z < s / 2 * r := by
  sorry

/-- Counting the points of `e⁻¹ C` is counting the images in `C`. -/
theorem cnt_preimage {n : ℕ} (e : (Fin d → ℝ) → Fin d → ℝ) (C : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) :
    cnt (e ⁻¹' C) x = cnt C (fun j => e (x j)) := by
  sorry

/-- The trace of `e⁻¹ C` on a sample is the trace of `C` on the images. -/
theorem traceOf_preimage {n : ℕ} (e : (Fin d → ℝ) → Fin d → ℝ) (C : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) :
    traceOf (e ⁻¹' C) x = traceOf C (fun j => e (x j)) := by
  sorry

/-- Counting is monotone in the set: if `C ⊆ C'`, then `cnt C x ≤ cnt C' x` for every sample `x` of `n` points of
`ℝ^d`. -/
theorem cnt_mono {n : ℕ} {C C' : Set (Fin d → ℝ)} (h : C ⊆ C') (x : Fin n → Fin d → ℝ) : cnt C x ≤ cnt C' x := by
  sorry

/-- **The histogram is carried by a measurable embedding**: the histogram of the cells `A` for the pushed measure, at
`e z`, is the histogram of the cells `e⁻¹ A` for the original measure, at `z`. -/
theorem histo_map_apply {e : (Fin d → ℝ) → Fin d → ℝ} (he : MeasurableEmbedding e) (ν : Measure (Fin d → ℝ))
    {m : ℕ} (A : Fin m → Set (Fin d → ℝ)) (c : Fin m → ℝ) (z : Fin d → ℝ) :
    histo (ν.map e) A c (e z) = histo ν (fun k => e ⁻¹' A k) c z := by
  sorry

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
  sorry

/-- A set whose points are closer than `γ` has volume at most `γ^d` (Cube's `volume_cell_le_of_dist`, for any
set; Mathlib's `Real.volume_pi_le_diam_pow`). -/
theorem volume_le_of_dist {S : Set (Fin d → ℝ)} {γ : ℝ} (hγ : 0 < γ) (h : ∀ y ∈ S, ∀ z ∈ S, dist y z < γ) :
    volume S ≤ ENNReal.ofReal (γ ^ d) := by
  sorry

end Affine

variable {d : ℕ} [NeZero d]

/-! ### The book's cells of the cube root box -/

/-- Every book cell `boxCell xlo s q` is measurable, for every corner `xlo`, every real `s` and every label `q`. -/
theorem measurableSet_boxCell (xlo : Fin d → ℝ) (s : ℝ) (q : List Bool) : MeasurableSet (boxCell xlo s q) := by
  sorry

/-- Every padded book cell `boxOcell xlo s v` (the empty set for `v = none`) is measurable, for every corner `xlo` and
every real `s`. -/
theorem measurableSet_boxOcell (xlo : Fin d → ℝ) (s : ℝ) (v : Option (List Bool)) :
    MeasurableSet (boxOcell xlo s v) := by
  sorry

/-- Every cell `boxPpt xlo s m I j` of the partition of `I` on the cube root box is measurable, for every corner
`xlo`, every real `s`, every number `m` of cells, every finite set `I` of labels and every index `j`. -/
theorem measurableSet_boxPpt (xlo : Fin d → ℝ) (s : ℝ) (m : ℕ) (I : Finset (List Bool)) (j : Fin m) :
    MeasurableSet (boxPpt xlo s m I j) := by
  sorry

/-- **`A` maps the cells of `[-1,1)^d` onto the book's cells**: `boxCell q = A '' cell q`. -/
theorem boxCell_eq_image (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (q : List Bool) :
    boxCell xlo s q = toBox xlo s '' cell (d := d) q := by
  sorry

/-- **The book's cells, explicitly** (Dfn-RP on the cube root box): the cell of `q` is the half-open box with lower
corner `xlo + (s/2)((box q).1 + 1)` and widths `(s/2)(box q).2 = s 2^(-nsplit)` (RegularPaving's `width_eq`), the
regular scheme's box of `q` (midpoint bisection, the axes round-robin, which is the first-widest rule on a cube). -/
theorem mem_boxCell (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (q : List Bool) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s q ↔ ∀ i, xlo i + s / 2 * ((Cube.box q).1 i + 1) ≤ x i ∧
      x i < xlo i + s / 2 * ((Cube.box q).1 i + 1) + s / 2 * (Cube.box q).2 i := by
  sorry

/-- **The book's root cell is the cube root box** `[xlo_1, xlo_1 + s) x ... x [xlo_d, xlo_d + s)`. -/
theorem mem_boxCell_nil (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s [] ↔ ∀ i, xlo i ≤ x i ∧ x i < xlo i + s := by
  sorry

/-- **Labels go to labels**: a point lies in the book's cell of `q` exactly when it lies in the root box and `q` is the
depth-`|q|` label of its image under `A⁻¹` (CorCoarsen's `mem_cell_iff`). -/
theorem mem_boxCell_iff (xlo : Fin d → ℝ) (s : ℝ) (q : List Bool) (x : Fin d → ℝ) :
    x ∈ boxCell xlo s q ↔ x ∈ boxCell xlo s [] ∧ q = locate (ofBox xlo s x) q.length := by
  sorry

/-- **The book's deep cells are small** (Lem-Aspect (iv) on the cube root box, through RegularPaving's `small_of_deep`).
-/
theorem boxCell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y ∈ boxCell xlo s q, ∀ z ∈ boxCell xlo s q, dist y z < γ := by
  sorry

/-- For a side `s > 0`, the deep padded book cells are small: for every `γ > 0` there is a depth `k` such that, for
every `v` with `k ≤ odep v`, any two points of `boxOcell xlo s v` are at distance less than `γ`. -/
theorem boxOcell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) : ∀ γ > 0, ∃ k, ∀ v, k ≤ odep v →
    ∀ y ∈ boxOcell xlo s v, ∀ z ∈ boxOcell xlo s v, dist y z < γ := by
  sorry

/-- If every book cell `boxCell xlo s q` has finite `ν`-measure, then so has every padded book cell:
`ν (boxOcell xlo s v) ≠ ∞` for every `v`. -/
theorem boxOcell_ne_top (xlo : Fin d → ℝ) (s : ℝ) (ν : Measure (Fin d → ℝ))
    (hcellfin : ∀ q, ν (boxCell xlo s q) ≠ ∞) : ∀ v, ν (boxOcell xlo s v) ≠ ∞ := by
  sorry

/-- The cells of a partition of the cube root box are disjoint (CorCoarsen's `disjoint_ppt`, carried by `A`). -/
theorem disjoint_boxPpt (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    Pairwise (Function.onFun Disjoint (boxPpt xlo s m I)) := by
  sorry

/-- The cells of a partition cover the cube root box (CorCoarsen's `cover_ppt`, carried by `A`). -/
theorem boxCell_subset_iUnion (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    boxCell xlo s [] ⊆ ⋃ j, boxPpt xlo s m I j := by
  sorry

/-- **Condition (b) on the cube root box**: the partitions have at most `8^m` labelled traces on any sample
(CorCoarsen's `card_cellTraces_le` on the images). -/
theorem card_cellTraces_box_le (xlo : Fin d → ℝ) (s : ℝ) {m n : ℕ} (hm1 : 1 ≤ m) (x : Fin n → Fin d → ℝ) :
    (cellTraces (fun I : Finset (List Bool) => boxPpt xlo s m I) x).card ≤ 8 ^ m := by
  sorry

/-- The padded shallow cells of the partition of a tree `S` with at most `m` leaves lie in the union of the book's cells
of the leaves of depth `< k` (the book's `U_n`). -/
theorem nodeUnion_subset (xlo : Fin d → ℝ) (s : ℝ) {m : ℕ} {S : Finset (List Bool)} (hS : Good m S) (k : ℕ) :
    nodeUnion (boxOcell xlo s) (shallowNodes odep (plab m S) k)
      ⊆ ⋃ u ∈ (leavesOf S).filter (fun u => u.length < k), boxCell xlo s u := by
  sorry

/-- **Every book cell has finite volume.** -/
theorem volume_boxCell_ne_top (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (q : List Bool) :
    volume (boxCell xlo s q) ≠ ∞ := by
  sorry

/-- **Lebesgue measure satisfies `hνsmall` on the book's cells**: the deep cells have small volume (Cube's
`volume_cell_small`, on the cube root box). -/
theorem volume_boxCell_small (xlo : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → volume (boxCell xlo s q) < δ := by
  sorry

/-! ### The book's counts, and SEBTreeMC on the cube root box -/

/-- **The count table counts the book's cells**: for points in the root box and `|u| <= D`, `mass = #(u)`, the number of
points in the book's cell of `u` (CorCoarsen's `mass_cmap`). -/
theorem mass_bookCmap {n D : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ)
    (hx : ∀ j, x j ∈ boxCell xlo s []) {u : List Bool} (hu : u.length ≤ D) :
    ((mass (bookCmap xlo s D x) u : ℕ) : ℝ) = cnt (boxCell xlo s u) x := by
  sorry

/-- With no depth cap, the all-depth counts are the book's cell counts (ConsistencyDinf's `nodeCnt_eq_cnt`). -/
theorem nodeCnt_box_eq_cnt {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ)
    (hx : ∀ j, x j ∈ boxCell xlo s []) (u : List Bool) :
    ((nodeCnt (fun j => ofBox xlo s (x j)) u : ℕ) : ℝ) = cnt (boxCell xlo s u) x := by
  sorry

/-- A terminal state exists for every depth cap (`thm_consistency_book`'s `hT` is instantiable). -/
theorem exists_bookTerminal {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (x : Fin n → Fin d → ℝ) {cap mbar : ℕ}
    (hmbar : 1 ≤ mbar) (Dopt : Option ℕ) : ∃ S, BookTerminal xlo s Dopt cap mbar x S := by
  sorry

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
  sorry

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
      atTop (𝓝 0) := by
  sorry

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
  sorry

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
      atTop (𝓝 0) := by
  sorry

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
      atTop (𝓝 0) := by
  sorry

end Main

end ProveDog.DecisionTheory.L1MDE.ConsistencyCube
