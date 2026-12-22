/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Map
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise

/-!
# Cor-Coarsen, the threshold merge is consistent: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen (three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof module. It
is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. Its Mathlib imports are the proof module's (less its tactic files), and the source's
`variable`, `open` and `section Main` scaffolding is kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.CorCoarsen` (in the v4.32 development). The theorems move from the
namespace `ProveDog.DecisionTheory.VC.RP` (shared with the old `VC.RegularPaving`) to the per-module namespace
`ProveDog.DecisionTheory.VC.CorCoarsen`; the statements are otherwise the source's, character for character. No theorem
sits in the Defs layer. They name this module's definitions, from its Defs layer, and, from the closure, definitions
only, which now live in per-module namespaces that this file opens: the geometric cell's `axis`, `box` and `cell`
(`ProveDog.RegularPaving.Cube`, the old `VC.RegularPaving`, whose definitions have no alias), `AncOrSelf` and `truncate`
(`ProveDog.RegularPaving.Labels`), `AtDepth`, `total`, `mass` and `countOf` (`ProveDog.RegularPaving.CountMap`),
`leavesOf`, `leafSet` and `internalSet` (`ProveDog.RegularPaving.ThresholdPaving`), `nodeUnion` and `shallowNodes`
(`ProveDog.DecisionTheory.VC.Coarsen`: `shallow_cnt_le`'s statement names them by their short names, unchanged), `cnt`
(`EmpiricalHoeffding`), `cellTraces` (`LugosiNobel`), `firstN` (`GlivenkoCantelli`) and `histo` (`HistogramDev`).
`ProveDog.DecisionTheory.VC.RP` is not opened: it holds only deprecated aliases of old theorem names, and the
definitions these statements name are reached through the opens above.

One theorem moves in (CorMergeNoG's generic lemma moves beside CorCoarsen): `cell_prob_small` (deep cells have small
probability), from `ProveDog.DecisionTheory.L1MDE.CorMergeNoG`, docstring and statement character for character, as the
last declaration before `section Main`. It names only the geometric cell's `cell` and Mathlib (`ℝ≥0∞` under `open scoped
ENNReal`, as there). `CorMergeNoG` no longer holds it and cites it here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.CorCoarsen

open MeasureTheory ProbabilityTheory Filter Finset Topology
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.RegularPaving.Cube ProveDog.DecisionTheory.VC.Coarsen
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel
  ProveDog.DecisionTheory.VC.GlivenkoCantelli ProveDog.DecisionTheory.VC.HistogramDev
open scoped ENNReal Classical

variable {d : ℕ} [NeZero d]

/-! ### Point location in the regular paving -/

/-- Every width of the box of a label is positive: `0 < (box q).2 i` for every label `q` and every coordinate `i`. -/
lemma width_pos (q : List Bool) (i : Fin d) : 0 < (box q).2 i := by
  sorry

/-- The lower corner of the box of the child label `b :: q`, in coordinate `i`: if `i` is the split axis
`axis q.length`, it is the lower corner of `box q` plus half its width there when `b` is `true`, and the lower corner
of `box q` when `b` is `false`; in every other coordinate it is the lower corner of `box q`. -/
lemma box_fst_cons (b : Bool) (q : List Bool) (i : Fin d) :
    (box (b :: q)).1 i = if axis (d := d) q.length = i then
      (if b then (box q).1 i + (box q).2 i / 2 else (box q).1 i) else (box q).1 i := by
  sorry

/-- A point `x` lies in the cell of `true :: q` exactly when it lies in the cell of `q` and its coordinate along the
split axis `axis q.length` is at least the midpoint `mid q`. -/
lemma mem_cell_true (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (true :: q) ↔ x ∈ cell q ∧ mid (d := d) q ≤ x (axis (d := d) q.length) := by
  sorry

/-- A point `x` lies in the cell of `false :: q` exactly when it lies in the cell of `q` and its coordinate along the
split axis `axis q.length` is less than the midpoint `mid q`. -/
lemma mem_cell_false (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (false :: q) ↔ x ∈ cell q ∧ x (axis (d := d) q.length) < mid (d := d) q := by
  sorry

/-- A child cell lies in its parent cell: `cell (b :: q) ⊆ cell q`. -/
lemma cell_cons_subset (b : Bool) (q : List Bool) : cell (d := d) (b :: q) ⊆ cell q := by
  sorry

/-- Every cell lies in the root box: `cell q ⊆ cell []` for every label `q`. -/
lemma cell_subset_root : ∀ q : List Bool, cell (d := d) q ⊆ cell [] := by
  sorry

/-- The location `locate x L` of a point `x` at depth `L` is a label of length `L`, for every `L`. -/
lemma length_locate (x : Fin d → ℝ) : ∀ L, (locate x L).length = L := by
  sorry

/-- A point `x` of the root box lies in the cell of its location `locate x L`, for every depth `L`. -/
lemma mem_cell_locate {x : Fin d → ℝ} (hx : x ∈ cell (d := d) []) : ∀ L, x ∈ cell (locate x L) := by
  sorry

/-- If a point `x` lies in the cell of `q`, then `q` is the location of `x` at depth `|q|`: `q = locate x q.length`.
-/
lemma eq_locate {x : Fin d → ℝ} : ∀ {q : List Bool}, x ∈ cell (d := d) q → q = locate x q.length := by
  sorry

/-- **A point lies in the cell of `q` exactly when `q` is its location at depth `|q|`.** -/
lemma mem_cell_iff (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (d := d) q ↔ x ∈ cell (d := d) [] ∧ q = locate x q.length := by
  sorry

/-- Dropping the first `j` entries of the location of `x` at depth `L + j` gives its location at depth `L`:
`(locate x (L + j)).drop j = locate x L`, for every `j`. -/
lemma locate_drop (x : Fin d → ℝ) (L : ℕ) : ∀ j, (locate x (L + j)).drop j = locate x L := by
  sorry

lemma truncate_locate (x : Fin d → ℝ) {L D : ℕ} (h : L ≤ D) : truncate L (locate x D) = locate x L := by
  sorry

/-- Two cells that meet are nested: one label is an ancestor of (or equal to) the other. -/
lemma ancOrSelf_of_mem_cells {u w : List Bool} {x : Fin d → ℝ} (hu : x ∈ cell (d := d) u)
    (hw : x ∈ cell (d := d) w) : AncOrSelf u w ∨ AncOrSelf w u := by
  sorry

/-! ### The partitions: the leaves of a tree, padded with empty cells -/

/-- A padded node `v` belongs to `oshallow k` exactly when its depth `odep v` is less than `k`. -/
lemma mem_oshallow (k : ℕ) (v : Option (List Bool)) : v ∈ oshallow k ↔ odep v < k := by
  sorry

/-- Every padded cell `ocell v` (the empty set for `v = none`) is measurable. -/
lemma measurableSet_ocell : ∀ v, MeasurableSet (ocell (d := d) v) := by
  sorry

/-- Deep padded cells are small: for every `γ > 0` there is a depth `k` such that, for every `v` with `k ≤ odep v`,
any two points of `ocell v` are at distance less than `γ`. -/
lemma osmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ odep v → ∀ y ∈ ocell (d := d) v, ∀ z ∈ ocell (d := d) v,
    dist y z < γ := by
  sorry

/-- If every cell has finite `ν`-measure, then so has every padded cell: `ν (ocell v) ≠ ∞` for every `v`. -/
lemma ocell_ne_top (ν : Measure (Fin d → ℝ)) (hfin : ∀ q, ν (cell (d := d) q) ≠ ∞) :
    ∀ v, ν (ocell (d := d) v) ≠ ∞ := by
  sorry

/-- For `m ≥ 1`, the empty set of internal nodes (the tree whose only leaf is the root) is good: `Good m ∅`. -/
lemma good_empty {m : ℕ} (hm1 : 1 ≤ m) : Good m ∅ := by
  sorry

/-- For `m ≥ 1`, the selected tree `sel m I` is good, for every finite set `I` of labels. -/
lemma good_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) : Good m (sel m I) := by
  sorry

/-- For `m ≥ 1`, selecting twice is selecting once: `sel m (sel m I) = sel m I`, for every finite set `I` of labels.
-/
lemma sel_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) : sel m (sel m I) = sel m I := by
  sorry

/-- A label that the leaf labelling of `I` returns is a leaf of `I`: `leafLab I j = some u` gives `u ∈ leavesOf I`. -/
lemma leafLab_mem {I : Finset (List Bool)} {j : ℕ} {u : List Bool} (h : leafLab I j = some u) :
    u ∈ leavesOf I := by
  sorry

/-- The leaf labelling is injective where it returns a label: `leafLab I j = some u` and `leafLab I j' = some u` give
`j = j'`. -/
lemma leafLab_inj {I : Finset (List Bool)} {j j' : ℕ} {u : List Bool} (h : leafLab I j = some u)
    (h' : leafLab I j' = some u) : j = j' := by
  sorry

/-- Every leaf `u` of `I` is labelled: some index `j` less than the number of leaves of `I` has
`leafLab I j = some u`. -/
lemma exists_leafLab {I : Finset (List Bool)} {u : List Bool} (hu : u ∈ leavesOf I) :
    ∃ j, j < (leavesOf I).card ∧ leafLab I j = some u := by
  sorry

/-- For `m ≥ 1`, the partition does not change when `I` is replaced by its selected tree:
`ppt m (sel m I) j = ppt m I j` for every finite set `I` of labels and every `j`. -/
lemma ppt_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) (j : Fin m) :
    ppt (d := d) m (sel m I) j = ppt m I j := by
  sorry

/-- **The cells of a partition are disjoint**: two leaves of a tree are never nested. -/
lemma disjoint_ppt {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    Pairwise (Function.onFun Disjoint (ppt (d := d) m I)) := by
  sorry

/-- **The cells of a partition cover the root box.** -/
lemma cover_ppt {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    cell (d := d) [] ⊆ ⋃ j, ppt (d := d) m I j := by
  sorry

/-! ### Condition (b): the partitions with at most `m` leaves, counted -/

/-- Every node of a good tree is shallower than `m`. -/
lemma length_lt_of_good {m : ℕ} {I : Finset (List Bool)} (hI : Good m I) {u : List Bool} (hu : u ∈ I) :
    u.length < m := by
  sorry

/-- Every good tree belongs to the family of good trees: `Good m J` gives `J ∈ goodFam m`. -/
lemma mem_goodFam {m : ℕ} {J : Finset (List Bool)} (hJ : Good m J) : J ∈ goodFam m := by
  sorry

/-- **At most `8^m` trees with at most `m` leaves** (Catalan: at most `4^k` with `k` internal nodes). -/
lemma card_goodFam_le (m : ℕ) : (goodFam m).card ≤ 8 ^ m := by
  sorry

/-- **Condition (b)**: on any sample, the partitions have at most `8^m` labelled traces. -/
lemma card_cellTraces_le {m n : ℕ} (hm1 : 1 ≤ m) (x : Fin n → Fin d → ℝ) :
    (cellTraces (fun I : Finset (List Bool) => ppt (d := d) m I) x).card ≤ 8 ^ m := by
  sorry

/-! ### The sample's count map, and condition (M2) -/

/-- The count map `cmap D x` of a sample `x` of `n` points is at depth `D`: every label it stores has length `D`. -/
lemma atDepth_cmap (D : ℕ) {n : ℕ} (x : Fin n → Fin d → ℝ) : AtDepth D (cmap D x) := by
  sorry

/-- The count map `cmap D x` of a sample `x` of `n` points has total count `n`, for every depth `D`. -/
lemma total_cmap (D : ℕ) {n : ℕ} (x : Fin n → Fin d → ℝ) : total (cmap D x) = n := by
  sorry

/-- The count of a label `l` in `countOf xs`, as a real number, is the number of entries of the list `xs` equal to
`l`: the sum over the entries `a` of `xs` of `1` if `a = l` and `0` otherwise. -/
lemma countOf_apply (xs : List (List Bool)) (l : List Bool) :
    ((countOf xs l : ℕ) : ℝ) = (xs.map fun a => if a = l then (1 : ℝ) else 0).sum := by
  sorry

/-- **The count of a cell is the number of sample points in it**, for a sample in the root box. -/
lemma mass_cmap {n D : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    {u : List Bool} (hu : u.length ≤ D) : ((mass (cmap D x) u : ℕ) : ℝ) = cnt (cell u) x := by
  sorry

/-- The count `cnt C x` of the points of a sample `x` in a set `C` is nonnegative, for every type `X`, set `C` and
sample `x` of `n` points. -/
lemma cnt_nonneg_rp {X : Type*} {n : ℕ} (C : Set X) (x : Fin n → X) : 0 ≤ cnt C x := by
  sorry

/-- Counting is subadditive over a finite union: `cnt (⋃ v ∈ T, C v) x ≤ ∑ v ∈ T, cnt (C v) x`, for every family of
sets `C` indexed by `V`, finite set `T` of indices and sample `x` of `n` points. -/
lemma cnt_biUnion_le_rp {X V : Type*} {n : ℕ} (C : V → Set X) (T : Finset V) (x : Fin n → X) :
    cnt (⋃ v ∈ T, C v) x ≤ ∑ v ∈ T, cnt (C v) x := by
  sorry

/-- **(M2) for one sample**: the cells of depth less than `k` of the threshold paving hold at most `2^k cap`
points, once `k ≤ D`. -/
lemma shallow_cnt_le {n D cap k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) :
    cnt (nodeUnion ocell (shallowNodes odep
      (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) k)) x ≤ (2 : ℝ) ^ k * cap := by
  sorry

/-! ### Deep cells have small probability, moved from `CorMergeNoG` -/

/-- **Deep cells have small probability**: if the cells' `ν`-mass shrinks with depth and `P` has an integrable
density with respect to `ν`, then `P(cell q) < ε` once `q` is deep enough (absolute continuity of the integral). -/
lemma cell_prob_small (ν : Measure (Fin d → ℝ)) (P : Measure (Fin d → ℝ)) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f ν) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ) :
    ∀ ε > 0, ∃ k, ∀ q : List Bool, k ≤ q.length → (P (cell (d := d) q)).toReal < ε := by
  sorry

/-! ### Cor-Coarsen -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The nonempty cells of the partition at `n` are exactly the leaves of `s*_n`. -/
lemma plab_thr_iff (D cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) (u : List Bool) :
    (∃ j, plab (mb D cap n) (thr D cap ξ n ω) j = some u)
      ↔ u ∈ leafSet (D n) (cap n) (cmap (D n) (firstN ξ n ω)) := by
  sorry

/-- **Cor-Coarsen: the threshold merge is consistent.** If `D_n -> oo`, `D_n / (cap_n + 1) -> 0` and
`cap_n / n -> 0`, the histogram on the leaves of the threshold paving `s*_n` cut off at depth `D_n` satisfies
`int |f - f_n| dν -> 0` almost surely, for every density `f` of a law on the root box. -/
theorem cor_coarsen (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (cell (d := d) q) ≠ ∞)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (D cap : ℕ → ℕ) (hD : Tendsto D atTop atTop)
    (hDcap : Tendsto (fun n => (D n : ℝ) / (cap n + 1)) atTop (𝓝 0))
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (ppt (mb D cap n) (thr D cap ξ n ω))
        (fun k => cnt (ppt (d := d) (mb D cap n) (thr D cap ξ n ω) k) (firstN ξ n ω) / n) y| ∂ν)
      atTop (𝓝 0) := by
  sorry

end Main

end ProveDog.DecisionTheory.VC.CorCoarsen
