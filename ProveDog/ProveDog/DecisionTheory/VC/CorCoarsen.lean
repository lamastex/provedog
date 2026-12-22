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
public import ProveDogDefs.ProveDog.RegularPaving.PavingCount
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.RegularPaving.Cube
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.PavingCount
public import ProveDog.ProveDog.DecisionTheory.VC.Coarsen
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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Cor-Coarsen, the threshold merge is consistent: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen. Of the three layers, this is the proof layer.
The fourteen definitions (`mid`, `locate`, `ocell`, `odep`, `oshallow`, `Good`, `sel`, `leafLab`, `plab`, `ppt`,
`goodFam`, `cmap`, `mb`, `thr`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.CorCoarsen`, which this module never imports. It imports the Defs layers
the Statements import, the proof modules of RegularPaving's Cube, Labels, CountMap, ThresholdPaving and PavingCount
(for their frozen theorems `width_eq`, `measurableSet_cell`, `small_of_deep`; `truncate_of_le`, `truncate_length`;
`atDepth_countOf`, `total_countOf`, `countOf_nil`, `countOf_cons`, `coarsen_countOf`; `mem_leavesOf`, `card_leavesOf`,
`leafOf_unique`, `exists_leafOf`, `ancClosed_internalSet`, `card_leafSet_le`, `shallow_leaves_mass_le`;
`card_family_le_four_pow`, cited fully qualified since PavingCount is not opened), and of Coarsen (for its frozen
`consistency_of_coarsening`, opened), every one cited, never re-proved; the Statements' Mathlib files; and five tactic
files (`linarith` / `nlinarith`, `norm_num`, `positivity`, `ring`, `split_ifs`).

Split after the fact from `ProveDog.DecisionTheory.VC.CorCoarsen` (in the v4.32 development). The theorems move from
the namespace `ProveDog.DecisionTheory.VC.RP` (shared with the old `VC.RegularPaving`) to the per-module namespace
`ProveDog.DecisionTheory.VC.CorCoarsen`; the statements are otherwise the source's, character for character. One
theorem moves in, last before `section Main`: `cell_prob_small`, from `ProveDog.DecisionTheory.L1MDE.CorMergeNoG`
(docstring and statement character for character); `CorMergeNoG` no longer holds it and cites it here (ported in
parallel, by its frozen Statements name).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/CorCoarsen.lean` (namespace `ProveDog.DecisionTheory.VC.RP`) together with
`cell_prob_small` from `provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/CorMergeNoG.lean` (l.227-247, namespace
`ProveDog.DecisionTheory.L1MDE.CorMergeNoG`). The source's `open ProveDog.DecisionTheory.VC.RegularPaving` and
`IasCert.L1MDE.{Labels, CountMap, ThresholdPaving, PavingCount}` are read as the Statements' `open` lines, kept exactly:
`axis`, `box`, `cell` (Cube), `AncOrSelf`, `truncate` (Labels), `AtDepth`, `total`, `mass`, `countOf` (CountMap),
`leavesOf`, `leafSet`, `internalSet` (ThresholdPaving), `nodeUnion`, `shallowNodes` and `consistency_of_coarsening`
(Coarsen, opened) are read in their release homes. Every hypothesis is the statement's own; no statement's text
changes; the order is the Statements'. Where a proof departs from the source's:
- Two names the Statements do not open are cited fully qualified: `ProveDog.RegularPaving.PavingCount.
  card_family_le_four_pow` (`card_goodFam_le`; the source's `PavingCount` was opened there) and
  `ProveDog.DecisionTheory.VC.Trace.traceOf` (`card_cellTraces_le`; the source read it through LugosiNobel's own
  internal `open`, which is not re-exported).
- `truncate_locate`: the source's `Nat.exists_eq_add_of_le` / `Nat.add_sub_cancel_left` step becomes a direct
  existence witness (`⟨D - L, by omega⟩`) and a named rewrite type (`show L + j - L = j by omega`), PORT LESSON 4.
- Generic `ℕ` order lemmas become their `Nat.` forms (PORT LESSON 3): `le_total` -> `Nat.le_total`
  (`ancOrSelf_of_mem_cells`), `lt_of_lt_of_le` -> `Nat.lt_of_lt_of_le` (`plab_thr_iff`).
- `mem_oshallow`: the source's `simp [oshallow, odep]` leaves the filter membership unsolved at v4.36. `first` puts a direct proof first (`unfold oshallow`, `rw [Finset.mem_filter]`,
  then `Finset.mem_insert_self`, or `Finset.mem_insert_of_mem` with `Finset.mem_image.2` and `mem_shallow`) and a
  `simp` form second, each closing its goal on its own.
- `box_fst_cons`: `first` keeps the source's `by_cases` / `simp [box]` step, against `box`'s `rfl` unfolding with
  `Function.update_self` / `Function.update_of_ne`, as the green `Cube.box_snd_cons` does for the width component.
- `shallow_cnt_le`: as the parallel `CorMergeNoG.shallow_cnt_le_star` port keeps its analogous `shallow_star_mass_le`
  step, `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `hsel` (`if_pos hgood` against `unfold sel; simp [hgood]`), `h0` (`simp [ocell, cnt]` against `unfold cnt; simp
  [ocell]`), the membership extraction of `hsub` (`simp only [shallowNodes, ...]` against `unfold shallowNodes` with
  `Finset.mem_image.1`), and a new named `hnone` (`none ∉ ...`, the source's inline `Finset.sum_insert (by simp)`
  argument, by `simp` against `Finset.mem_image.1` and `cases`); the closing `rw [...]; rfl` becomes `rw [...];
  all_goals rfl` (PORT LESSON 5).
- `cor_coarsen`: as the parallel `CorMergeNoG.cor_mergeNoG` port derisks its structurally identical steps, `first`
  keeps the source's step first and a direct proof second, each closing its goal on its own, in: `hm1`
  (`unfold mb; omega` against `Nat.le_add_right`); the two casts to `(0 : ℝ) < n` (`exact_mod_cast` against
  `Nat.cast_pos.mpr`); `hmb`'s `h2` (`div_le_div_iff₀` against `div_le_iff₀` / `le_div_iff₀`) and its closing step
  (`unfold mb; push_cast; rw [add_div]; linarith` against a `show` of the cast goal); `ha`'s `hup`
  (`tendsto_one_div_atTop_nhds_zero_nat.add hDcap` against the same with `add_zero` read off) and its nonnegativity
  (`positivity` against `div_nonneg`); `hb`'s `he` (`push_cast; rw [Real.log_pow]; ring` against `Nat.cast_pow` /
  `Nat.cast_ofNat`) and its closing step (`simpa` against `mul_zero` read off); `hM2`'s `hup`
  (`hcap.const_mul` summed via `simpa` against `mul_zero` read off). The source's inline
  `(fun n => Nat.one_le_pow _ _ (by norm_num))` argument of the final call becomes a named `h8`, with a third
  alternative (`Nat.pow_le_pow_left` at base `1`), matching `CorMergeNoG.cor_mergeNoG`'s `h8` exactly, since the two
  theorems close with the same call to `consistency_of_coarsening`.
- Every other step is the source's own proof, unchanged, including the deprecated `if_pos` / `if_neg` / `dif_pos` /
  `dif_neg` rewrites of `leafLab_mem`, `leafLab_inj`, `exists_leafLab`, `sel_sel`, `mass_cmap`, `plab_thr_iff` and
  `shallow_cnt_le` (PORT LESSON 8: they compile with a deprecation warning only).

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
  rw [width_eq]
  positivity

/-- The lower corner of the box of the child label `b :: q`, in coordinate `i`: if `i` is the split axis
`axis q.length`, it is the lower corner of `box q` plus half its width there when `b` is `true`, and the lower corner
of `box q` when `b` is `false`; in every other coordinate it is the lower corner of `box q`. -/
lemma box_fst_cons (b : Bool) (q : List Bool) (i : Fin d) :
    (box (b :: q)).1 i = if axis (d := d) q.length = i then
      (if b then (box q).1 i + (box q).2 i / 2 else (box q).1 i) else (box q).1 i := by
  first
  | (by_cases h : axis (d := d) q.length = i
     · subst h
       simp [box]
     · have h' : i ≠ axis (d := d) q.length := Ne.symm h
       simp [box, h, h'])
  | (have e : (box (d := d) (b :: q)).1
         = Function.update (box (d := d) q).1 (axis (d := d) q.length)
             (if b then (box (d := d) q).1 (axis (d := d) q.length) + (box (d := d) q).2 (axis (d := d) q.length) / 2
              else (box (d := d) q).1 (axis (d := d) q.length)) := rfl
     rw [e]
     by_cases h : axis (d := d) q.length = i
     · subst h
       rw [Function.update_self]
       all_goals simp
     · rw [Function.update_of_ne (Ne.symm h)]
       all_goals simp [h])

/-- A point `x` lies in the cell of `true :: q` exactly when it lies in the cell of `q` and its coordinate along the
split axis `axis q.length` is at least the midpoint `mid q`. -/
lemma mem_cell_true (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (true :: q) ↔ x ∈ cell q ∧ mid (d := d) q ≤ x (axis (d := d) q.length) := by
  have hw := width_pos q (axis (d := d) q.length)
  simp only [cell, Set.mem_setOf_eq, mid]
  constructor
  · intro h
    have ha := h (axis (d := d) q.length)
    simp only [box_fst_cons, box_snd_cons, if_true] at ha
    refine ⟨fun i => ?_, ha.1⟩
    by_cases hi : axis (d := d) q.length = i
    · subst hi
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · have hh := h i
      simp only [box_fst_cons, box_snd_cons, if_neg hi] at hh
      exact hh
  · rintro ⟨h, hm⟩ i
    by_cases hi : axis (d := d) q.length = i
    · subst hi
      simp only [box_fst_cons, box_snd_cons, if_true]
      exact ⟨hm, by linarith [(h (axis (d := d) q.length)).2]⟩
    · simp only [box_fst_cons, box_snd_cons, if_neg hi]
      exact h i

/-- A point `x` lies in the cell of `false :: q` exactly when it lies in the cell of `q` and its coordinate along the
split axis `axis q.length` is less than the midpoint `mid q`. -/
lemma mem_cell_false (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (false :: q) ↔ x ∈ cell q ∧ x (axis (d := d) q.length) < mid (d := d) q := by
  have hw := width_pos q (axis (d := d) q.length)
  simp only [cell, Set.mem_setOf_eq, mid]
  constructor
  · intro h
    have ha := h (axis (d := d) q.length)
    simp only [box_fst_cons, box_snd_cons, if_true, Bool.false_eq_true, if_false] at ha
    refine ⟨fun i => ?_, ha.2⟩
    by_cases hi : axis (d := d) q.length = i
    · subst hi
      exact ⟨ha.1, by linarith [ha.2]⟩
    · have hh := h i
      simp only [box_fst_cons, box_snd_cons, if_neg hi] at hh
      exact hh
  · rintro ⟨h, hm⟩ i
    by_cases hi : axis (d := d) q.length = i
    · subst hi
      simp only [box_fst_cons, box_snd_cons, if_true, Bool.false_eq_true, if_false]
      exact ⟨(h (axis (d := d) q.length)).1, hm⟩
    · simp only [box_fst_cons, box_snd_cons, if_neg hi]
      exact h i

/-- A child cell lies in its parent cell: `cell (b :: q) ⊆ cell q`. -/
lemma cell_cons_subset (b : Bool) (q : List Bool) : cell (d := d) (b :: q) ⊆ cell q := by
  intro x hx
  cases b
  · exact ((mem_cell_false q x).1 hx).1
  · exact ((mem_cell_true q x).1 hx).1

/-- Every cell lies in the root box: `cell q ⊆ cell []` for every label `q`. -/
lemma cell_subset_root : ∀ q : List Bool, cell (d := d) q ⊆ cell []
  | [] => subset_rfl
  | b :: q => (cell_cons_subset b q).trans (cell_subset_root q)

/-- The location `locate x L` of a point `x` at depth `L` is a label of length `L`, for every `L`. -/
lemma length_locate (x : Fin d → ℝ) : ∀ L, (locate x L).length = L
  | 0 => rfl
  | L + 1 => by simp only [locate, List.length_cons, length_locate x L]

/-- A point `x` of the root box lies in the cell of its location `locate x L`, for every depth `L`. -/
lemma mem_cell_locate {x : Fin d → ℝ} (hx : x ∈ cell (d := d) []) : ∀ L, x ∈ cell (locate x L)
  | 0 => hx
  | L + 1 => by
    have ih := mem_cell_locate hx L
    simp only [locate]
    by_cases h : mid (d := d) (locate x L) ≤ x (axis (d := d) (locate x L).length)
    · rw [decide_eq_true h]
      exact (mem_cell_true _ x).2 ⟨ih, h⟩
    · rw [decide_eq_false h]
      exact (mem_cell_false _ x).2 ⟨ih, not_le.mp h⟩

/-- If a point `x` lies in the cell of `q`, then `q` is the location of `x` at depth `|q|`: `q = locate x q.length`.
-/
lemma eq_locate {x : Fin d → ℝ} : ∀ {q : List Bool}, x ∈ cell (d := d) q → q = locate x q.length
  | [], _ => rfl
  | b :: q, h => by
    have ih := eq_locate (cell_cons_subset b q h)
    rw [List.length_cons]
    simp only [locate]
    rw [← ih]
    cases b
    · have h1 := ((mem_cell_false q x).1 h).2
      have h2 : ¬ mid (d := d) q ≤ x (axis (d := d) q.length) := not_le.mpr h1
      simp [h2]
    · have h1 := ((mem_cell_true q x).1 h).2
      simp [h1]

/-- **A point lies in the cell of `q` exactly when `q` is its location at depth `|q|`.** -/
lemma mem_cell_iff (q : List Bool) (x : Fin d → ℝ) :
    x ∈ cell (d := d) q ↔ x ∈ cell (d := d) [] ∧ q = locate x q.length := by
  constructor
  · intro h
    exact ⟨cell_subset_root q h, eq_locate h⟩
  · rintro ⟨h0, h⟩
    rw [h]
    exact mem_cell_locate h0 _

/-- Dropping the first `j` entries of the location of `x` at depth `L + j` gives its location at depth `L`:
`(locate x (L + j)).drop j = locate x L`, for every `j`. -/
lemma locate_drop (x : Fin d → ℝ) (L : ℕ) : ∀ j, (locate x (L + j)).drop j = locate x L
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc]
    simp only [locate, List.drop_succ_cons]
    exact locate_drop x L j

lemma truncate_locate (x : Fin d → ℝ) {L D : ℕ} (h : L ≤ D) : truncate L (locate x D) = locate x L := by
  obtain ⟨j, hj⟩ : ∃ j, D = L + j := ⟨D - L, by omega⟩
  subst hj
  unfold truncate
  rw [length_locate, show L + j - L = j by omega]
  exact locate_drop x L j

/-- Two cells that meet are nested: one label is an ancestor of (or equal to) the other. -/
lemma ancOrSelf_of_mem_cells {u w : List Bool} {x : Fin d → ℝ} (hu : x ∈ cell (d := d) u)
    (hw : x ∈ cell (d := d) w) : AncOrSelf u w ∨ AncOrSelf w u := by
  have hu' := (mem_cell_iff u x).1 hu
  have hw' := (mem_cell_iff w x).1 hw
  rcases Nat.le_total u.length w.length with h | h
  · refine Or.inl ⟨h, ?_⟩
    calc truncate u.length w = truncate u.length (locate x w.length) := by rw [← hw'.2]
      _ = locate x u.length := truncate_locate x h
      _ = u := hu'.2.symm
  · refine Or.inr ⟨h, ?_⟩
    calc truncate w.length u = truncate w.length (locate x u.length) := by rw [← hu'.2]
      _ = locate x w.length := truncate_locate x h
      _ = w := hw'.2.symm

/-! ### The partitions: the leaves of a tree, padded with empty cells -/

/-- A padded node `v` belongs to `oshallow k` exactly when its depth `odep v` is less than `k`. -/
lemma mem_oshallow (k : ℕ) (v : Option (List Bool)) : v ∈ oshallow k ↔ odep v < k := by
  first
  | (unfold oshallow
     rw [Finset.mem_filter]
     refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
     rcases v with _ | q
     · exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, (mem_shallow k q).2 h, rfl⟩))
  | (rcases v with _ | q
     · simp [oshallow]
     · simp [oshallow, mem_shallow, odep])

/-- Every padded cell `ocell v` (the empty set for `v = none`) is measurable. -/
lemma measurableSet_ocell : ∀ v, MeasurableSet (ocell (d := d) v)
  | none => MeasurableSet.empty
  | some q => measurableSet_cell q

/-- Deep padded cells are small: for every `γ > 0` there is a depth `k` such that, for every `v` with `k ≤ odep v`,
any two points of `ocell v` are at distance less than `γ`. -/
lemma osmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ odep v → ∀ y ∈ ocell (d := d) v, ∀ z ∈ ocell (d := d) v,
    dist y z < γ := by
  intro γ hγ
  obtain ⟨k, hk⟩ := small_of_deep (d := d) γ hγ
  refine ⟨k, fun v hv y hy z hz => ?_⟩
  cases v with
  | none => simp [ocell] at hy
  | some q => exact hk q hv y hy z hz

/-- If every cell has finite `ν`-measure, then so has every padded cell: `ν (ocell v) ≠ ∞` for every `v`. -/
lemma ocell_ne_top (ν : Measure (Fin d → ℝ)) (hfin : ∀ q, ν (cell (d := d) q) ≠ ∞) :
    ∀ v, ν (ocell (d := d) v) ≠ ∞
  | none => by simp [ocell]
  | some q => hfin q

/-- For `m ≥ 1`, the empty set of internal nodes (the tree whose only leaf is the root) is good: `Good m ∅`. -/
lemma good_empty {m : ℕ} (hm1 : 1 ≤ m) : Good m ∅ := by
  refine ⟨fun k u hu => by simp at hu, ?_⟩
  simpa [leavesOf] using hm1

/-- For `m ≥ 1`, the selected tree `sel m I` is good, for every finite set `I` of labels. -/
lemma good_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) : Good m (sel m I) := by
  unfold sel
  split_ifs with h
  · exact h
  · exact good_empty hm1

/-- For `m ≥ 1`, selecting twice is selecting once: `sel m (sel m I) = sel m I`, for every finite set `I` of labels.
-/
lemma sel_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) : sel m (sel m I) = sel m I :=
  if_pos (good_sel hm1 I)

/-- A label that the leaf labelling of `I` returns is a leaf of `I`: `leafLab I j = some u` gives `u ∈ leavesOf I`. -/
lemma leafLab_mem {I : Finset (List Bool)} {j : ℕ} {u : List Bool} (h : leafLab I j = some u) :
    u ∈ leavesOf I := by
  unfold leafLab at h
  by_cases hj : j < (leavesOf I).card
  · rw [dif_pos hj, Option.some.injEq] at h
    rw [← h]
    exact ((leavesOf I).equivFin.symm ⟨j, hj⟩).2
  · rw [dif_neg hj] at h
    exact absurd h (by simp)

/-- The leaf labelling is injective where it returns a label: `leafLab I j = some u` and `leafLab I j' = some u` give
`j = j'`. -/
lemma leafLab_inj {I : Finset (List Bool)} {j j' : ℕ} {u : List Bool} (h : leafLab I j = some u)
    (h' : leafLab I j' = some u) : j = j' := by
  unfold leafLab at h h'
  by_cases hj : j < (leavesOf I).card
  · by_cases hj' : j' < (leavesOf I).card
    · rw [dif_pos hj, Option.some.injEq] at h
      rw [dif_pos hj', Option.some.injEq] at h'
      have e := (leavesOf I).equivFin.symm.injective (Subtype.ext (h.trans h'.symm))
      exact Fin.mk.inj_iff.mp e
    · rw [dif_neg hj'] at h'
      exact absurd h' (by simp)
  · rw [dif_neg hj] at h
    exact absurd h (by simp)

/-- Every leaf `u` of `I` is labelled: some index `j` less than the number of leaves of `I` has
`leafLab I j = some u`. -/
lemma exists_leafLab {I : Finset (List Bool)} {u : List Bool} (hu : u ∈ leavesOf I) :
    ∃ j, j < (leavesOf I).card ∧ leafLab I j = some u := by
  refine ⟨((leavesOf I).equivFin ⟨u, hu⟩).1, ((leavesOf I).equivFin ⟨u, hu⟩).2, ?_⟩
  unfold leafLab
  rw [dif_pos ((leavesOf I).equivFin ⟨u, hu⟩).2]
  simp

/-- For `m ≥ 1`, the partition does not change when `I` is replaced by its selected tree:
`ppt m (sel m I) j = ppt m I j` for every finite set `I` of labels and every `j`. -/
lemma ppt_sel {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) (j : Fin m) :
    ppt (d := d) m (sel m I) j = ppt m I j := by
  unfold ppt plab
  rw [sel_sel hm1]

/-- **The cells of a partition are disjoint**: two leaves of a tree are never nested. -/
lemma disjoint_ppt {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    Pairwise (Function.onFun Disjoint (ppt (d := d) m I)) := by
  intro j j' hjj'
  have hJ := good_sel hm1 I
  show Disjoint (ocell (leafLab (sel m I) (j : Fin m).1)) (ocell (leafLab (sel m I) (j' : Fin m).1))
  rcases hu : leafLab (sel m I) (j : Fin m).1 with _ | u
  · simp [ocell]
  rcases hw : leafLab (sel m I) (j' : Fin m).1 with _ | w
  · simp [ocell]
  simp only [ocell]
  rw [Set.disjoint_left]
  intro x hxu hxw
  have huL := (mem_leavesOf hJ.1).1 (leafLab_mem hu)
  have hwL := (mem_leavesOf hJ.1).1 (leafLab_mem hw)
  have huw : u = w := by
    rcases ancOrSelf_of_mem_cells hxu hxw with h | h
    · exact leafOf_unique hJ.1 huL hwL h.2 (truncate_of_le le_rfl)
    · exact (leafOf_unique hJ.1 hwL huL h.2 (truncate_of_le le_rfl)).symm
  subst huw
  exact hjj' (Fin.ext (leafLab_inj hu hw))

/-- **The cells of a partition cover the root box.** -/
lemma cover_ppt {m : ℕ} (hm1 : 1 ≤ m) (I : Finset (List Bool)) :
    cell (d := d) [] ⊆ ⋃ j, ppt (d := d) m I j := by
  intro x hx
  have hJ := good_sel hm1 I
  have hl : ¬ (locate x ((sel m I).sup List.length + 1)) ∈ sel m I := by
    intro h
    have := Finset.le_sup (f := List.length) h
    rw [length_locate] at this
    omega
  obtain ⟨k, hk, hleaf⟩ := exists_leafOf hJ.1 hl
  obtain ⟨j, hj, hjl⟩ := exists_leafLab ((mem_leavesOf hJ.1).2 hleaf)
  refine Set.mem_iUnion.2 ⟨⟨j, lt_of_lt_of_le hj hJ.2⟩, ?_⟩
  show x ∈ ocell (leafLab (sel m I) j)
  rw [hjl]
  show x ∈ cell (truncate k (locate x ((sel m I).sup List.length + 1)))
  rw [length_locate] at hk
  rw [truncate_locate x hk]
  exact mem_cell_locate hx k

/-! ### Condition (b): the partitions with at most `m` leaves, counted -/

/-- Every node of a good tree is shallower than `m`. -/
lemma length_lt_of_good {m : ℕ} {I : Finset (List Bool)} (hI : Good m I) {u : List Bool} (hu : u ∈ I) :
    u.length < m := by
  have hsub : (Finset.range (u.length + 1)).image (fun k => truncate k u) ⊆ I := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
    exact hI.1 k u hu
  have hinj : Set.InjOn (fun k => truncate k u) (Finset.range (u.length + 1) : Set ℕ) := by
    intro a ha b hb hab
    have h1 := congrArg List.length hab
    simp only [truncate_length] at h1
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have hl := card_leavesOf hI.1
  have h2 := hI.2
  omega

/-- Every good tree belongs to the family of good trees: `Good m J` gives `J ∈ goodFam m`. -/
lemma mem_goodFam {m : ℕ} {J : Finset (List Bool)} (hJ : Good m J) : J ∈ goodFam m :=
  Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (fun u hu => (mem_shallow m u).2 (length_lt_of_good hJ hu)), hJ⟩

/-- **At most `8^m` trees with at most `m` leaves** (Catalan: at most `4^k` with `k` internal nodes). -/
lemma card_goodFam_le (m : ℕ) : (goodFam m).card ≤ 8 ^ m := by
  have hfib : (goodFam m).card
      = ∑ k ∈ Finset.range m, ((goodFam m).filter (fun I => I.card = k)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro I hI
    have hg := (Finset.mem_filter.1 hI).2
    have hl := card_leavesOf hg.1
    have h2 := hg.2
    rw [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hfib]
  calc ∑ k ∈ Finset.range m, ((goodFam m).filter (fun I => I.card = k)).card
      ≤ ∑ _k ∈ Finset.range m, 4 ^ m := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine (ProveDog.RegularPaving.PavingCount.card_family_le_four_pow _ ?_).trans
          (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.1 hk).le)
        intro I hI
        rw [Finset.mem_filter] at hI
        exact ⟨(Finset.mem_filter.1 hI.1).2.1, hI.2⟩
    _ = m * 4 ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 ^ m * 4 ^ m := by
        first
        | exact Nat.mul_le_mul_right _ (@Nat.lt_two_pow_self m).le
        | (have hm2 : ∀ k : ℕ, k ≤ 2 ^ k := by
             intro k
             induction k with
             | zero => omega
             | succ j ih =>
               have h1 : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
               rw [pow_succ]
               omega
           exact Nat.mul_le_mul_right _ (hm2 m))
    _ = 8 ^ m := by rw [← mul_pow]; norm_num

/-- **Condition (b)**: on any sample, the partitions have at most `8^m` labelled traces. -/
lemma card_cellTraces_le {m n : ℕ} (hm1 : 1 ≤ m) (x : Fin n → Fin d → ℝ) :
    (cellTraces (fun I : Finset (List Bool) => ppt (d := d) m I) x).card ≤ 8 ^ m := by
  have hsub : cellTraces (fun I : Finset (List Bool) => ppt (d := d) m I) x
      ⊆ (goodFam m).image
        (fun J => fun k => ProveDog.DecisionTheory.VC.Trace.traceOf (ppt (d := d) m J k) x) := by
    intro τ hτ
    simp only [cellTraces, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨I, rfl⟩ := hτ
    refine Finset.mem_image.2 ⟨sel m I, mem_goodFam (good_sel hm1 I), ?_⟩
    funext k
    rw [ppt_sel hm1 I k]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_goodFam_le m))

/-! ### The sample's count map, and condition (M2) -/

/-- The count map `cmap D x` of a sample `x` of `n` points is at depth `D`: every label it stores has length `D`. -/
lemma atDepth_cmap (D : ℕ) {n : ℕ} (x : Fin n → Fin d → ℝ) : AtDepth D (cmap D x) := by
  apply atDepth_countOf
  intro l hl
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
  exact length_locate _ _

/-- The count map `cmap D x` of a sample `x` of `n` points has total count `n`, for every depth `D`. -/
lemma total_cmap (D : ℕ) {n : ℕ} (x : Fin n → Fin d → ℝ) : total (cmap D x) = n := by
  unfold cmap
  rw [total_countOf, List.length_map, List.length_finRange]

/-- The count of a label `l` in `countOf xs`, as a real number, is the number of entries of the list `xs` equal to
`l`: the sum over the entries `a` of `xs` of `1` if `a = l` and `0` otherwise. -/
lemma countOf_apply (xs : List (List Bool)) (l : List Bool) :
    ((countOf xs l : ℕ) : ℝ) = (xs.map fun a => if a = l then (1 : ℝ) else 0).sum := by
  induction xs with
  | nil => simp [countOf_nil]
  | cons a xs ih =>
    rw [countOf_cons, Finsupp.add_apply, Nat.cast_add, ih, List.map_cons, List.sum_cons,
      Finsupp.single_apply]
    split_ifs <;> simp

/-- **The count of a cell is the number of sample points in it**, for a sample in the root box. -/
lemma mass_cmap {n D : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    {u : List Bool} (hu : u.length ≤ D) : ((mass (cmap D x) u : ℕ) : ℝ) = cnt (cell u) x := by
  unfold mass cmap
  rw [coarsen_countOf, countOf_apply, List.map_map, List.map_map, ← Fin.sum_univ_def]
  unfold cnt
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp, Set.indicator_apply, Pi.one_apply]
  rw [truncate_locate (x j) hu]
  have hiff := mem_cell_iff u (x j)
  by_cases h : x j ∈ cell u
  · rw [if_pos (hiff.1 h).2.symm, if_pos h]
  · rw [if_neg (fun e => h (hiff.2 ⟨hx j, e.symm⟩)), if_neg h]

/-- The count `cnt C x` of the points of a sample `x` in a set `C` is nonnegative, for every type `X`, set `C` and
sample `x` of `n` points. -/
lemma cnt_nonneg_rp {X : Type*} {n : ℕ} (C : Set X) (x : Fin n → X) : 0 ≤ cnt C x :=
  Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Counting is subadditive over a finite union: `cnt (⋃ v ∈ T, C v) x ≤ ∑ v ∈ T, cnt (C v) x`, for every family of
sets `C` indexed by `V`, finite set `T` of indices and sample `x` of `n` points. -/
lemma cnt_biUnion_le_rp {X V : Type*} {n : ℕ} (C : V → Set X) (T : Finset V) (x : Fin n → X) :
    cnt (⋃ v ∈ T, C v) x ≤ ∑ v ∈ T, cnt (C v) x := by
  unfold cnt
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h : x j ∈ ⋃ v ∈ T, C v
  · obtain ⟨v, hv, hjv⟩ := Set.mem_iUnion₂.1 h
    rw [Set.indicator_of_mem h]
    calc (1 : X → ℝ) (x j) = (C v).indicator (1 : X → ℝ) (x j) := by rw [Set.indicator_of_mem hjv]
      _ ≤ ∑ v ∈ T, (C v).indicator (1 : X → ℝ) (x j) :=
        Finset.single_le_sum (f := fun v => (C v).indicator (1 : X → ℝ) (x j))
          (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hv
  · rw [Set.indicator_apply, if_neg h]
    exact Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- **(M2) for one sample**: the cells of depth less than `k` of the threshold paving hold at most `2^k cap`
points, once `k ≤ D`. -/
lemma shallow_cnt_le {n D cap k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) :
    cnt (nodeUnion ocell (shallowNodes odep
      (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) k)) x ≤ (2 : ℝ) ^ k * cap := by
  have hcD : AtDepth D (cmap D x) := atDepth_cmap D x
  have hgood : Good (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D) := by
    refine ⟨ancClosed_internalSet hcD, ?_⟩
    have h := card_leafSet_le (cap := cap) hcD
    rw [total_cmap] at h
    exact h
  have hsel : sel (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D) = internalSet cap (cmap D x) D := by
    first
    | exact if_pos hgood
    | (unfold sel
       simp [hgood])
  have h0 : cnt (ocell (d := d) none) x = 0 := by
    first
    | (simp [ocell, cnt]; done)
    | (unfold cnt
       simp [ocell])
  have hsub : shallowNodes odep (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) k
      ⊆ insert none (((leafSet D cap (cmap D x)).filter (fun u => u.length < k)).image some) := by
    intro v hv
    have hv' : ∃ j : Fin (1 + D * (n / (cap + 1))),
        odep (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D) j) < k ∧
          plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D) j = v := by
      first
      | (simp only [shallowNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
         exact hv)
      | (unfold shallowNodes at hv
         obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 hv
         exact ⟨j, (Finset.mem_filter.1 hj).2, hjv⟩)
    obtain ⟨j, hjk, rfl⟩ := hv'
    rcases h : plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D) j with _ | u
    · exact Finset.mem_insert_self _ _
    · have hjk' : u.length < k := by
        first
        | (rw [h] at hjk
           exact hjk)
        | exact hjk
      have hl : leafLab (sel (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) j.1 = some u := h
      rw [hsel] at hl
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨leafLab_mem hl, hjk'⟩, rfl⟩)
  have hnone : none ∉ ((leafSet D cap (cmap D x)).filter (fun u => u.length < k)).image some := by
    first
    | (simp; done)
    | (intro hmem
       obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hmem
       cases ha)
  calc cnt (nodeUnion ocell (shallowNodes odep
        (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) k)) x
      ≤ ∑ v ∈ shallowNodes odep (plab (1 + D * (n / (cap + 1))) (internalSet cap (cmap D x) D)) k,
          cnt (ocell v) x := cnt_biUnion_le_rp ocell _ x
    _ ≤ ∑ v ∈ insert none (((leafSet D cap (cmap D x)).filter (fun u => u.length < k)).image some),
          cnt (ocell v) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => cnt_nonneg_rp _ _)
    _ = ∑ u ∈ (leafSet D cap (cmap D x)).filter (fun u => u.length < k), cnt (cell u) x := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h), h0, zero_add]
        all_goals rfl
    _ = ∑ u ∈ (leafSet D cap (cmap D x)).filter (fun u => u.length < k), ((mass (cmap D x) u : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun u hu => (mass_cmap x hx ?_).symm)
        have := (Finset.mem_filter.1 hu).2
        omega
    _ = ((∑ u ∈ (leafSet D cap (cmap D x)).filter (fun u => u.length < k), mass (cmap D x) u : ℕ) : ℝ) :=
        (Nat.cast_sum _ _).symm
    _ ≤ (2 : ℝ) ^ k * cap := by exact_mod_cast shallow_leaves_mass_le hcD hk

/-! ### Deep cells have small probability, moved from `CorMergeNoG` -/

/-- **Deep cells have small probability**: if the cells' `ν`-mass shrinks with depth and `P` has an integrable
density with respect to `ν`, then `P(cell q) < ε` once `q` is deep enough (absolute continuity of the integral). -/
lemma cell_prob_small (ν : Measure (Fin d → ℝ)) (P : Measure (Fin d → ℝ)) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f ν) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ) :
    ∀ ε > 0, ∃ k, ∀ q : List Bool, k ≤ q.length → (P (cell (d := d) q)).toReal < ε := by
  have hs : Tendsto (ν ∘ fun q : List Bool => cell (d := d) q) (Filter.comap List.length atTop) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨k, hk⟩ := hνsmall δ hδ
    rw [Filter.eventually_comap]
    filter_upwards [eventually_ge_atTop k] with b hb q hq
    exact (hk q (by omega)).le
  have hint := hf.tendsto_setIntegral_nhds_zero hs
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp hint) ε hε
  rw [Filter.eventually_comap] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  refine ⟨N, fun q hq => ?_⟩
  have h2 := hN q.length hq q rfl
  rw [Real.dist_eq, sub_zero] at h2
  rw [hP _ (measurableSet_cell (d := d) q)]
  exact lt_of_le_of_lt (le_abs_self _) h2

/-! ### Cor-Coarsen -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The nonempty cells of the partition at `n` are exactly the leaves of `s*_n`. -/
lemma plab_thr_iff (D cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) (u : List Bool) :
    (∃ j, plab (mb D cap n) (thr D cap ξ n ω) j = some u)
      ↔ u ∈ leafSet (D n) (cap n) (cmap (D n) (firstN ξ n ω)) := by
  have hcD := atDepth_cmap (D n) (firstN ξ n ω)
  have hgood : Good (mb D cap n) (thr D cap ξ n ω) := by
    refine ⟨ancClosed_internalSet hcD, ?_⟩
    have h := card_leafSet_le (cap := cap n) hcD
    rw [total_cmap] at h
    exact h
  have hsel : sel (mb D cap n) (thr D cap ξ n ω) = thr D cap ξ n ω := if_pos hgood
  constructor
  · rintro ⟨j, hj⟩
    have hl : leafLab (sel (mb D cap n) (thr D cap ξ n ω)) j.1 = some u := hj
    rw [hsel] at hl
    exact leafLab_mem hl
  · intro hu
    obtain ⟨j, hj, hjl⟩ := exists_leafLab (I := thr D cap ξ n ω) hu
    refine ⟨⟨j, Nat.lt_of_lt_of_le hj hgood.2⟩, ?_⟩
    show leafLab (sel (mb D cap n) (thr D cap ξ n ω)) j = some u
    rw [hsel]
    exact hjl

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
  -- (M2)
  have hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion ocell (shallowNodes odep
      (plab (mb D cap n) (thr D cap ξ n ω)) k)) (firstN ξ n ω) / n) atTop (𝓝 0) := by
    filter_upwards [hin] with ω hω k
    have hup : Tendsto (fun n : ℕ => (2 : ℝ) ^ k * ((cap n : ℝ) / n)) atTop (𝓝 0) := by
      first
      | simpa using hcap.const_mul ((2 : ℝ) ^ k)
      | (have h := hcap.const_mul ((2 : ℝ) ^ k)
         rw [mul_zero] at h
         exact h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall (fun n => div_nonneg (cnt_nonneg_rp _ _) (Nat.cast_nonneg _))) ?_
    filter_upwards [hD.eventually_ge_atTop k, eventually_ge_atTop 1] with n hkD hn
    have hn' : (0 : ℝ) < n := by
      first
      | exact_mod_cast hn
      | exact Nat.cast_pos.mpr (by omega)
    have h := shallow_cnt_le (cap := cap n) (firstN ξ n ω) (fun j => hω j) hkD
    calc cnt (nodeUnion ocell (shallowNodes odep (plab (mb D cap n) (thr D cap ξ n ω)) k)) (firstN ξ n ω) / n
        ≤ (2 : ℝ) ^ k * cap n / n := div_le_div_of_nonneg_right h hn'.le
      _ = (2 : ℝ) ^ k * ((cap n : ℝ) / n) := by ring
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
    h8 ha hb hξ hind hlaw (thr D cap ξ) hM2

end Main

end ProveDog.DecisionTheory.VC.CorCoarsen

#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.width_pos
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.box_fst_cons
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_cell_true
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_cell_false
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cell_cons_subset
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cell_subset_root
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.length_locate
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_cell_locate
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.eq_locate
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_cell_iff
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.locate_drop
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.truncate_locate
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.ancOrSelf_of_mem_cells
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_oshallow
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.measurableSet_ocell
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.osmall
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.ocell_ne_top
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.good_empty
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.good_sel
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.sel_sel
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.leafLab_mem
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.leafLab_inj
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.exists_leafLab
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.ppt_sel
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.disjoint_ppt
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cover_ppt
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.length_lt_of_good
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mem_goodFam
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.card_goodFam_le
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.card_cellTraces_le
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.atDepth_cmap
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.total_cmap
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.countOf_apply
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.mass_cmap
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cnt_nonneg_rp
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cnt_biUnion_le_rp
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.shallow_cnt_le
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cell_prob_small
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.plab_thr_iff
#print axioms ProveDog.DecisionTheory.VC.CorCoarsen.cor_coarsen
