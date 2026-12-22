/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# The cells of the regular pavings of the cube `[-1,1)^d`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Cube. Of the three layers (definitions, statements, proofs), this is
the proof layer. The definitions (`axis`, `box`, `cell`, `nsplit`, `upTo`, `shallow`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Cube`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Cube`, which this module never
imports. It imports the Defs layer, exactly the Statements' Mathlib files, and five tactic files (`Linarith`,
`NormNum`, `Positivity`, `Ring`, `SplitIfs`); no DecisionTheory module.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/RegularPaving.lean` (namespace `ProveDog.DecisionTheory.VC.RP`, read as
`ProveDog.RegularPaving.Cube`); its one import, `ProveDog.DecisionTheory.VC.Coarsen`, is used by no declaration and is
cut. The last three theorems (`volume_cell_le_of_dist`, `volume_cell_ne_top`, `volume_cell_small`) are ported from
`provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/CorMergeNoG.lean` (l.251-293, namespace
`ProveDog.DecisionTheory.L1MDE.CorMergeNoG`), whose `cell`, `dist_lt_of_mem` and `small_of_deep` (opened there from
`VC.RP`) are read as this module's own. The proofs are moved to Lean v4.36.0 and the module system. Every hypothesis is
the statement's own. Where a proof differs from the source's:
- `upTo` and `shallow` are the Defs layer's Mathlib forms (the toFinsets of `List.finite_length_le Bool n` and
  `List.finite_length_lt Bool k`), not the source's recursion and filter, so `mem_upTo` and `mem_shallow` get new
  proofs: `unfold`, then `first` with `Set.Finite.mem_toFinset` against `simp` (BottomUp's `mem_completeSet`).
- `countable_finset_paths` keeps the source's `inferInstance` and is marked `@[deprecated Finset.countable]`, as the
  Statements layer records (its statement restates Mathlib's instance; it is kept, never deleted).
- One private helper, `cube_pow_le_pow_aux` (`a ≤ b → a ^ n ≤ b ^ n` in `ℝ≥0∞`), holds `volume_cell_le_of_dist`'s
  `pow_le_pow_left₀ zero_le` step (kept first), with `pow_le_pow_left₀ (by simp)`, `pow_le_pow_left'` and an induction
  on `pow_succ` with `mul_le_mul'` after it.
- `volume_cell_ne_top` states its bound as a `have` (`hle`) before the closing step; `dist_lt_of_mem` states its
  `pow_le_pow_of_le_one` step as a `have` (`hp`); `small_of_deep`, `volume_cell_ne_top` and `volume_cell_small` state
  theirs (`h2`, `hpow`) as `have`s by tactic, so that each can carry a `first`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `box_snd_cons` (`simp [box]` against `Function.update_self` / `Function.update_of_ne` on `box`'s `rfl` unfolding);
  `width_eq` (`simp [box, nsplit]` against a `show` of the unfolded base case); `nsplit_eq` (`simp [axis, Fin.ext_iff]`
  against `congrArg Fin.val` and `Fin.ext`); `measurableSet_cell` (`simp [cell]` against `Set.mem_iInter` read
  directly); `dist_lt_of_mem` (`positivity` against `mul_pos`; `pow_le_pow_of_le_one` against `pow_right_anti₀`;
  `abs_lt` against `abs_sub_lt_iff`); `small_of_deep` (`pow_le_pow_of_le_one` against `pow_right_anti₀`);
  `volume_cell_ne_top` (`pow_le_one₀` against `pow_right_anti₀` with `pow_zero`; `ne_top_of_le_ne_top` against
  `ne_of_lt` with `ENNReal.ofReal_lt_top`); `volume_cell_small` (`pow_le_of_le_one` against `pow_right_anti₀` with
  `pow_one`); and the helper `cube_pow_le_pow_aux` above.
- The `#print axioms` lines follow `end`, one per Statements theorem, fully qualified.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Cube

open MeasureTheory Finset

variable {d : ℕ} [NeZero d]

/-! ### Helpers (private to this proof module) -/

/-- `a ≤ b → a ^ n ≤ b ^ n` in `ℝ≥0∞` (the source's `pow_le_pow_left₀ zero_le` step of `volume_cell_le_of_dist`). -/
private theorem cube_pow_le_pow_aux {a b : ENNReal} (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  first
  | exact pow_le_pow_left₀ zero_le hab n
  | exact pow_le_pow_left₀ (by simp) hab n
  | exact pow_le_pow_left' hab n
  | (induction n with
     | zero => exact le_of_eq (by rw [pow_zero, pow_zero])
     | succ n ih =>
       rw [pow_succ, pow_succ]
       exact mul_le_mul' ih hab)

/-! ### The widths and the split counts -/

/-- The widths of a child: halved along the coordinate `axis |q|`, kept along every other. -/
lemma box_snd_cons (b : Bool) (q : List Bool) (i : Fin d) :
    (box (b :: q)).2 i = if axis (d := d) q.length = i then (box q).2 i / 2 else (box q).2 i := by
  first
  | (by_cases h : axis (d := d) q.length = i
     · subst h
       simp [box]
     · have h' : i ≠ axis (d := d) q.length := Ne.symm h
       simp [box, Function.update_apply, h, h'])
  | (have e : (box (d := d) (b :: q)).2
         = Function.update (box (d := d) q).2 (axis (d := d) q.length)
             ((box (d := d) q).2 (axis (d := d) q.length) / 2) := rfl
     rw [e]
     by_cases h : axis (d := d) q.length = i
     · subst h
       rw [Function.update_self]
       all_goals simp
     · rw [Function.update_of_ne (Ne.symm h)]
       all_goals simp [h])

/-- The widths: `2 (1/2)^(nsplit i q)`. -/
lemma width_eq (q : List Bool) (i : Fin d) : (box q).2 i = 2 * (1 / 2 : ℝ) ^ nsplit i q := by
  induction q with
  | nil =>
    first
    | (simp [box, nsplit]; done)
    | (show (2 : ℝ) = 2 * (1 / 2 : ℝ) ^ 0
       rw [pow_zero, mul_one])
  | cons b q ih =>
    rw [box_snd_cons, ih]
    simp only [nsplit]
    split_ifs with h
    · rw [pow_succ]
      ring
    · rw [Nat.add_zero]

/-- **The split count is exact**: `nsplit i q = |q| / d + [i < |q| % d]`. -/
lemma nsplit_eq (i : Fin d) (q : List Bool) :
    nsplit i q = q.length / d + if (i : ℕ) < q.length % d then 1 else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hi : (i : ℕ) < d := i.isLt
  induction q with
  | nil => simp [nsplit]
  | cons b q ih =>
    simp only [nsplit, List.length_cons, ih]
    have e : (axis (d := d) q.length = i) = (q.length % d = (i : ℕ)) :=
      propext (by
        first
        | (simp [axis, Fin.ext_iff]; done)
        | exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩)
    simp only [e]
    -- the div/mod facts about |q| and |q| + 1, then the ifs are split and omega reads the div/mod terms as atoms
    -- (no generalize or rw under the ifs: their decidability instances block both)
    obtain ⟨r, k, hr, hL⟩ : ∃ r k, r < d ∧ q.length = r + d * k :=
      ⟨q.length % d, q.length / d, Nat.mod_lt _ hd, (Nat.mod_add_div q.length d).symm⟩
    have hmod : q.length % d = r := by rw [hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : q.length / d = k := by rw [hL, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add]
    by_cases hc : r + 1 < d
    · have e1 : q.length + 1 = (r + 1) + d * k := by omega
      have hmod' : (q.length + 1) % d = r + 1 := by
        rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      have hdiv' : (q.length + 1) / d = k := by
        rw [e1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hc, zero_add]
      split_ifs <;> omega
    · have hr1 : r + 1 = d := by omega
      have e2 : q.length + 1 = 0 + d * (k + 1) := by
        rw [mul_add_one]
        omega
      have hmod' : (q.length + 1) % d = 0 := by rw [e2, Nat.add_mul_mod_self_left, Nat.zero_mod]
      have hdiv' : (q.length + 1) / d = k + 1 := by
        rw [e2, Nat.add_mul_div_left _ _ hd, Nat.zero_div, zero_add]
      split_ifs <;> omega

/-- Every coordinate of a depth-`L` cell was split at least `L / d` times. -/
lemma nsplit_ge (i : Fin d) (q : List Bool) : q.length / d ≤ nsplit i q := by
  rw [nsplit_eq]
  exact Nat.le_add_right _ _

/-! ### The cells -/

/-- Every cell is a measurable set (a finite intersection of half-spaces). -/
lemma measurableSet_cell (q : List Bool) : MeasurableSet (cell (d := d) q) := by
  have h : cell (d := d) q
      = ⋂ i, ({x : Fin d → ℝ | (box q).1 i ≤ x i} ∩ {x | x i < (box q).1 i + (box q).2 i}) := by
    ext x
    first
    | (simp [cell]; done)
    | (rw [Set.mem_iInter]
       exact ⟨fun hx i => ⟨(hx i).1, (hx i).2⟩, fun hx i => ⟨(hx i).1, (hx i).2⟩⟩)
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- **Small cells**: two points of a depth-`L` cell are closer than `2 (1/2)^(L/d)` in the sup metric. -/
lemma dist_lt_of_mem (q : List Bool) {y z : Fin d → ℝ} (hy : y ∈ cell q) (hz : z ∈ cell q) :
    dist y z < 2 * (1 / 2 : ℝ) ^ (q.length / d) := by
  have hpos : 0 < 2 * (1 / 2 : ℝ) ^ (q.length / d) := by
    first
    | positivity
    | exact mul_pos two_pos (pow_pos (by norm_num) _)
  rw [dist_pi_lt_iff hpos]
  intro i
  simp only [cell, Set.mem_setOf_eq] at hy hz
  obtain ⟨hy1, hy2⟩ := hy i
  obtain ⟨hz1, hz2⟩ := hz i
  have hw : (box q).2 i ≤ 2 * (1 / 2 : ℝ) ^ (q.length / d) := by
    rw [width_eq]
    have hp : (1 / 2 : ℝ) ^ nsplit i q ≤ (1 / 2 : ℝ) ^ (q.length / d) := by
      first
      | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (nsplit_ge i q)
      | exact pow_right_anti₀ (by norm_num) (by norm_num) (nsplit_ge i q)
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  rw [Real.dist_eq]
  first
  | (rw [abs_lt]
     constructor <;> linarith)
  | exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

/-- **The deep cells are small** (the hypothesis `hsmall` of `coarse_tendsto_zero`). -/
lemma small_of_deep : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y ∈ cell (d := d) q, ∀ z ∈ cell (d := d) q, dist y z < γ := by
  intro γ hγ
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hγ) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨d * m, fun q hq y hy z hz => ?_⟩
  have hdm : m ≤ q.length / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hq)
  have h1 := dist_lt_of_mem q hy hz
  have h2 : (1 / 2 : ℝ) ^ (q.length / d) ≤ (1 / 2) ^ m := by
    first
    | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hdm
    | exact pow_right_anti₀ (by norm_num) (by norm_num) hdm
  linarith

/-! ### The finite sets of reversed paths -/

/-- A reversed path is in `upTo n` exactly when its length is at most `n`. -/
lemma mem_upTo (n : ℕ) (q : List Bool) : q ∈ upTo n ↔ q.length ≤ n := by
  unfold upTo
  -- `q ∈ {l | l.length ≤ n}` is `q.length ≤ n` by definition (`Set.mem_setOf_eq` is `rfl`)
  first
  | exact Set.Finite.mem_toFinset _
  | (simp; done)

/-- A reversed path is in `shallow k` exactly when its length is less than `k`. -/
lemma mem_shallow (k : ℕ) (q : List Bool) : q ∈ shallow k ↔ q.length < k := by
  unfold shallow
  first
  | exact Set.Finite.mem_toFinset _
  | (simp; done)

/-- The node type's finite sets are countable (the instance `coarse_tendsto_zero` asks for). -/
@[deprecated Finset.countable (since := "2026-12-12")]
theorem countable_finset_paths : Countable (Finset (List Bool)) := inferInstance

open scoped ENNReal

/-- A cell whose points are closer than `γ` has diameter at most `γ`, so its volume is at most `γ^d` (Mathlib's
`Real.volume_pi_le_diam_pow`: a set's volume is at most its diameter to the power of the dimension). -/
lemma volume_cell_le_of_dist {q : List Bool} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ y ∈ cell (d := d) q, ∀ z ∈ cell (d := d) q, dist y z < γ) :
    volume (cell (d := d) q) ≤ ENNReal.ofReal (γ ^ d) := by
  have hdiam : Metric.ediam (cell (d := d) q) ≤ ENNReal.ofReal γ :=
    Metric.ediam_le (fun y hy z hz => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (h y hy z hz).le)
  calc volume (cell (d := d) q) ≤ Metric.ediam (cell (d := d) q) ^ Fintype.card (Fin d) :=
        Real.volume_pi_le_diam_pow _
    _ = Metric.ediam (cell (d := d) q) ^ d := by rw [Fintype.card_fin]
    _ ≤ ENNReal.ofReal γ ^ d := cube_pow_le_pow_aux hdiam d
    _ = ENNReal.ofReal (γ ^ d) := (ENNReal.ofReal_pow hγ.le d).symm

/-- **Every cell has finite volume** (its points are closer than `2`). -/
lemma volume_cell_ne_top (q : List Bool) : volume (cell (d := d) q) ≠ ∞ := by
  have hle : volume (cell (d := d) q) ≤ ENNReal.ofReal (2 ^ d) := by
    refine volume_cell_le_of_dist (q := q) (γ := 2) (by norm_num) ?_
    intro y hy z hz
    have h1 := dist_lt_of_mem q hy hz
    have h2 : (1 / 2 : ℝ) ^ (q.length / d) ≤ 1 := by
      first
      | exact pow_le_one₀ (by norm_num) (by norm_num)
      | (have h3 : (1 / 2 : ℝ) ^ (q.length / d) ≤ (1 / 2 : ℝ) ^ 0 :=
           pow_right_anti₀ (by norm_num) (by norm_num) (Nat.zero_le _)
         rw [pow_zero] at h3
         exact h3)
    linarith
  first
  | exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  | exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)

/-- **Lebesgue measure satisfies `hνsmall`**: the deep cells have small volume. -/
lemma volume_cell_small :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → volume (cell (d := d) q) < δ := by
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
  obtain ⟨k, hk⟩ := small_of_deep (d := d) γ hγ
  exact ⟨k, fun q hq => lt_of_le_of_lt (volume_cell_le_of_dist hγ (hk q hq)) hγδ⟩

end ProveDog.RegularPaving.Cube

#print axioms ProveDog.RegularPaving.Cube.box_snd_cons
#print axioms ProveDog.RegularPaving.Cube.width_eq
#print axioms ProveDog.RegularPaving.Cube.nsplit_eq
#print axioms ProveDog.RegularPaving.Cube.nsplit_ge
#print axioms ProveDog.RegularPaving.Cube.measurableSet_cell
#print axioms ProveDog.RegularPaving.Cube.dist_lt_of_mem
#print axioms ProveDog.RegularPaving.Cube.small_of_deep
#print axioms ProveDog.RegularPaving.Cube.mem_upTo
#print axioms ProveDog.RegularPaving.Cube.mem_shallow
#print axioms ProveDog.RegularPaving.Cube.countable_finset_paths
#print axioms ProveDog.RegularPaving.Cube.volume_cell_le_of_dist
#print axioms ProveDog.RegularPaving.Cube.volume_cell_ne_top
#print axioms ProveDog.RegularPaving.Cube.volume_cell_small
