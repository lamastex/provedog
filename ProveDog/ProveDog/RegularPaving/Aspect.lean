/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Lem-Aspect (i)-(iv), aspect ratio and diameter of the regular scheme: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Aspect. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`widest`,
`narrowest`, `aspect`, `firstWidest`, `bisect`, `widths`, `splitAxis`, `box`, `cell`, `closedBox`, `diamK`, `above`)
and the two facts their bodies use (`univ_nonempty_fin`, `exists_widest`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Aspect`, and are cited here, never declared again. Each theorem below is stated,
with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.RegularPaving.Aspect`, which this module never imports. It imports the Defs layer and
narrow Mathlib only.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/RegularPaving/Aspect.lean` (namespace unchanged, `ProveDog.RegularPaving.Aspect`). The
proofs are moved to Lean v4.36.0 and the module system. Every hypothesis is the statement's own. Where a proof differs
from the source's:
- `univ_nonempty_fin`, `exists_widest` and the definitions moved to the Defs layer; the proofs cite them there.
- The known v4.32 -> v4.36 drift: the
  source's `Finset.prod_le_prod` step in `widest_widths_le` goes through one private helper,
  `aspect_prod_le_prod_aux` (`∏ f ≤ ∏ g` for `0 ≤ f ≤ g`), proved by `first` with the semiring form
  `Finset.prod_le_prod₀` first, the source's `Finset.prod_le_prod` second, and a direct `Finset.cons_induction` proof
  (`Finset.prod_cons`, `Finset.prod_nonneg`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`) third.
- `card_above_add` states its zero-step bound as a typed `have` and fixes the goal's form by `show` before `omega`;
  `dist_le_sqrt_mul` names `dist_nonneg` as a `have`; `widths_mul_le` states its `ring` step as a `have`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `widths_succ` (`rfl` against `rw [widths]`); `exists_narrowest` (`Finset.exists_mem_eq_inf'` against
  `Finite.exists_min` with `Finset.le_inf'`); `prod_bisect` (`Finset.prod_eq_mul_prod_sdiff_singleton_of_mem` against
  `Finset.prod_update_of_mem` twice with `Function.update_eq_self`); `cell_eq_pi` and `closedBox_eq_pi` (`simp only`
  against a direct two-way proof); `volume_closedBox` (`Set.pi_univ_Icc` with explicit against implicit arguments);
  `card_above_add` (`card_finset_fin_le` against `Finset.card_le_univ` with `Fintype.card_fin`; `rw [← Nat.add_assoc]`
  against a `show` of the reassociated goal); `widths_mul_le` (`rw [mul_add_one]` with the source's `calc` against
  `le_trans` up to definitional unfolding); `cell_subset_closedBox` and `abs_sub_le_width` (`simp only` against the
  membership read directly); `dist_le_sqrt_mul` (`pow_le_pow_left₀` against `nlinarith`); `widest_widths_le` and
  `diamK_small` (`Real.pow_rpow_inv_natCast` against `Real.rpow_natCast`, `Real.rpow_mul`, `mul_inv_cancel₀` and
  `Real.rpow_one`); `diamK_small` (`pow_le_pow_of_le_one` against `pow_right_anti₀`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

/-! ### Helpers (private to this proof module) -/

/-- `∏ f ≤ ∏ g` on a finset for `0 ≤ f ≤ g` (the source's `Finset.prod_le_prod` step, renamed at v4.36). -/
private theorem aspect_prod_le_prod_aux {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  first
  | exact Finset.prod_le_prod₀ h0 h1
  | exact Finset.prod_le_prod h0 h1
  | (revert h0 h1
     refine Finset.cons_induction ?_ ?_ s
     · intro _ _
       exact le_of_eq (by rw [Finset.prod_empty, Finset.prod_empty])
     · intro a t hat ih h0' h1'
       rw [Finset.prod_cons, Finset.prod_cons]
       have hf0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => h0' i (Finset.mem_cons.2 (Or.inr hi))
       have hf1 : ∀ i ∈ t, f i ≤ g i := fun i hi => h1' i (Finset.mem_cons.2 (Or.inr hi))
       have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hf0
       have hih : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := ih hf0 hf1
       have ha0 : 0 ≤ f a := h0' a (Finset.mem_cons.2 (Or.inl rfl))
       have ha1 : f a ≤ g a := h1' a (Finset.mem_cons.2 (Or.inl rfl))
       exact le_trans (mul_le_mul_of_nonneg_left hih ha0)
         (mul_le_mul_of_nonneg_right ha1 (le_trans hft hih)))

/-! ### Widths: widest, narrowest, aspect ratio, first widest coordinate -/

/-- Every width is at most the widest. -/
theorem le_widest (v : Fin d → ℝ) (i : Fin d) : v i ≤ widest v :=
  Finset.le_sup' v (Finset.mem_univ i)

/-- A common upper bound of the widths bounds the widest. -/
theorem widest_le {v : Fin d → ℝ} {c : ℝ} (h : ∀ i, v i ≤ c) : widest v ≤ c :=
  Finset.sup'_le univ_nonempty_fin v fun i _ => h i

/-- The narrowest width is at most every width. -/
theorem narrowest_le (v : Fin d → ℝ) (i : Fin d) : narrowest v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

/-- Some coordinate attains the narrowest width. -/
theorem exists_narrowest (v : Fin d → ℝ) : ∃ j, narrowest v = v j := by
  first
  | (obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' univ_nonempty_fin v
     exact ⟨j, hj⟩)
  | (have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
     obtain ⟨j, hj⟩ := Finite.exists_min v
     exact ⟨j, le_antisymm (narrowest_le v j) (Finset.le_inf' univ_nonempty_fin v fun i _ => hj i)⟩)

/-- Positive widths have a positive narrowest width. -/
theorem narrowest_pos {v : Fin d → ℝ} (h : ∀ i, 0 < v i) : 0 < narrowest v := by
  obtain ⟨j, hj⟩ := exists_narrowest v
  rw [hj]
  exact h j

/-- Positive widths have a positive widest width. -/
theorem widest_pos {v : Fin d → ℝ} (h : ∀ i, 0 < v i) : 0 < widest v := by
  obtain ⟨i, -⟩ := univ_nonempty_fin (d := d)
  exact lt_of_lt_of_le (h i) (le_widest v i)

/-- The first widest coordinate attains the largest width. -/
theorem le_firstWidest (v : Fin d → ℝ) (j : Fin d) : v j ≤ v (firstWidest v) :=
  Fin.find_spec (p := fun i : Fin d => ∀ l : Fin d, v l ≤ v i) (exists_widest v) j

/-- **The tie rule.** The first widest coordinate is at most every coordinate attaining the largest width. -/
theorem firstWidest_le (v : Fin d → ℝ) {i : Fin d} (h : ∀ j, v j ≤ v i) : firstWidest v ≤ i :=
  Fin.find_le_of_pos (p := fun i : Fin d => ∀ l : Fin d, v l ≤ v i) (exists_widest v) h

/-- Bisection halves the first widest width. -/
theorem bisect_self (v : Fin d → ℝ) : bisect v (firstWidest v) = v (firstWidest v) / 2 := by
  unfold bisect
  exact Function.update_self _ _ _

/-- Bisection keeps every other width. -/
theorem bisect_ne (v : Fin d → ℝ) {i : Fin d} (h : i ≠ firstWidest v) : bisect v i = v i := by
  unfold bisect
  exact Function.update_of_ne h _ _

/-- Each bisection halves the volume `∏_i v_i`. -/
theorem prod_bisect (v : Fin d → ℝ) : ∏ i, bisect v i = 1 / 2 * ∏ i, v i := by
  unfold bisect
  first
  | (rw [Finset.prod_update_of_mem (Finset.mem_univ (firstWidest v)) v (v (firstWidest v) / 2),
       Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ (firstWidest v)) v]
     ring)
  | (have h1 := Finset.prod_update_of_mem (Finset.mem_univ (firstWidest v)) v (v (firstWidest v) / 2)
     have h2 := Finset.prod_update_of_mem (Finset.mem_univ (firstWidest v)) v (v (firstWidest v))
     rw [Function.update_eq_self] at h2
     rw [h1, h2]
     ring)

/-! ### The regular scheme on the root box -/

variable {xlo w0 : Fin d → ℝ}

/-- `w_{k+1} = bisect w_k`, by definition. -/
theorem widths_succ (k : ℕ) : widths w0 (k + 1) = bisect (widths w0 k) := by
  first
  | rfl
  | rw [widths]

/-- The widths of the box of `q` are `w_{|q|}`. -/
theorem box_snd : ∀ q : List Bool, (box xlo w0 q).2 = widths w0 q.length
  | [] => rfl
  | _ :: q => by
    show bisect (box xlo w0 q).2 = bisect (widths w0 q.length)
    rw [box_snd q]

/-- **The cut of a child.** The child `b :: q` is cut along `ι_{|q|} = splitAxis w0 |q|`: its widths are
`bisect w_{|q|}`, and its lower corner is the parent's, updated at `splitAxis w0 |q|` only (moved up by half the
parent's width there for the right child `true`, kept for the left child `false`). -/
theorem box_cons (b : Bool) (q : List Bool) :
    (box xlo w0 (b :: q)).2 = bisect (widths w0 q.length) ∧
      (box xlo w0 (b :: q)).1 = Function.update (box xlo w0 q).1 (splitAxis w0 q.length)
        (if b then (box xlo w0 q).1 (splitAxis w0 q.length) + widths w0 q.length (splitAxis w0 q.length) / 2
          else (box xlo w0 q).1 (splitAxis w0 q.length)) := by
  have h2 : (box xlo w0 q).2 = widths w0 q.length := box_snd q
  refine ⟨?_, ?_⟩
  · show bisect (box xlo w0 q).2 = bisect (widths w0 q.length)
    rw [h2]
  · show Function.update (box xlo w0 q).1 (firstWidest (box xlo w0 q).2)
          (if b then (box xlo w0 q).1 (firstWidest (box xlo w0 q).2) +
              (box xlo w0 q).2 (firstWidest (box xlo w0 q).2) / 2
            else (box xlo w0 q).1 (firstWidest (box xlo w0 q).2)) =
        Function.update (box xlo w0 q).1 (firstWidest (widths w0 q.length))
          (if b then (box xlo w0 q).1 (firstWidest (widths w0 q.length)) +
              widths w0 q.length (firstWidest (widths w0 q.length)) / 2
            else (box xlo w0 q).1 (firstWidest (widths w0 q.length)))
    rw [h2]

/-! ### Lem-Aspect (i) and (ii) -/

/-- **Positive widths.** Halving keeps every width, so the narrowest, positive at every depth (needed by (i)). -/
theorem widths_pos (hw : ∀ i, 0 < w0 i) : ∀ (k : ℕ) (i : Fin d), 0 < widths w0 k i
  | 0, i => hw i
  | k + 1, i => by
    rw [widths_succ]
    by_cases h : i = firstWidest (widths w0 k)
    · rw [h, bisect_self]
      exact half_pos (widths_pos hw k _)
    · rw [bisect_ne _ h]
      exact widths_pos hw k i

/-- The narrowest width at every depth is positive. -/
theorem narrowest_widths_pos (hw : ∀ i, 0 < w0 i) (k : ℕ) : 0 < narrowest (widths w0 k) :=
  narrowest_pos (widths_pos hw k)

/-- **Lem-Aspect (i), pairwise.** At every depth each width is at most `a = max(2, a_ρ)` times each other width: a
halved widest width `w/2` either stays at least the narrowest width, or becomes the narrowest with every width at most
`w ≤ 2 (w/2)`. -/
theorem pair_le (hw : ∀ i, 0 < w0 i) :
    ∀ (k : ℕ) (i j : Fin d), widths w0 k i ≤ max 2 (aspect w0) * widths w0 k j
  | 0, i, j => by
    have hn : 0 < narrowest w0 := narrowest_pos hw
    have h1 : widest w0 ≤ aspect w0 * narrowest w0 := (div_le_iff₀ hn).1 le_rfl
    have h2 : 0 ≤ aspect w0 := div_nonneg (widest_pos hw).le hn.le
    have h3 : aspect w0 * narrowest w0 ≤ aspect w0 * w0 j :=
      mul_le_mul_of_nonneg_left (narrowest_le w0 j) h2
    have h4 : aspect w0 * w0 j ≤ max 2 (aspect w0) * w0 j :=
      mul_le_mul_of_nonneg_right (le_max_right 2 (aspect w0)) (hw j).le
    show w0 i ≤ max 2 (aspect w0) * w0 j
    linarith [le_widest w0 i]
  | k + 1, i, j => by
    have ih := pair_le hw k
    have hmax := le_firstWidest (widths w0 k)
    have hp := widths_pos hw k (firstWidest (widths w0 k))
    have hhalf : 2 * (widths w0 k (firstWidest (widths w0 k)) / 2) ≤
        max 2 (aspect w0) * (widths w0 k (firstWidest (widths w0 k)) / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left 2 (aspect w0)) (half_pos hp).le
    rw [widths_succ]
    by_cases hi : i = firstWidest (widths w0 k)
    · by_cases hj : j = firstWidest (widths w0 k)
      · rw [hi, hj, bisect_self]
        linarith
      · rw [hi, bisect_self, bisect_ne _ hj]
        linarith [ih (firstWidest (widths w0 k)) j]
    · by_cases hj : j = firstWidest (widths w0 k)
      · rw [hj, bisect_self, bisect_ne _ hi]
        linarith [hmax i]
      · rw [bisect_ne _ hi, bisect_ne _ hj]
        exact ih i j

/-- **Lem-Aspect (i).** Every box of the regular scheme has aspect ratio at most `a = max(2, a_ρ)`. -/
theorem lem_aspect_i (hw : ∀ i, 0 < w0 i) (q : List Bool) : aspect (box xlo w0 q).2 ≤ max 2 (aspect w0) := by
  rw [box_snd]
  obtain ⟨j, hj⟩ := exists_narrowest (widths w0 q.length)
  have hn : 0 < narrowest (widths w0 q.length) := narrowest_widths_pos hw q.length
  show widest (widths w0 q.length) / narrowest (widths w0 q.length) ≤ max 2 (aspect w0)
  rw [div_le_iff₀ hn, hj]
  exact widest_le fun i => pair_le hw q.length i j

/-- **Lem-Aspect (ii), the structural half.** Every box of depth `k` has the widths `w_k`, which depend on `k` alone,
so it is split along the one axis `ι_k`, the first widest coordinate of `w_k`. -/
theorem lem_aspect_ii (q : List Bool) :
    (box xlo w0 q).2 = widths w0 q.length ∧ firstWidest (box xlo w0 q).2 = splitAxis w0 q.length :=
  ⟨box_snd q, congrArg firstWidest (box_snd q)⟩

/-- **Lem-Aspect (ii).** All boxes of one depth have the same widths. -/
theorem lem_aspect_ii_same {q q' : List Bool} (h : q.length = q'.length) :
    (box xlo w0 q).2 = (box xlo w0 q').2 := by
  rw [box_snd, box_snd, h]

/-! ### Lem-Aspect (iii): the volume -/

/-- `∏_i (w_k)_i = 2^{-k} ∏_i w_i`: each bisection halves the volume. -/
theorem prod_widths : ∀ k : ℕ, ∏ i, widths w0 k i = (1 / 2 : ℝ) ^ k * ∏ i, w0 i
  | 0 => by
    show ∏ i, w0 i = (1 / 2 : ℝ) ^ 0 * ∏ i, w0 i
    rw [pow_zero, one_mul]
  | k + 1 => by
    rw [widths_succ, prod_bisect, prod_widths k]
    ring

/-- The cell of `q` is the product of its half-open coordinate intervals. -/
theorem cell_eq_pi (q : List Bool) : cell xlo w0 q =
    Set.pi Set.univ fun i => Set.Ico ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) := by
  ext x
  first
  | (simp only [cell, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ico]; done)
  | (constructor
     · intro hx i _
       exact hx i
     · intro hx i
       exact hx i (Set.mem_univ i))

/-- The closed box of `q` is the product of its closed coordinate intervals. -/
theorem closedBox_eq_pi (q : List Bool) : closedBox xlo w0 q =
    Set.pi Set.univ fun i => Set.Icc ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) := by
  ext x
  first
  | (simp only [closedBox, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]; done)
  | (constructor
     · intro hx i _
       exact hx i
     · intro hx i
       exact hx i (Set.mem_univ i))

/-- The Lebesgue measure of the cell of `q` is the product of its widths. -/
theorem volume_cell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (cell xlo w0 q)).toReal = ∏ i, (box xlo w0 q).2 i := by
  have hle : (box xlo w0 q).1 ≤ fun i => (box xlo w0 q).1 i + (box xlo w0 q).2 i := by
    refine Pi.le_def.2 fun i => ?_
    have h0 : 0 < (box xlo w0 q).2 i := by
      rw [box_snd]
      exact widths_pos hw q.length i
    show (box xlo w0 q).1 i ≤ (box xlo w0 q).1 i + (box xlo w0 q).2 i
    linarith
  have hv : (MeasureTheory.volume (Set.pi Set.univ fun i =>
      Set.Ico ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i))).toReal =
      ∏ i, ((box xlo w0 q).1 i + (box xlo w0 q).2 i - (box xlo w0 q).1 i) :=
    Real.volume_pi_Ico_toReal hle
  rw [cell_eq_pi, hv]
  simp only [add_sub_cancel_left]

/-- The Lebesgue measure of the closed box of `q` is the product of its widths. -/
theorem volume_closedBox (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (closedBox xlo w0 q)).toReal = ∏ i, (box xlo w0 q).2 i := by
  have hle : (box xlo w0 q).1 ≤ fun i => (box xlo w0 q).1 i + (box xlo w0 q).2 i := by
    refine Pi.le_def.2 fun i => ?_
    have h0 : 0 < (box xlo w0 q).2 i := by
      rw [box_snd]
      exact widths_pos hw q.length i
    show (box xlo w0 q).1 i ≤ (box xlo w0 q).1 i + (box xlo w0 q).2 i
    linarith
  have hI : closedBox xlo w0 q =
      Set.Icc (box xlo w0 q).1 (fun i => (box xlo w0 q).1 i + (box xlo w0 q).2 i) := by
    rw [closedBox_eq_pi]
    first
    | exact Set.pi_univ_Icc (box xlo w0 q).1 (fun i => (box xlo w0 q).1 i + (box xlo w0 q).2 i)
    | exact Set.pi_univ_Icc
  have hv : (MeasureTheory.volume
      (Set.Icc (box xlo w0 q).1 (fun i => (box xlo w0 q).1 i + (box xlo w0 q).2 i))).toReal =
      ∏ i, ((box xlo w0 q).1 i + (box xlo w0 q).2 i - (box xlo w0 q).1 i) :=
    Real.volume_Icc_pi_toReal hle
  rw [hI, hv]
  simp only [add_sub_cancel_left]

/-- **Lem-Aspect (iii), the volume.** A box of depth `k` has volume `2^{-k} vol(x_ρ)` (Lebesgue measure), with one
closure convention on both sides: the closed box of depth `k` against the closed root box `x_ρ`. -/
theorem lem_aspect_iii_volume (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (closedBox xlo w0 q)).toReal =
      (1 / 2 : ℝ) ^ q.length * (MeasureTheory.volume (closedBox xlo w0 [])).toReal := by
  rw [volume_closedBox hw q, volume_closedBox hw [], box_snd q]
  exact prod_widths q.length

/-- **Lem-Aspect (iii), the volume, half-open form.** The cell of depth `k` has volume `2^{-k}` times that of the root
cell (the same identity for the half-open cells). -/
theorem lem_aspect_iii_volume_cell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (cell xlo w0 q)).toReal =
      (1 / 2 : ℝ) ^ q.length * (MeasureTheory.volume (cell xlo w0 [])).toReal := by
  rw [volume_cell hw q, volume_cell hw [], box_snd q]
  exact prod_widths q.length

/-! ### Lem-Aspect (iv): the widths -/

/-- A width never grows in one bisection. -/
theorem widths_succ_le (hw : ∀ i, 0 < w0 i) (k : ℕ) (i : Fin d) : widths w0 (k + 1) i ≤ widths w0 k i := by
  rw [widths_succ]
  by_cases h : i = firstWidest (widths w0 k)
  · rw [h, bisect_self]
    linarith [widths_pos hw k (firstWidest (widths w0 k))]
  · exact (bisect_ne _ h).le

/-- The widths are antitone in the depth (Pi order): Mathlib's antitone_nat_of_succ_le from `widths_succ_le`. -/
theorem widths_antitone (hw : ∀ i, 0 < w0 i) : Antitone (widths w0) :=
  antitone_nat_of_succ_le fun n => Pi.le_def.2 (widths_succ_le hw n)

/-- A width never grows (from `widths_antitone`). -/
theorem widths_add_le (hw : ∀ i, 0 < w0 i) (k : ℕ) :
    ∀ (j : ℕ) (i : Fin d), widths w0 (k + j) i ≤ widths w0 k i :=
  fun j i => Pi.le_def.1 (widths_antitone hw (Nat.le_add_right k j)) i

/-- Membership in `above T v`: the width exceeds `T / 2`. -/
theorem mem_above {T : ℝ} {v : Fin d → ℝ} {i : Fin d} : i ∈ above T v ↔ T / 2 < v i := by
  unfold above
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- **The proof of (iv), one bisection.** If every width is at most `T`, a bisection lowers by one the number of widths
above `T / 2`, until there are none. -/
theorem card_above_succ (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) :
    (above T (widths w0 (k + 1))).card ≤ (above T (widths w0 k)).card - 1 := by
  have hmax := le_firstWidest (widths w0 k)
  have hm := hT (firstWidest (widths w0 k))
  have hp := widths_pos hw k (firstWidest (widths w0 k))
  by_cases hin : firstWidest (widths w0 k) ∈ above T (widths w0 k)
  · have hsub : above T (widths w0 (k + 1)) ⊆ (above T (widths w0 k)).erase (firstWidest (widths w0 k)) := by
      intro i hi
      rw [mem_above, widths_succ] at hi
      rw [Finset.mem_erase, mem_above]
      by_cases him : i = firstWidest (widths w0 k)
      · exfalso
        rw [him, bisect_self] at hi
        linarith
      · rw [bisect_ne _ him] at hi
        exact ⟨him, hi⟩
    rw [← Finset.card_erase_of_mem hin]
    exact Finset.card_le_card hsub
  · rw [mem_above] at hin
    have hin' : widths w0 k (firstWidest (widths w0 k)) ≤ T / 2 := not_lt.1 hin
    have hempty : above T (widths w0 (k + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_above, widths_succ] at hi
      by_cases him : i = firstWidest (widths w0 k)
      · rw [him, bisect_self] at hi
        linarith
      · rw [bisect_ne _ him] at hi
        linarith [hmax i]
    rw [hempty, Finset.card_empty]
    all_goals exact Nat.zero_le _

/-- `j` bisections below a depth whose widths are at most `T` leave at most `d - j` widths above `T / 2`. -/
theorem card_above_add (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) :
    ∀ j : ℕ, (above T (widths w0 (k + j))).card ≤ d - j
  | 0 => by
    have h : (above T (widths w0 (k + 0))).card ≤ d := by
      first
      | exact card_finset_fin_le _
      | (have h' := Finset.card_le_univ (above T (widths w0 (k + 0)))
         rw [Fintype.card_fin] at h'
         exact h')
    show (above T (widths w0 (k + 0))).card ≤ d - 0
    omega
  | j + 1 => by
    have h1 := card_above_succ hw (k := k + j) (fun i => le_trans (widths_add_le hw k j i) (hT i))
    have h2 := card_above_add hw hT j
    first
    | (rw [← Nat.add_assoc]
       omega)
    | (show (above T (widths w0 (k + j + 1))).card ≤ d - (j + 1)
       omega)

/-- **The proof of (iv), `d` bisections.** If every width is at most `T`, then `d` bisections later every width is at
most `T / 2`. -/
theorem widths_add_d_le (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) (i : Fin d) :
    widths w0 (k + d) i ≤ T / 2 := by
  have h := card_above_add hw hT d
  have h0 : (above T (widths w0 (k + d))).card = 0 := by omega
  refine not_lt.1 fun hc => ?_
  have hi : i ∈ above T (widths w0 (k + d)) := mem_above.2 hc
  rw [Finset.card_eq_zero.1 h0] at hi
  exact Finset.notMem_empty i hi

/-- Every width at depth `d n` is at most `W_ρ 2^{-n}`. -/
theorem widths_mul_le (hw : ∀ i, 0 < w0 i) :
    ∀ (n : ℕ) (i : Fin d), widths w0 (d * n) i ≤ widest w0 * (1 / 2 : ℝ) ^ n
  | 0, i => by
    rw [Nat.mul_zero, pow_zero, mul_one]
    exact le_widest w0 i
  | n + 1, i => by
    have h := widths_add_d_le hw (k := d * n) (widths_mul_le hw n) i
    have e : widest w0 * (1 / 2 : ℝ) ^ n / 2 = widest w0 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    first
    | (rw [mul_add_one d n]
       calc widths w0 (d * n + d) i ≤ widest w0 * (1 / 2 : ℝ) ^ n / 2 := h
         _ = widest w0 * (1 / 2 : ℝ) ^ (n + 1) := e)
    | exact le_trans h (le_of_eq e)

/-- **Lem-Aspect (iv), the widths.** Every width of a box of depth `k` is at most `W_ρ 2^{-⌊k/d⌋}`. -/
theorem lem_aspect_iv_width (hw : ∀ i, 0 < w0 i) (q : List Bool) (i : Fin d) :
    (box xlo w0 q).2 i ≤ widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := by
  rw [box_snd]
  have e : d * (q.length / d) + q.length % d = q.length :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div q.length d)
  have h := widths_add_le hw (d * (q.length / d)) (q.length % d) i
  rw [e] at h
  exact le_trans h (widths_mul_le hw (q.length / d) i)

/-! ### Euclidean diameters: Lem-Aspect (iii) and (iv) -/

/-- The cell of `q` lies in its closed box. -/
theorem cell_subset_closedBox (q : List Bool) : cell xlo w0 q ⊆ closedBox xlo w0 q := by
  intro x hx
  first
  | (simp only [cell, closedBox, Set.mem_setOf_eq] at hx ⊢
     intro i
     exact ⟨(hx i).1, (hx i).2.le⟩)
  | (intro i
     exact ⟨(hx i).1, le_of_lt (hx i).2⟩)

/-- Two points of the closed box of `q` differ by at most its width in each coordinate. -/
theorem abs_sub_le_width {q : List Bool} {y z : Fin d → ℝ} (hy : y ∈ closedBox xlo w0 q)
    (hz : z ∈ closedBox xlo w0 q) (i : Fin d) : |y i - z i| ≤ (box xlo w0 q).2 i := by
  first
  | (simp only [closedBox, Set.mem_setOf_eq] at hy hz
     obtain ⟨hy1, hy2⟩ := hy i
     obtain ⟨hz1, hz2⟩ := hz i
     rw [abs_le]
     constructor <;> linarith)
  | (have hy' : (box xlo w0 q).1 i ≤ y i ∧ y i ≤ (box xlo w0 q).1 i + (box xlo w0 q).2 i := hy i
     have hz' : (box xlo w0 q).1 i ≤ z i ∧ z i ≤ (box xlo w0 q).1 i + (box xlo w0 q).2 i := hz i
     rw [abs_le]
     constructor <;> linarith [hy'.1, hy'.2, hz'.1, hz'.2])

/-- A coordinatewise bound gives the Euclidean one: `|y_i - z_i| ≤ B` for every `i` gives `dist y z ≤ √d · B`.
A corollary of Mathlib's PiLp.lipschitzWith_toLp at p = 2 (PiLp.lean:668) with dist_pi_le_iff; kept local because the
ENNReal/NNReal casts to reach √d add compile risk; an upstream candidate
(ProveDog.Mathlib.Analysis.InnerProductSpace.PiL2). -/
theorem dist_le_sqrt_mul {y z : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |y i - z i| ≤ B) :
    dist y z ≤ Real.sqrt d * B := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), dist (y i) (z i) ^ 2 ≤ B ^ 2 := by
    intro i _
    have hle : dist (y i) (z i) ≤ B := le_trans (le_of_eq (Real.dist_eq _ _)) (h i)
    have h0 : 0 ≤ dist (y i) (z i) := dist_nonneg
    first
    | exact pow_le_pow_left₀ h0 hle 2
    | nlinarith [hle, h0]
  have hs : ∑ i, dist (y i) (z i) ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    calc ∑ i, dist (y i) (z i) ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum hterm
      _ = (d : ℝ) * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc dist y z = Real.sqrt (∑ i, dist (y i) (z i) ^ 2) := EuclideanSpace.dist_eq y z
    _ ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt d * B := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB]

/-- The widest width `w` of a box of depth `k` is at most `a (2^{-k} vol(x_ρ))^{1/d}`: every width is at least `w/a` by
(i), so `(w/a)^d ≤ 2^{-k} vol(x_ρ)` (the proof of (iii)). -/
theorem widest_widths_le (hw : ∀ i, 0 < w0 i) (k : ℕ) :
    widest (widths w0 k) ≤ max 2 (aspect w0) * ((1 / 2 : ℝ) ^ k * ∏ i, w0 i) ^ (1 / (d : ℝ)) := by
  have ha : 0 < max 2 (aspect w0) := lt_of_lt_of_le two_pos (le_max_left 2 (aspect w0))
  have hWa : 0 < widest (widths w0 k) / max 2 (aspect w0) := div_pos (widest_pos (widths_pos hw k)) ha
  have hlow : ∀ j, widest (widths w0 k) / max 2 (aspect w0) ≤ widths w0 k j := by
    intro j
    have h : widest (widths w0 k) ≤ max 2 (aspect w0) * widths w0 k j := widest_le fun i => pair_le hw k i j
    rw [div_le_iff₀ ha]
    linarith
  have hpow : (widest (widths w0 k) / max 2 (aspect w0)) ^ d ≤ (1 / 2 : ℝ) ^ k * ∏ i, w0 i := by
    calc (widest (widths w0 k) / max 2 (aspect w0)) ^ d
        = ∏ _j : Fin d, widest (widths w0 k) / max 2 (aspect w0) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j, widths w0 k j := aspect_prod_le_prod_aux Finset.univ (fun j _ => hWa.le) (fun j _ => hlow j)
      _ = (1 / 2 : ℝ) ^ k * ∏ i, w0 i := prod_widths k
  have e : ((widest (widths w0 k) / max 2 (aspect w0)) ^ d) ^ (1 / (d : ℝ)) =
      widest (widths w0 k) / max 2 (aspect w0) := by
    rw [one_div (d : ℝ)]
    first
    | exact Real.pow_rpow_inv_natCast hWa.le (NeZero.ne d)
    | rw [← Real.rpow_natCast, ← Real.rpow_mul hWa.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d) : (d : ℝ) ≠ 0), Real.rpow_one]
  have hroot : widest (widths w0 k) / max 2 (aspect w0) ≤
      ((1 / 2 : ℝ) ^ k * ∏ i, w0 i) ^ (1 / (d : ℝ)) := by
    calc widest (widths w0 k) / max 2 (aspect w0)
        = ((widest (widths w0 k) / max 2 (aspect w0)) ^ d) ^ (1 / (d : ℝ)) := e.symm
      _ ≤ ((1 / 2 : ℝ) ^ k * ∏ i, w0 i) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hWa.le d) hpow (div_nonneg zero_le_one (Nat.cast_nonneg d))
  rw [div_le_iff₀ ha] at hroot
  linarith

/-- **Lem-Aspect (iii), the diameter, on the closure.** Two points of the closed box of depth `k` are within
`diam_k = √d a (2^{-k} vol(x_ρ))^{1/d}` of each other (Euclidean). -/
theorem lem_aspect_iii_diam_closure (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ closedBox xlo w0 q) (hz : WithLp.ofLp z ∈ closedBox xlo w0 q) :
    dist y z ≤ diamK w0 q.length := by
  have hW := widest_widths_le hw q.length
  have hB : 0 ≤ max 2 (aspect w0) * ((1 / 2 : ℝ) ^ q.length * ∏ l, w0 l) ^ (1 / (d : ℝ)) :=
    le_trans (widest_pos (widths_pos hw q.length)).le hW
  have hi : ∀ i, |y i - z i| ≤ max 2 (aspect w0) * ((1 / 2 : ℝ) ^ q.length * ∏ l, w0 l) ^ (1 / (d : ℝ)) := by
    intro i
    have h1 := abs_sub_le_width hy hz i
    rw [box_snd] at h1
    exact le_trans h1 (le_trans (le_widest _ i) hW)
  calc dist y z ≤ Real.sqrt d * (max 2 (aspect w0) * ((1 / 2 : ℝ) ^ q.length * ∏ l, w0 l) ^ (1 / (d : ℝ))) :=
        dist_le_sqrt_mul hB hi
    _ = diamK w0 q.length := by
        unfold diamK
        ring

/-- **Lem-Aspect (iii), the diameter.** Two points of a cell of depth `k` are within `diam_k` of each other. -/
theorem lem_aspect_iii_diam (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ cell xlo w0 q) (hz : WithLp.ofLp z ∈ cell xlo w0 q) : dist y z ≤ diamK w0 q.length :=
  lem_aspect_iii_diam_closure hw q (cell_subset_closedBox q hy) (cell_subset_closedBox q hz)

/-- **Lem-Aspect (iii): `diam_k` tends to `0`, in ε-k form.** -/
theorem diamK_small (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ m, k ≤ m → diamK w0 m < γ := by
  intro γ hγ
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc : 0 < Real.sqrt d * max 2 (aspect w0) :=
    mul_pos (Real.sqrt_pos.2 hd) (lt_of_lt_of_le two_pos (le_max_left 2 (aspect w0)))
  have hP : 0 < ∏ i, w0 i := Finset.prod_pos fun i _ => hw i
  obtain ⟨ε, hε⟩ : ∃ ε, ε = γ / (Real.sqrt d * max 2 (aspect w0)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos hγ hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hε0 d) hP) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, fun m hm => ?_⟩
  have hmk : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ k := by
    first
    | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    | exact pow_right_anti₀ (by norm_num) (by norm_num) hm
  have hkP : (1 / 2 : ℝ) ^ k * ∏ i, w0 i < ε ^ d := (lt_div_iff₀ hP).1 hk
  have hmP : (1 / 2 : ℝ) ^ m * ∏ i, w0 i < ε ^ d :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmk hP.le) hkP
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m * ∏ i, w0 i := mul_nonneg (pow_nonneg (by norm_num) m) hP.le
  have hroot : (ε ^ d) ^ (1 / (d : ℝ)) = ε := by
    rw [one_div (d : ℝ)]
    first
    | exact Real.pow_rpow_inv_natCast hε0.le (NeZero.ne d)
    | rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d) : (d : ℝ) ≠ 0), Real.rpow_one]
  have hX : ((1 / 2 : ℝ) ^ m * ∏ i, w0 i) ^ (1 / (d : ℝ)) < ε := by
    calc ((1 / 2 : ℝ) ^ m * ∏ i, w0 i) ^ (1 / (d : ℝ)) < (ε ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_lt_rpow h0 hmP (one_div_pos.2 hd)
      _ = ε := hroot
  rw [hε, lt_div_iff₀ hc] at hX
  unfold diamK
  linarith

/-- `diam_k` is nonnegative. -/
theorem diamK_nonneg (hw : ∀ i, 0 < w0 i) (k : ℕ) : 0 ≤ diamK w0 k := by
  have ha : 0 < max 2 (aspect w0) := lt_of_lt_of_le two_pos (le_max_left 2 (aspect w0))
  have hX : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k * ∏ i, w0 i :=
    mul_nonneg (pow_nonneg (by norm_num) k) (Finset.prod_pos fun i _ => hw i).le
  unfold diamK
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha.le) (Real.rpow_nonneg hX _)

/-- **Lem-Aspect (iii): `diam_k` tends to `0`.** As a limit along the depth: `diam_k → 0` in `Filter.atTop`. -/
theorem lem_aspect_iii_tendsto (hw : ∀ i, 0 < w0 i) : Filter.Tendsto (diamK w0) Filter.atTop (nhds (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := diamK_small hw ε hε
  refine ⟨k, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (diamK_nonneg hw m)]
  exact hk m hm

/-- **Lem-Aspect (iii): the regular scheme has shrinking cells, over the closure.** For every `γ > 0`, any two points of
the closed box of depth at least some `k` are closer than `γ` (Euclidean; the shape of
`VC.RegularPaving.small_of_deep`). -/
theorem lem_aspect_iii_shrink (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y z : EuclideanSpace ℝ (Fin d), WithLp.ofLp y ∈ closedBox xlo w0 q → WithLp.ofLp z ∈ closedBox xlo w0 q →
      dist y z < γ := by
  intro γ hγ
  obtain ⟨k, hk⟩ := diamK_small hw γ hγ
  exact ⟨k, fun q hq y z hy hz => lt_of_le_of_lt (lem_aspect_iii_diam_closure hw q hy hz) (hk q.length hq)⟩

/-- **Lem-Aspect (iii): shrinking cells, the cell form.** For every `γ > 0`, any two points of a (half-open) cell of
depth at least some `k` are closer than `γ` (from `lem_aspect_iii_shrink` and `cell_subset_closedBox`). -/
theorem lem_aspect_iii_shrink_cell (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y z : EuclideanSpace ℝ (Fin d), WithLp.ofLp y ∈ cell xlo w0 q → WithLp.ofLp z ∈ cell xlo w0 q →
      dist y z < γ := by
  intro γ hγ
  obtain ⟨k, hk⟩ := lem_aspect_iii_shrink (xlo := xlo) hw γ hγ
  exact ⟨k, fun q hq y z hy hz => hk q hq y z (cell_subset_closedBox q hy) (cell_subset_closedBox q hz)⟩

/-- **Lem-Aspect (iv), the diameter, on the closure.** Two points of the closed box of depth `k` are within
`√d W_ρ 2^{-⌊k/d⌋}` of each other (Euclidean). -/
theorem lem_aspect_iv_diam_closure (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ closedBox xlo w0 q) (hz : WithLp.ofLp z ∈ closedBox xlo w0 q) :
    dist y z ≤ Real.sqrt d * widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := by
  have hB : 0 ≤ widest w0 * (1 / 2 : ℝ) ^ (q.length / d) :=
    mul_nonneg (widest_pos hw).le (pow_nonneg (by norm_num) _)
  calc dist y z ≤ Real.sqrt d * (widest w0 * (1 / 2 : ℝ) ^ (q.length / d)) :=
        dist_le_sqrt_mul hB fun i => le_trans (abs_sub_le_width hy hz i) (lem_aspect_iv_width hw q i)
    _ = Real.sqrt d * widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := (mul_assoc _ _ _).symm

/-- **Lem-Aspect (iv), the diameter.** Two points of a cell of depth `k` are within `√d W_ρ 2^{-⌊k/d⌋}` of each
other. -/
theorem lem_aspect_iv_diam (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ cell xlo w0 q) (hz : WithLp.ofLp z ∈ cell xlo w0 q) :
    dist y z ≤ Real.sqrt d * widest w0 * (1 / 2 : ℝ) ^ (q.length / d) :=
  lem_aspect_iv_diam_closure hw q (cell_subset_closedBox q hy) (cell_subset_closedBox q hz)

end ProveDog.RegularPaving.Aspect

#print axioms ProveDog.RegularPaving.Aspect.le_widest
#print axioms ProveDog.RegularPaving.Aspect.widest_le
#print axioms ProveDog.RegularPaving.Aspect.narrowest_le
#print axioms ProveDog.RegularPaving.Aspect.exists_narrowest
#print axioms ProveDog.RegularPaving.Aspect.narrowest_pos
#print axioms ProveDog.RegularPaving.Aspect.widest_pos
#print axioms ProveDog.RegularPaving.Aspect.le_firstWidest
#print axioms ProveDog.RegularPaving.Aspect.firstWidest_le
#print axioms ProveDog.RegularPaving.Aspect.bisect_self
#print axioms ProveDog.RegularPaving.Aspect.bisect_ne
#print axioms ProveDog.RegularPaving.Aspect.prod_bisect
#print axioms ProveDog.RegularPaving.Aspect.widths_succ
#print axioms ProveDog.RegularPaving.Aspect.box_snd
#print axioms ProveDog.RegularPaving.Aspect.box_cons
#print axioms ProveDog.RegularPaving.Aspect.widths_pos
#print axioms ProveDog.RegularPaving.Aspect.narrowest_widths_pos
#print axioms ProveDog.RegularPaving.Aspect.pair_le
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_i
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_ii
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_ii_same
#print axioms ProveDog.RegularPaving.Aspect.prod_widths
#print axioms ProveDog.RegularPaving.Aspect.cell_eq_pi
#print axioms ProveDog.RegularPaving.Aspect.closedBox_eq_pi
#print axioms ProveDog.RegularPaving.Aspect.volume_cell
#print axioms ProveDog.RegularPaving.Aspect.volume_closedBox
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_volume
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_volume_cell
#print axioms ProveDog.RegularPaving.Aspect.widths_succ_le
#print axioms ProveDog.RegularPaving.Aspect.widths_antitone
#print axioms ProveDog.RegularPaving.Aspect.widths_add_le
#print axioms ProveDog.RegularPaving.Aspect.mem_above
#print axioms ProveDog.RegularPaving.Aspect.card_above_succ
#print axioms ProveDog.RegularPaving.Aspect.card_above_add
#print axioms ProveDog.RegularPaving.Aspect.widths_add_d_le
#print axioms ProveDog.RegularPaving.Aspect.widths_mul_le
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iv_width
#print axioms ProveDog.RegularPaving.Aspect.cell_subset_closedBox
#print axioms ProveDog.RegularPaving.Aspect.abs_sub_le_width
#print axioms ProveDog.RegularPaving.Aspect.dist_le_sqrt_mul
#print axioms ProveDog.RegularPaving.Aspect.widest_widths_le
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_diam_closure
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_diam
#print axioms ProveDog.RegularPaving.Aspect.diamK_small
#print axioms ProveDog.RegularPaving.Aspect.diamK_nonneg
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_tendsto
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_shrink
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iii_shrink_cell
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iv_diam_closure
#print axioms ProveDog.RegularPaving.Aspect.lem_aspect_iv_diam
