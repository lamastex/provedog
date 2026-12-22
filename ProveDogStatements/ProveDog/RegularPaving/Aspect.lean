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
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Lem-Aspect (i)-(iv), aspect ratio and diameter of the regular scheme: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Aspect. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side.

Split from the module `ProveDog.ProveDog.RegularPaving.Aspect` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.Aspect`). Each statement here is the v4.32 statement, character for character. The `variable`
lines are part of the statements and are kept. The two theorems `univ_nonempty_fin` and `exists_widest` are not here:
the bodies of `widest`, `narrowest` and `firstWidest` use them, so they sit, with their proofs, in the Defs layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

/-! ### Widths: widest, narrowest, aspect ratio, first widest coordinate -/

/-- Every width is at most the widest. -/
theorem le_widest (v : Fin d → ℝ) (i : Fin d) : v i ≤ widest v := by
  sorry

/-- A common upper bound of the widths bounds the widest. -/
theorem widest_le {v : Fin d → ℝ} {c : ℝ} (h : ∀ i, v i ≤ c) : widest v ≤ c := by
  sorry

/-- The narrowest width is at most every width. -/
theorem narrowest_le (v : Fin d → ℝ) (i : Fin d) : narrowest v ≤ v i := by
  sorry

/-- Some coordinate attains the narrowest width. -/
theorem exists_narrowest (v : Fin d → ℝ) : ∃ j, narrowest v = v j := by
  sorry

/-- Positive widths have a positive narrowest width. -/
theorem narrowest_pos {v : Fin d → ℝ} (h : ∀ i, 0 < v i) : 0 < narrowest v := by
  sorry

/-- Positive widths have a positive widest width. -/
theorem widest_pos {v : Fin d → ℝ} (h : ∀ i, 0 < v i) : 0 < widest v := by
  sorry

/-- The first widest coordinate attains the largest width. -/
theorem le_firstWidest (v : Fin d → ℝ) (j : Fin d) : v j ≤ v (firstWidest v) := by
  sorry

/-- **The tie rule.** The first widest coordinate is at most every coordinate attaining the largest width. -/
theorem firstWidest_le (v : Fin d → ℝ) {i : Fin d} (h : ∀ j, v j ≤ v i) : firstWidest v ≤ i := by
  sorry

/-- Bisection halves the first widest width. -/
theorem bisect_self (v : Fin d → ℝ) : bisect v (firstWidest v) = v (firstWidest v) / 2 := by
  sorry

/-- Bisection keeps every other width. -/
theorem bisect_ne (v : Fin d → ℝ) {i : Fin d} (h : i ≠ firstWidest v) : bisect v i = v i := by
  sorry

/-- Each bisection halves the volume `∏_i v_i`. -/
theorem prod_bisect (v : Fin d → ℝ) : ∏ i, bisect v i = 1 / 2 * ∏ i, v i := by
  sorry

/-! ### The regular scheme on the root box -/

variable {xlo w0 : Fin d → ℝ}

/-- `w_{k+1} = bisect w_k`, by definition. -/
theorem widths_succ (k : ℕ) : widths w0 (k + 1) = bisect (widths w0 k) := by
  sorry

/-- The widths of the box of `q` are `w_{|q|}`. -/
theorem box_snd : ∀ q : List Bool, (box xlo w0 q).2 = widths w0 q.length := by
  sorry

/-- **The cut of a child.** The child `b :: q` is cut along `ι_{|q|} = splitAxis w0 |q|`: its widths are
`bisect w_{|q|}`, and its lower corner is the parent's, updated at `splitAxis w0 |q|` only (moved up by half the
parent's width there for the right child `true`, kept for the left child `false`). -/
theorem box_cons (b : Bool) (q : List Bool) :
    (box xlo w0 (b :: q)).2 = bisect (widths w0 q.length) ∧
      (box xlo w0 (b :: q)).1 = Function.update (box xlo w0 q).1 (splitAxis w0 q.length)
        (if b then (box xlo w0 q).1 (splitAxis w0 q.length) + widths w0 q.length (splitAxis w0 q.length) / 2
          else (box xlo w0 q).1 (splitAxis w0 q.length)) := by
  sorry

/-! ### Lem-Aspect (i) and (ii) -/

/-- **Positive widths.** Halving keeps every width, so the narrowest, positive at every depth (needed by (i)). -/
theorem widths_pos (hw : ∀ i, 0 < w0 i) : ∀ (k : ℕ) (i : Fin d), 0 < widths w0 k i := by
  sorry

/-- The narrowest width at every depth is positive. -/
theorem narrowest_widths_pos (hw : ∀ i, 0 < w0 i) (k : ℕ) : 0 < narrowest (widths w0 k) := by
  sorry

/-- **Lem-Aspect (i), pairwise.** At every depth each width is at most `a = max(2, a_ρ)` times each other width: a
halved widest width `w/2` either stays at least the narrowest width, or becomes the narrowest with every width at most
`w ≤ 2 (w/2)`. -/
theorem pair_le (hw : ∀ i, 0 < w0 i) :
    ∀ (k : ℕ) (i j : Fin d), widths w0 k i ≤ max 2 (aspect w0) * widths w0 k j := by
  sorry

/-- **Lem-Aspect (i).** Every box of the regular scheme has aspect ratio at most `a = max(2, a_ρ)`. -/
theorem lem_aspect_i (hw : ∀ i, 0 < w0 i) (q : List Bool) : aspect (box xlo w0 q).2 ≤ max 2 (aspect w0) := by
  sorry

/-- **Lem-Aspect (ii), the structural half.** Every box of depth `k` has the widths `w_k`, which depend on `k` alone,
so it is split along the one axis `ι_k`, the first widest coordinate of `w_k`. -/
theorem lem_aspect_ii (q : List Bool) :
    (box xlo w0 q).2 = widths w0 q.length ∧ firstWidest (box xlo w0 q).2 = splitAxis w0 q.length := by
  sorry

/-- **Lem-Aspect (ii).** All boxes of one depth have the same widths. -/
theorem lem_aspect_ii_same {q q' : List Bool} (h : q.length = q'.length) :
    (box xlo w0 q).2 = (box xlo w0 q').2 := by
  sorry

/-! ### Lem-Aspect (iii): the volume -/

/-- `∏_i (w_k)_i = 2^{-k} ∏_i w_i`: each bisection halves the volume. -/
theorem prod_widths : ∀ k : ℕ, ∏ i, widths w0 k i = (1 / 2 : ℝ) ^ k * ∏ i, w0 i := by
  sorry

/-- The cell of `q` is the product of its half-open coordinate intervals. -/
theorem cell_eq_pi (q : List Bool) : cell xlo w0 q =
    Set.pi Set.univ fun i => Set.Ico ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) := by
  sorry

/-- The closed box of `q` is the product of its closed coordinate intervals. -/
theorem closedBox_eq_pi (q : List Bool) : closedBox xlo w0 q =
    Set.pi Set.univ fun i => Set.Icc ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) := by
  sorry

/-- The Lebesgue measure of the cell of `q` is the product of its widths. -/
theorem volume_cell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (cell xlo w0 q)).toReal = ∏ i, (box xlo w0 q).2 i := by
  sorry

/-- The Lebesgue measure of the closed box of `q` is the product of its widths. -/
theorem volume_closedBox (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (closedBox xlo w0 q)).toReal = ∏ i, (box xlo w0 q).2 i := by
  sorry

/-- **Lem-Aspect (iii), the volume.** A box of depth `k` has volume `2^{-k} vol(x_ρ)` (Lebesgue measure), with one
closure convention on both sides: the closed box of depth `k` against the closed root box `x_ρ`. -/
theorem lem_aspect_iii_volume (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (closedBox xlo w0 q)).toReal =
      (1 / 2 : ℝ) ^ q.length * (MeasureTheory.volume (closedBox xlo w0 [])).toReal := by
  sorry

/-- **Lem-Aspect (iii), the volume, half-open form.** The cell of depth `k` has volume `2^{-k}` times that of the root
cell (the same identity for the half-open cells). -/
theorem lem_aspect_iii_volume_cell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (MeasureTheory.volume (cell xlo w0 q)).toReal =
      (1 / 2 : ℝ) ^ q.length * (MeasureTheory.volume (cell xlo w0 [])).toReal := by
  sorry

/-! ### Lem-Aspect (iv): the widths -/

/-- A width never grows in one bisection. -/
theorem widths_succ_le (hw : ∀ i, 0 < w0 i) (k : ℕ) (i : Fin d) : widths w0 (k + 1) i ≤ widths w0 k i := by
  sorry

/-- The widths are antitone in the depth (Pi order): Mathlib's antitone_nat_of_succ_le from `widths_succ_le`. -/
theorem widths_antitone (hw : ∀ i, 0 < w0 i) : Antitone (widths w0) := by
  sorry

/-- A width never grows (from `widths_antitone`). -/
theorem widths_add_le (hw : ∀ i, 0 < w0 i) (k : ℕ) :
    ∀ (j : ℕ) (i : Fin d), widths w0 (k + j) i ≤ widths w0 k i := by
  sorry

/-- Membership in `above T v`: the width exceeds `T / 2`. -/
theorem mem_above {T : ℝ} {v : Fin d → ℝ} {i : Fin d} : i ∈ above T v ↔ T / 2 < v i := by
  sorry

/-- **The proof of (iv), one bisection.** If every width is at most `T`, a bisection lowers by one the number of widths
above `T / 2`, until there are none. -/
theorem card_above_succ (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) :
    (above T (widths w0 (k + 1))).card ≤ (above T (widths w0 k)).card - 1 := by
  sorry

/-- `j` bisections below a depth whose widths are at most `T` leave at most `d - j` widths above `T / 2`. -/
theorem card_above_add (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) :
    ∀ j : ℕ, (above T (widths w0 (k + j))).card ≤ d - j := by
  sorry

/-- **The proof of (iv), `d` bisections.** If every width is at most `T`, then `d` bisections later every width is at
most `T / 2`. -/
theorem widths_add_d_le (hw : ∀ i, 0 < w0 i) {T : ℝ} {k : ℕ} (hT : ∀ i, widths w0 k i ≤ T) (i : Fin d) :
    widths w0 (k + d) i ≤ T / 2 := by
  sorry

/-- Every width at depth `d n` is at most `W_ρ 2^{-n}`. -/
theorem widths_mul_le (hw : ∀ i, 0 < w0 i) :
    ∀ (n : ℕ) (i : Fin d), widths w0 (d * n) i ≤ widest w0 * (1 / 2 : ℝ) ^ n := by
  sorry

/-- **Lem-Aspect (iv), the widths.** Every width of a box of depth `k` is at most `W_ρ 2^{-⌊k/d⌋}`. -/
theorem lem_aspect_iv_width (hw : ∀ i, 0 < w0 i) (q : List Bool) (i : Fin d) :
    (box xlo w0 q).2 i ≤ widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := by
  sorry

/-! ### Euclidean diameters: Lem-Aspect (iii) and (iv) -/

/-- The cell of `q` lies in its closed box. -/
theorem cell_subset_closedBox (q : List Bool) : cell xlo w0 q ⊆ closedBox xlo w0 q := by
  sorry

/-- Two points of the closed box of `q` differ by at most its width in each coordinate. -/
theorem abs_sub_le_width {q : List Bool} {y z : Fin d → ℝ} (hy : y ∈ closedBox xlo w0 q)
    (hz : z ∈ closedBox xlo w0 q) (i : Fin d) : |y i - z i| ≤ (box xlo w0 q).2 i := by
  sorry

/-- A coordinatewise bound gives the Euclidean one: `|y_i - z_i| ≤ B` for every `i` gives `dist y z ≤ √d · B`.
A corollary of Mathlib's PiLp.lipschitzWith_toLp at p = 2 (PiLp.lean:668) with dist_pi_le_iff; kept local because the
ENNReal/NNReal casts to reach √d add compile risk; an upstream candidate
(ProveDog.Mathlib.Analysis.InnerProductSpace.PiL2). -/
theorem dist_le_sqrt_mul {y z : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |y i - z i| ≤ B) :
    dist y z ≤ Real.sqrt d * B := by
  sorry

/-- The widest width `w` of a box of depth `k` is at most `a (2^{-k} vol(x_ρ))^{1/d}`: every width is at least `w/a` by
(i), so `(w/a)^d ≤ 2^{-k} vol(x_ρ)` (the proof of (iii)). -/
theorem widest_widths_le (hw : ∀ i, 0 < w0 i) (k : ℕ) :
    widest (widths w0 k) ≤ max 2 (aspect w0) * ((1 / 2 : ℝ) ^ k * ∏ i, w0 i) ^ (1 / (d : ℝ)) := by
  sorry

/-- **Lem-Aspect (iii), the diameter, on the closure.** Two points of the closed box of depth `k` are within
`diam_k = √d a (2^{-k} vol(x_ρ))^{1/d}` of each other (Euclidean). -/
theorem lem_aspect_iii_diam_closure (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ closedBox xlo w0 q) (hz : WithLp.ofLp z ∈ closedBox xlo w0 q) :
    dist y z ≤ diamK w0 q.length := by
  sorry

/-- **Lem-Aspect (iii), the diameter.** Two points of a cell of depth `k` are within `diam_k` of each other. -/
theorem lem_aspect_iii_diam (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ cell xlo w0 q) (hz : WithLp.ofLp z ∈ cell xlo w0 q) : dist y z ≤ diamK w0 q.length := by
  sorry

/-- **Lem-Aspect (iii): `diam_k` tends to `0`, in ε-k form.** -/
theorem diamK_small (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ m, k ≤ m → diamK w0 m < γ := by
  sorry

/-- `diam_k` is nonnegative. -/
theorem diamK_nonneg (hw : ∀ i, 0 < w0 i) (k : ℕ) : 0 ≤ diamK w0 k := by
  sorry

/-- **Lem-Aspect (iii): `diam_k` tends to `0`.** As a limit along the depth: `diam_k → 0` in `Filter.atTop`. -/
theorem lem_aspect_iii_tendsto (hw : ∀ i, 0 < w0 i) : Filter.Tendsto (diamK w0) Filter.atTop (nhds (0 : ℝ)) := by
  sorry

/-- **Lem-Aspect (iii): the regular scheme has shrinking cells, over the closure.** For every `γ > 0`, any two points of
the closed box of depth at least some `k` are closer than `γ` (Euclidean; the shape of
`VC.RegularPaving.small_of_deep`). -/
theorem lem_aspect_iii_shrink (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y z : EuclideanSpace ℝ (Fin d), WithLp.ofLp y ∈ closedBox xlo w0 q → WithLp.ofLp z ∈ closedBox xlo w0 q →
      dist y z < γ := by
  sorry

/-- **Lem-Aspect (iii): shrinking cells, the cell form.** For every `γ > 0`, any two points of a (half-open) cell of
depth at least some `k` are closer than `γ` (from `lem_aspect_iii_shrink` and `cell_subset_closedBox`). -/
theorem lem_aspect_iii_shrink_cell (hw : ∀ i, 0 < w0 i) : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y z : EuclideanSpace ℝ (Fin d), WithLp.ofLp y ∈ cell xlo w0 q → WithLp.ofLp z ∈ cell xlo w0 q →
      dist y z < γ := by
  sorry

/-- **Lem-Aspect (iv), the diameter, on the closure.** Two points of the closed box of depth `k` are within
`√d W_ρ 2^{-⌊k/d⌋}` of each other (Euclidean). -/
theorem lem_aspect_iv_diam_closure (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ closedBox xlo w0 q) (hz : WithLp.ofLp z ∈ closedBox xlo w0 q) :
    dist y z ≤ Real.sqrt d * widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := by
  sorry

/-- **Lem-Aspect (iv), the diameter.** Two points of a cell of depth `k` are within `√d W_ρ 2^{-⌊k/d⌋}` of each
other. -/
theorem lem_aspect_iv_diam (hw : ∀ i, 0 < w0 i) (q : List Bool) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : WithLp.ofLp y ∈ cell xlo w0 q) (hz : WithLp.ofLp z ∈ cell xlo w0 q) :
    dist y z ≤ Real.sqrt d * widest w0 * (1 / 2 : ℝ) ^ (q.length / d) := by
  sorry

end ProveDog.RegularPaving.Aspect
