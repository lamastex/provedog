/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Point location in the regular scheme on a general root box: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Locate. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (its own, for `mid`, `locate` and `bookCell`; Aspect's, for `box`, `widths`,
`splitAxis` and `closedBox`; Labels', for `truncate`) and Mathlib, never a proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. Its Mathlib imports are among the proof module's,
which imports these and more (its tactic files and `Mathlib.Algebra.Order.Group.Abs`).

Split from the module `ProveDog.ProveDog.RegularPaving.Locate` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.Locate`). Each statement here is the v4.32 statement, character for character; the `variable`
lines and the `open` line are part of the statements and are kept. The one change is the namespace the `open` line names
for Labels: the source opened the v4.32 development's `L1MDE.Labels`, this file opens `ProveDog.RegularPaving.Labels`
(for `truncate`). No theorem sits in the Defs layer, so all 24 are here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Locate

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-! ### The labels -/

/-- The depth-`L` label has length `L`. -/
theorem length_locate (x : Fin d → ℝ) : ∀ L, (locate xlo w0 x L).length = L := by
  sorry

/-- Dropping the `j` deepest turns of the depth-`L + j` label gives the depth-`L` label. -/
theorem locate_drop (x : Fin d → ℝ) (L : ℕ) : ∀ j, (locate xlo w0 x (L + j)).drop j = locate xlo w0 x L := by
  sorry

/-- **The labels are nested.** Truncating the depth-`D` label to a depth `L <= D` gives the depth-`L` label. -/
theorem truncate_locate (x : Fin d → ℝ) {L D : ℕ} (h : L ≤ D) :
    truncate L (locate xlo w0 x D) = locate xlo w0 x L := by
  sorry

/-! ### The children's boxes -/

/-- The right child's lower corner on the split axis is the midpoint. -/
theorem box_fst_true_axis (q : List Bool) :
    (box xlo w0 (true :: q)).1 (splitAxis w0 q.length) = mid xlo w0 q := by
  sorry

/-- The left child's lower corner on the split axis is the parent's. -/
theorem box_fst_false_axis (q : List Bool) :
    (box xlo w0 (false :: q)).1 (splitAxis w0 q.length) = (box xlo w0 q).1 (splitAxis w0 q.length) := by
  sorry

/-- Off the split axis, a child's lower corner is the parent's. -/
theorem box_fst_cons_ne (b : Bool) (q : List Bool) {i : Fin d} (hi : i ≠ splitAxis w0 q.length) :
    (box xlo w0 (b :: q)).1 i = (box xlo w0 q).1 i := by
  sorry

/-- On the split axis, a child's width is half the parent's. -/
theorem box_snd_cons_axis (b : Bool) (q : List Bool) :
    (box xlo w0 (b :: q)).2 (splitAxis w0 q.length) = widths w0 q.length (splitAxis w0 q.length) / 2 := by
  sorry

/-- Off the split axis, a child's width is the parent's. -/
theorem box_snd_cons_ne (b : Bool) (q : List Bool) {i : Fin d} (hi : i ≠ splitAxis w0 q.length) :
    (box xlo w0 (b :: q)).2 i = (box xlo w0 q).2 i := by
  sorry

/-! ### A point lies in the closed box of its label -/

/-- A point of the closed box of `q` at or above the midpoint on the split axis lies in the right child's closed
box. -/
theorem mem_closedBox_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 q)
    (hm : mid xlo w0 q ≤ x (splitAxis w0 q.length)) : x ∈ closedBox xlo w0 (true :: q) := by
  sorry

/-- A point of the closed box of `q` at or below the midpoint on the split axis lies in the left child's closed
box. -/
theorem mem_closedBox_false {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 q)
    (hm : x (splitAxis w0 q.length) ≤ mid xlo w0 q) : x ∈ closedBox xlo w0 (false :: q) := by
  sorry

/-- **A point of the closed root box lies in the closed box of its label at every depth.** -/
theorem mem_closedBox_locate {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) :
    ∀ L, x ∈ closedBox xlo w0 (locate xlo w0 x L) := by
  sorry

/-! ### Distinct points are separated at a finite depth -/

/-- **Distinct points are separated at a finite depth** (Lem-Threshold (iii), its proof: "distinct points ... are
separated at some finite depth"; from Lem-Aspect (iv)). Two distinct points of the closed root box (positive widths)
have distinct labels at every depth `M >= K`, for some `K`. -/
theorem locate_separates (hw : ∀ i, 0 < w0 i) {x y : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 [])
    (hy : y ∈ closedBox xlo w0 []) (hxy : x ≠ y) :
    ∃ K, ∀ M, K ≤ M → locate xlo w0 x M ≠ locate xlo w0 y M := by
  sorry

/-! ### The book's cells, and the label names the book's cell -/

/-- Membership in the book's cell, unfolded. -/
theorem mem_bookCell {q : List Bool} {x : Fin d → ℝ} :
    x ∈ bookCell xlo w0 q ↔ x ∈ closedBox xlo w0 q ∧
      ∀ i, (box xlo w0 q).1 i + (box xlo w0 q).2 i ≠ xlo i + w0 i → x i < (box xlo w0 q).1 i + (box xlo w0 q).2 i := by
  sorry

/-- The book's root cell is the closed root box: a point of the closed root box lies in the root cell. -/
theorem mem_bookCell_nil {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) : x ∈ bookCell xlo w0 [] := by
  sorry

/-- Every box lies below the upper end of the root box (positive widths). -/
theorem box_upper_le (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) (i : Fin d), (box xlo w0 q).1 i + (box xlo w0 q).2 i ≤ xlo i + w0 i := by
  sorry

/-- The midpoint of a cut lies strictly below the upper end of the root box on the split axis (positive widths). -/
theorem mid_lt_upper (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    mid xlo w0 q < xlo (splitAxis w0 q.length) + w0 (splitAxis w0 q.length) := by
  sorry

/-- A point of the book's cell of `q` at or above the midpoint on the split axis lies in the right child's cell. -/
theorem mem_bookCell_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 q)
    (hm : mid xlo w0 q ≤ x (splitAxis w0 q.length)) : x ∈ bookCell xlo w0 (true :: q) := by
  sorry

/-- A point of the book's cell of `q` below the midpoint on the split axis lies in the left child's cell. -/
theorem mem_bookCell_false {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 q)
    (hm : x (splitAxis w0 q.length) < mid xlo w0 q) : x ∈ bookCell xlo w0 (false :: q) := by
  sorry

/-- **A point of the closed root box lies in the book's cell of its label at every depth.** -/
theorem mem_bookCell_locate {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) :
    ∀ L, x ∈ bookCell xlo w0 (locate xlo w0 x L) := by
  sorry

/-- A child's book cell lies in its parent's (positive widths). -/
theorem mem_bookCell_of_cons (hw : ∀ i, 0 < w0 i) {b : Bool} {q : List Bool} {x : Fin d → ℝ}
    (hx : x ∈ bookCell xlo w0 (b :: q)) : x ∈ bookCell xlo w0 q := by
  sorry

/-- A point of the right child's book cell is at or above the midpoint on the split axis. -/
theorem mid_le_of_mem_bookCell_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 (true :: q)) :
    mid xlo w0 q ≤ x (splitAxis w0 q.length) := by
  sorry

/-- A point of the left child's book cell is below the midpoint on the split axis (positive widths: the left child
never reaches the upper end of the root box on the split axis, so it is open there). -/
theorem lt_mid_of_mem_bookCell_false (hw : ∀ i, 0 < w0 i) {q : List Bool} {x : Fin d → ℝ}
    (hx : x ∈ bookCell xlo w0 (false :: q)) : x (splitAxis w0 q.length) < mid xlo w0 q := by
  sorry

/-- **The book's cells of one depth are disjoint: a point of the book's cell of `q` has label `q` at depth `|q|`**
(positive widths). At each cut the point lies in the right child iff the midpoint is at most its coordinate on the
split axis, in the left child iff its coordinate is below it, which is `locate`'s test. -/
theorem eq_locate (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} :
    ∀ {q : List Bool}, x ∈ bookCell xlo w0 q → q = locate xlo w0 x q.length := by
  sorry

/-- **The label names the book's cell.** For a point of the closed root box (positive widths), its depth-`|q|` label
is `q` exactly when it lies in the book's cell of `q` (from `mem_bookCell_locate` and `eq_locate`). -/
theorem locate_eq_iff (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (q : List Bool) :
    locate xlo w0 x q.length = q ↔ x ∈ bookCell xlo w0 q := by
  sorry

end ProveDog.RegularPaving.Locate
