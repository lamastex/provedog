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
public import ProveDog.ProveDog.RegularPaving.Aspect
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Point location in the regular scheme on a general root box: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Locate. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`mid`, `locate`,
`bookCell`) live in the Defs layer, `ProveDogDefs.ProveDog.RegularPaving.Locate`, and each theorem below is stated, with
the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.RegularPaving.Locate`, which this module never imports. It imports the Defs layers of
Locate, Aspect and Labels (Labels' for `truncate` only: no Labels theorem is cited), the proof module of Aspect (for its
frozen theorems `box_snd`, `box_cons`, `bisect_self`, `bisect_ne`, `widths_pos`, `widest_pos`, `abs_sub_le_width` and
`lem_aspect_iv_width`, cited, never re-proved), and narrow Mathlib.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/RegularPaving/Locate.lean` (namespace unchanged, `ProveDog.RegularPaving.Locate`). The
proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels` read as the release's `ProveDog.RegularPaving.Labels`.
Every hypothesis is the statement's own. Where a proof differs from the source's:
- The definitions `mid`, `locate` and `bookCell` moved to the Defs layer; the proofs cite them there.
- `box_fst_true_axis` and `box_fst_false_axis` avoid core's deprecated `if_pos` / `if_neg`: `Function.update_self`
  alone comes first (the `if` on a literal turn reduces by definition), the source's
  `(Function.update_self _ _ _).trans (if_pos rfl)` / `.trans (if_neg (by decide))` second.
- `locate_separates` states the source's `obtain ... := Function.ne_iff.1 hxy` as a typed `obtain` (`∃ i, x i ≠ y i`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `length_locate` (`simp only [locate, List.length_cons, ...]` against a `show` of the unfolded length);
  `locate_drop` (`simp only` with core's `List.drop_succ_cons` against the recursive call read up to definitional
  unfolding, with and without the source's `rw [← Nat.add_assoc]`); `mem_closedBox_locate` and `mem_bookCell_locate`
  (`simp only [locate]` against a `show` of the unfolded label, so that the `decide` that `decide_eq_true` /
  `decide_eq_false` rewrite carries this module's instance); `locate_separates` (`Function.ne_iff` against
  `Classical.byContradiction` with `funext`; `abs_pos` with `sub_ne_zero` against `not_le`, `abs_le`, `le_antisymm` and
  `linarith`; `pow_le_pow_of_le_one` against `pow_right_anti₀`, as Aspect's `diamK_small`); `eq_locate` (`simp only
  [locate]` with the `simp [h2]` / `simp [h1]` closings against a `show` of the unfolded label with `decide_eq_false` /
  `decide_eq_true`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Locate

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-! ### The labels -/

/-- The depth-`L` label has length `L`. -/
theorem length_locate (x : Fin d → ℝ) : ∀ L, (locate xlo w0 x L).length = L
  | 0 => rfl
  | L + 1 => by
    first
    | (simp only [locate, List.length_cons, length_locate x L]; done)
    | (show (locate xlo w0 x L).length + 1 = L + 1
       rw [length_locate x L])

/-- Dropping the `j` deepest turns of the depth-`L + j` label gives the depth-`L` label. -/
theorem locate_drop (x : Fin d → ℝ) (L : ℕ) : ∀ j, (locate xlo w0 x (L + j)).drop j = locate xlo w0 x L
  | 0 => rfl
  | j + 1 => by
    first
    | (rw [← Nat.add_assoc]
       simp only [locate, List.drop_succ_cons]
       exact locate_drop x L j)
    | (rw [← Nat.add_assoc]
       exact locate_drop x L j)
    | exact locate_drop x L j

/-- **The labels are nested.** Truncating the depth-`D` label to a depth `L <= D` gives the depth-`L` label. -/
theorem truncate_locate (x : Fin d → ℝ) {L D : ℕ} (h : L ≤ D) :
    truncate L (locate xlo w0 x D) = locate xlo w0 x L := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold truncate
  rw [length_locate, Nat.add_sub_cancel_left]
  exact locate_drop x L j

/-! ### The children's boxes -/

/-- The right child's lower corner on the split axis is the midpoint. -/
theorem box_fst_true_axis (q : List Bool) :
    (box xlo w0 (true :: q)).1 (splitAxis w0 q.length) = mid xlo w0 q := by
  rw [(box_cons (xlo := xlo) (w0 := w0) true q).2]
  first
  | exact Function.update_self _ _ _
  | exact (Function.update_self _ _ _).trans (if_pos rfl)

/-- The left child's lower corner on the split axis is the parent's. -/
theorem box_fst_false_axis (q : List Bool) :
    (box xlo w0 (false :: q)).1 (splitAxis w0 q.length) = (box xlo w0 q).1 (splitAxis w0 q.length) := by
  rw [(box_cons (xlo := xlo) (w0 := w0) false q).2]
  first
  | exact Function.update_self _ _ _
  | exact (Function.update_self _ _ _).trans (if_neg (by decide))

/-- Off the split axis, a child's lower corner is the parent's. -/
theorem box_fst_cons_ne (b : Bool) (q : List Bool) {i : Fin d} (hi : i ≠ splitAxis w0 q.length) :
    (box xlo w0 (b :: q)).1 i = (box xlo w0 q).1 i := by
  rw [(box_cons (xlo := xlo) (w0 := w0) b q).2]
  exact Function.update_of_ne hi _ _

/-- On the split axis, a child's width is half the parent's. -/
theorem box_snd_cons_axis (b : Bool) (q : List Bool) :
    (box xlo w0 (b :: q)).2 (splitAxis w0 q.length) = widths w0 q.length (splitAxis w0 q.length) / 2 := by
  rw [(box_cons (xlo := xlo) (w0 := w0) b q).1]
  exact bisect_self (widths w0 q.length)

/-- Off the split axis, a child's width is the parent's. -/
theorem box_snd_cons_ne (b : Bool) (q : List Bool) {i : Fin d} (hi : i ≠ splitAxis w0 q.length) :
    (box xlo w0 (b :: q)).2 i = (box xlo w0 q).2 i := by
  rw [(box_cons (xlo := xlo) (w0 := w0) b q).1, box_snd (xlo := xlo) (w0 := w0) q]
  exact bisect_ne (widths w0 q.length) hi

/-! ### A point lies in the closed box of its label -/

/-- A point of the closed box of `q` at or above the midpoint on the split axis lies in the right child's closed
box. -/
theorem mem_closedBox_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 q)
    (hm : mid xlo w0 q ≤ x (splitAxis w0 q.length)) : x ∈ closedBox xlo w0 (true :: q) := by
  simp only [closedBox, Set.mem_setOf_eq] at hx ⊢
  intro i
  by_cases hi : i = splitAxis w0 q.length
  · rw [hi, box_fst_true_axis, box_snd_cons_axis]
    have hup := (hx (splitAxis w0 q.length)).2
    rw [box_snd] at hup
    unfold mid at hm ⊢
    exact ⟨hm, by linarith⟩
  · rw [box_fst_cons_ne true q hi, box_snd_cons_ne true q hi]
    exact hx i

/-- A point of the closed box of `q` at or below the midpoint on the split axis lies in the left child's closed
box. -/
theorem mem_closedBox_false {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 q)
    (hm : x (splitAxis w0 q.length) ≤ mid xlo w0 q) : x ∈ closedBox xlo w0 (false :: q) := by
  simp only [closedBox, Set.mem_setOf_eq] at hx ⊢
  intro i
  by_cases hi : i = splitAxis w0 q.length
  · rw [hi, box_fst_false_axis, box_snd_cons_axis]
    unfold mid at hm
    exact ⟨(hx (splitAxis w0 q.length)).1, hm⟩
  · rw [box_fst_cons_ne false q hi, box_snd_cons_ne false q hi]
    exact hx i

/-- **A point of the closed root box lies in the closed box of its label at every depth.** -/
theorem mem_closedBox_locate {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) :
    ∀ L, x ∈ closedBox xlo w0 (locate xlo w0 x L)
  | 0 => hx
  | L + 1 => by
    have ih := mem_closedBox_locate hx L
    first
    | (simp only [locate]
       by_cases h : mid xlo w0 (locate xlo w0 x L) ≤ x (splitAxis w0 (locate xlo w0 x L).length)
       · rw [decide_eq_true h]
         exact mem_closedBox_true ih h
       · rw [decide_eq_false h]
         exact mem_closedBox_false ih (le_of_lt (not_le.mp h)))
    | (show x ∈ closedBox xlo w0 (decide (mid xlo w0 (locate xlo w0 x L) ≤
           x (splitAxis w0 (locate xlo w0 x L).length)) :: locate xlo w0 x L)
       by_cases h : mid xlo w0 (locate xlo w0 x L) ≤ x (splitAxis w0 (locate xlo w0 x L).length)
       · rw [decide_eq_true h]
         exact mem_closedBox_true ih h
       · rw [decide_eq_false h]
         exact mem_closedBox_false ih (le_of_lt (not_le.mp h)))

/-! ### Distinct points are separated at a finite depth -/

/-- **Distinct points are separated at a finite depth** (Lem-Threshold (iii), its proof: "distinct points ... are
separated at some finite depth"; from Lem-Aspect (iv)). Two distinct points of the closed root box (positive widths)
have distinct labels at every depth `M >= K`, for some `K`. -/
theorem locate_separates (hw : ∀ i, 0 < w0 i) {x y : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 [])
    (hy : y ∈ closedBox xlo w0 []) (hxy : x ≠ y) :
    ∃ K, ∀ M, K ≤ M → locate xlo w0 x M ≠ locate xlo w0 y M := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    first
    | exact Function.ne_iff.1 hxy
    | exact Classical.byContradiction fun hne =>
        hxy (funext fun j => Classical.byContradiction fun hj => hne ⟨j, hj⟩)
  have hδ : 0 < |x i - y i| := by
    first
    | exact abs_pos.2 (sub_ne_zero.2 hi)
    | exact not_le.mp fun h => hi (le_antisymm (by linarith [(abs_le.1 h).1, (abs_le.1 h).2])
        (by linarith [(abs_le.1 h).1, (abs_le.1 h).2]))
  have hW : 0 < widest w0 := widest_pos hw
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hW) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨d * n, fun M hM hloc => ?_⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hnM : n ≤ M / d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hM)
  have h3 : (1 / 2 : ℝ) ^ (M / d) ≤ (1 / 2) ^ n := by
    first
    | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
    | exact pow_right_anti₀ (by norm_num) (by norm_num) hnM
  have h5 : widest w0 * (1 / 2 : ℝ) ^ (M / d) < |x i - y i| :=
    calc widest w0 * (1 / 2 : ℝ) ^ (M / d) ≤ widest w0 * (1 / 2) ^ n := mul_le_mul_of_nonneg_left h3 hW.le
      _ = (1 / 2 : ℝ) ^ n * widest w0 := mul_comm _ _
      _ < |x i - y i| := (lt_div_iff₀ hW).1 hn
  have hxq := mem_closedBox_locate (w0 := w0) hx M
  have hyq := mem_closedBox_locate (w0 := w0) hy M
  rw [hloc] at hxq
  have h1 := abs_sub_le_width hxq hyq i
  have h2 := lem_aspect_iv_width (xlo := xlo) hw (locate xlo w0 y M) i
  rw [length_locate] at h2
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans h1 h2) h5)

/-! ### The book's cells, and the label names the book's cell -/

/-- Membership in the book's cell, unfolded. -/
theorem mem_bookCell {q : List Bool} {x : Fin d → ℝ} :
    x ∈ bookCell xlo w0 q ↔ x ∈ closedBox xlo w0 q ∧
      ∀ i, (box xlo w0 q).1 i + (box xlo w0 q).2 i ≠ xlo i + w0 i → x i < (box xlo w0 q).1 i + (box xlo w0 q).2 i :=
  Iff.rfl

/-- The book's root cell is the closed root box: a point of the closed root box lies in the root cell. -/
theorem mem_bookCell_nil {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) : x ∈ bookCell xlo w0 [] :=
  mem_bookCell.2 ⟨hx, fun _ hi => (hi rfl).elim⟩

/-- Every box lies below the upper end of the root box (positive widths). -/
theorem box_upper_le (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) (i : Fin d), (box xlo w0 q).1 i + (box xlo w0 q).2 i ≤ xlo i + w0 i
  | [], _ => le_rfl
  | b :: q, i => by
    have ih := box_upper_le hw q i
    by_cases hia : i = splitAxis w0 q.length
    · have hp := widths_pos hw q.length (splitAxis w0 q.length)
      rw [hia] at ih ⊢
      rw [box_snd_cons_axis]
      rw [box_snd] at ih
      cases b
      · rw [box_fst_false_axis]
        linarith
      · rw [box_fst_true_axis]
        unfold mid
        linarith
    · rw [box_fst_cons_ne b q hia, box_snd_cons_ne b q hia]
      exact ih

/-- The midpoint of a cut lies strictly below the upper end of the root box on the split axis (positive widths). -/
theorem mid_lt_upper (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    mid xlo w0 q < xlo (splitAxis w0 q.length) + w0 (splitAxis w0 q.length) := by
  have h1 := box_upper_le (xlo := xlo) hw q (splitAxis w0 q.length)
  have hp := widths_pos hw q.length (splitAxis w0 q.length)
  rw [box_snd] at h1
  unfold mid
  linarith

/-- A point of the book's cell of `q` at or above the midpoint on the split axis lies in the right child's cell. -/
theorem mem_bookCell_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 q)
    (hm : mid xlo w0 q ≤ x (splitAxis w0 q.length)) : x ∈ bookCell xlo w0 (true :: q) := by
  obtain ⟨hc, hlt⟩ := mem_bookCell.1 hx
  refine mem_bookCell.2 ⟨mem_closedBox_true hc hm, fun i hi => ?_⟩
  by_cases hia : i = splitAxis w0 q.length
  · have he : (box xlo w0 (true :: q)).1 i + (box xlo w0 (true :: q)).2 i =
        (box xlo w0 q).1 i + (box xlo w0 q).2 i := by
      rw [hia, box_fst_true_axis, box_snd_cons_axis, box_snd]
      unfold mid
      ring
    rw [he] at hi ⊢
    exact hlt i hi
  · rw [box_fst_cons_ne true q hia, box_snd_cons_ne true q hia] at hi ⊢
    exact hlt i hi

/-- A point of the book's cell of `q` below the midpoint on the split axis lies in the left child's cell. -/
theorem mem_bookCell_false {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 q)
    (hm : x (splitAxis w0 q.length) < mid xlo w0 q) : x ∈ bookCell xlo w0 (false :: q) := by
  obtain ⟨hc, hlt⟩ := mem_bookCell.1 hx
  refine mem_bookCell.2 ⟨mem_closedBox_false hc (le_of_lt hm), fun i hi => ?_⟩
  by_cases hia : i = splitAxis w0 q.length
  · rw [hia, box_fst_false_axis, box_snd_cons_axis]
    unfold mid at hm
    exact hm
  · rw [box_fst_cons_ne false q hia, box_snd_cons_ne false q hia] at hi ⊢
    exact hlt i hi

/-- **A point of the closed root box lies in the book's cell of its label at every depth.** -/
theorem mem_bookCell_locate {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) :
    ∀ L, x ∈ bookCell xlo w0 (locate xlo w0 x L)
  | 0 => mem_bookCell_nil hx
  | L + 1 => by
    have ih := mem_bookCell_locate hx L
    first
    | (simp only [locate]
       by_cases h : mid xlo w0 (locate xlo w0 x L) ≤ x (splitAxis w0 (locate xlo w0 x L).length)
       · rw [decide_eq_true h]
         exact mem_bookCell_true ih h
       · rw [decide_eq_false h]
         exact mem_bookCell_false ih (not_le.mp h))
    | (show x ∈ bookCell xlo w0 (decide (mid xlo w0 (locate xlo w0 x L) ≤
           x (splitAxis w0 (locate xlo w0 x L).length)) :: locate xlo w0 x L)
       by_cases h : mid xlo w0 (locate xlo w0 x L) ≤ x (splitAxis w0 (locate xlo w0 x L).length)
       · rw [decide_eq_true h]
         exact mem_bookCell_true ih h
       · rw [decide_eq_false h]
         exact mem_bookCell_false ih (not_le.mp h))

/-- A child's book cell lies in its parent's (positive widths). -/
theorem mem_bookCell_of_cons (hw : ∀ i, 0 < w0 i) {b : Bool} {q : List Bool} {x : Fin d → ℝ}
    (hx : x ∈ bookCell xlo w0 (b :: q)) : x ∈ bookCell xlo w0 q := by
  obtain ⟨hc, hlt⟩ := mem_bookCell.1 hx
  have hp := widths_pos hw q.length (splitAxis w0 q.length)
  simp only [closedBox, Set.mem_setOf_eq] at hc
  refine mem_bookCell.2 ⟨?_, fun i hi => ?_⟩
  · simp only [closedBox, Set.mem_setOf_eq]
    intro i
    by_cases hia : i = splitAxis w0 q.length
    · have h := hc i
      rw [hia, box_snd_cons_axis] at h
      rw [hia, box_snd]
      cases b
      · rw [box_fst_false_axis] at h
        exact ⟨h.1, by linarith [h.2]⟩
      · rw [box_fst_true_axis] at h
        unfold mid at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := hc i
      rw [box_fst_cons_ne b q hia, box_snd_cons_ne b q hia] at h
      exact h
  · by_cases hia : i = splitAxis w0 q.length
    · rw [hia, box_snd] at hi ⊢
      cases b
      · have h := hc (splitAxis w0 q.length)
        rw [box_fst_false_axis, box_snd_cons_axis] at h
        linarith [h.2]
      · have h2 := hlt (splitAxis w0 q.length)
        rw [box_fst_true_axis, box_snd_cons_axis] at h2
        have he : mid xlo w0 q + widths w0 q.length (splitAxis w0 q.length) / 2 =
            (box xlo w0 q).1 (splitAxis w0 q.length) + widths w0 q.length (splitAxis w0 q.length) := by
          unfold mid
          ring
        rw [he] at h2
        exact h2 hi
    · have h := hlt i
      rw [box_fst_cons_ne b q hia, box_snd_cons_ne b q hia] at h
      exact h hi

/-- A point of the right child's book cell is at or above the midpoint on the split axis. -/
theorem mid_le_of_mem_bookCell_true {q : List Bool} {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 (true :: q)) :
    mid xlo w0 q ≤ x (splitAxis w0 q.length) := by
  have hc := (mem_bookCell.1 hx).1
  simp only [closedBox, Set.mem_setOf_eq] at hc
  have h := (hc (splitAxis w0 q.length)).1
  rw [box_fst_true_axis] at h
  exact h

/-- A point of the left child's book cell is below the midpoint on the split axis (positive widths: the left child
never reaches the upper end of the root box on the split axis, so it is open there). -/
theorem lt_mid_of_mem_bookCell_false (hw : ∀ i, 0 < w0 i) {q : List Bool} {x : Fin d → ℝ}
    (hx : x ∈ bookCell xlo w0 (false :: q)) : x (splitAxis w0 q.length) < mid xlo w0 q := by
  have h := (mem_bookCell.1 hx).2 (splitAxis w0 q.length)
  rw [box_fst_false_axis, box_snd_cons_axis] at h
  have hm := mid_lt_upper (xlo := xlo) hw q
  unfold mid at hm ⊢
  exact h (ne_of_lt hm)

/-- **The book's cells of one depth are disjoint: a point of the book's cell of `q` has label `q` at depth `|q|`**
(positive widths). At each cut the point lies in the right child iff the midpoint is at most its coordinate on the
split axis, in the left child iff its coordinate is below it, which is `locate`'s test. -/
theorem eq_locate (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} :
    ∀ {q : List Bool}, x ∈ bookCell xlo w0 q → q = locate xlo w0 x q.length
  | [], _ => rfl
  | b :: q, h => by
    have ih := eq_locate hw (mem_bookCell_of_cons hw h)
    first
    | (rw [List.length_cons]
       simp only [locate]
       rw [← ih]
       cases b
       · have h1 := lt_mid_of_mem_bookCell_false hw h
         have h2 : ¬ mid xlo w0 q ≤ x (splitAxis w0 q.length) := not_le.mpr h1
         simp [h2]
       · have h1 := mid_le_of_mem_bookCell_true h
         simp [h1])
    | (show b :: q = decide (mid xlo w0 (locate xlo w0 x q.length) ≤
           x (splitAxis w0 (locate xlo w0 x q.length).length)) :: locate xlo w0 x q.length
       rw [← ih]
       cases b
       · rw [decide_eq_false (not_le.mpr (lt_mid_of_mem_bookCell_false hw h))]
       · rw [decide_eq_true (mid_le_of_mem_bookCell_true h)])

/-- **The label names the book's cell.** For a point of the closed root box (positive widths), its depth-`|q|` label
is `q` exactly when it lies in the book's cell of `q` (from `mem_bookCell_locate` and `eq_locate`). -/
theorem locate_eq_iff (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (q : List Bool) :
    locate xlo w0 x q.length = q ↔ x ∈ bookCell xlo w0 q := by
  constructor
  · intro h
    have hm := mem_bookCell_locate hx q.length
    rw [h] at hm
    exact hm
  · intro h
    exact (eq_locate hw h).symm

end ProveDog.RegularPaving.Locate

#print axioms ProveDog.RegularPaving.Locate.length_locate
#print axioms ProveDog.RegularPaving.Locate.locate_drop
#print axioms ProveDog.RegularPaving.Locate.truncate_locate
#print axioms ProveDog.RegularPaving.Locate.box_fst_true_axis
#print axioms ProveDog.RegularPaving.Locate.box_fst_false_axis
#print axioms ProveDog.RegularPaving.Locate.box_fst_cons_ne
#print axioms ProveDog.RegularPaving.Locate.box_snd_cons_axis
#print axioms ProveDog.RegularPaving.Locate.box_snd_cons_ne
#print axioms ProveDog.RegularPaving.Locate.mem_closedBox_true
#print axioms ProveDog.RegularPaving.Locate.mem_closedBox_false
#print axioms ProveDog.RegularPaving.Locate.mem_closedBox_locate
#print axioms ProveDog.RegularPaving.Locate.locate_separates
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell_nil
#print axioms ProveDog.RegularPaving.Locate.box_upper_le
#print axioms ProveDog.RegularPaving.Locate.mid_lt_upper
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell_true
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell_false
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell_locate
#print axioms ProveDog.RegularPaving.Locate.mem_bookCell_of_cons
#print axioms ProveDog.RegularPaving.Locate.mid_le_of_mem_bookCell_true
#print axioms ProveDog.RegularPaving.Locate.lt_mid_of_mem_bookCell_false
#print axioms ProveDog.RegularPaving.Locate.eq_locate
#print axioms ProveDog.RegularPaving.Locate.locate_eq_iff
