/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Field

/-!
# The book's cells as measure-theoretic objects, and the integral of a histogram: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.CellIntegral. Of the three layers (definitions, statements, proofs), this
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only Defs layers (its own, for `bookInterval`, `NonNested` and `hist`; Locate's, for
`locate` and `bookCell`; Aspect's, for `box` and `closedBox`; Labels', for `AncOrSelf` and `truncate`) and Mathlib,
never a proof module, and it is never imported together with the proof module. It is its own Lake target, outside
`lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its
Mathlib imports are the proof module's (it has no tactic file).

Split from the module `ProveDog.ProveDog.RegularPaving.CellIntegral` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.CellIntegral`). Each statement here is the v4.32 statement, character for character; the
`variable` lines and the `open` lines are part of the statements and are kept. Two changes in the `open` lines, none
in a statement: Labels is opened at its new namespace, `ProveDog.RegularPaving.Labels` (the source opened the v4.32
development's `L1MDE.Labels`), and each selective `open` names only the definitions among the source's names
(`AncOrSelf`, `truncate`; `box`, `closedBox`; `locate`, `bookCell`), since the theorems the source also opened live in
the proof modules, which this layer never imports, and no statement names them. No theorem sits in the Defs layer, so
all 32 are here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.CellIntegral

open MeasureTheory
open ProveDog.RegularPaving.Labels (AncOrSelf truncate)
open ProveDog.RegularPaving.Aspect (box closedBox)
open ProveDog.RegularPaving.Locate (locate bookCell)

/-! ### The book's interval on one axis -/

/-- Membership in the book's interval, unfolded. -/
theorem mem_bookInterval {a b c t : ℝ} : t ∈ bookInterval a b c ↔ a ≤ t ∧ t ≤ b ∧ (b ≠ c → t < b) := by
  sorry

/-- At the upper end of the root box the book's interval is closed. -/
theorem bookInterval_eq_Icc {a b c : ℝ} (h : b = c) : bookInterval a b c = Set.Icc a b := by
  sorry

/-- Below the upper end of the root box the book's interval is half-open. -/
theorem bookInterval_eq_Ico {a b c : ℝ} (h : b ≠ c) : bookInterval a b c = Set.Ico a b := by
  sorry

/-- The book's interval is (Borel) measurable. -/
theorem measurableSet_bookInterval (a b c : ℝ) : MeasurableSet (bookInterval a b c) := by
  sorry

/-- The book's interval has length `b - a`, closed or half-open alike. -/
theorem volume_bookInterval (a b c : ℝ) : volume (bookInterval a b c) = ENNReal.ofReal (b - a) := by
  sorry

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-! ### (1), (2): the book's cell is measurable, of volume `V / 2^|q|` -/

/-- The book's cell of `q` is the product of the book's intervals of its box (sec-rp). -/
theorem bookCell_eq_pi (q : List Bool) : bookCell xlo w0 q =
    Set.pi Set.univ fun i =>
      bookInterval ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) (xlo i + w0 i) := by
  sorry

/-- **(1) The book's cell is measurable** (Borel, on `Fin d → ℝ`). -/
theorem measurableSet_bookCell (q : List Bool) : MeasurableSet (bookCell xlo w0 q) := by
  sorry

/-- The volume of the book's cell of `q` is the product of its widths. -/
theorem volume_bookCell_prod (q : List Bool) :
    volume (bookCell xlo w0 q) = ∏ i, ENNReal.ofReal ((box xlo w0 q).2 i) := by
  sorry

/-- The book's cell has finite volume. -/
theorem volume_bookCell_ne_top (q : List Bool) : volume (bookCell xlo w0 q) ≠ ⊤ := by
  sorry

/-- **(2) A cell of depth `|q|` has volume `V / 2^|q|`**, `V = ∏_i w0_i` the volume of the root box (the book: "A
node at depth `δ` has volume `vol(x_ρ)/2^δ`"; from Aspect's `prod_widths`). -/
theorem volume_bookCell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (volume (bookCell xlo w0 q)).toReal = (∏ i, w0 i) / 2 ^ q.length := by
  sorry

/-- **(2), against the closed root box.** A cell of depth `|q|` has volume `vol(x_ρ) / 2^|q|`, `x_ρ` the closed root box
(Aspect's `volume_closedBox`). -/
theorem volume_bookCell_root (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (volume (bookCell xlo w0 q)).toReal = (volume (closedBox xlo w0 [])).toReal / 2 ^ q.length := by
  sorry

/-- The book's cell has positive volume (positive widths). -/
theorem volume_bookCell_pos (hw : ∀ i, 0 < w0 i) (q : List Bool) : 0 < (volume (bookCell xlo w0 q)).toReal := by
  sorry

/-! ### (3): nested labels have nested cells, non-nested labels disjoint cells -/

/-- The book's cell of `q` lies in the book's cell of each of its ancestors `q.drop j` (positive widths). -/
theorem mem_bookCell_drop (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) (j : ℕ) {x : Fin d → ℝ}, x ∈ bookCell xlo w0 q → x ∈ bookCell xlo w0 (q.drop j) := by
  sorry

/-- **(3) Nested labels have nested cells.** If `q` is `q'` or an ancestor of it, the book's cell of `q'` lies in that
of `q` (positive widths). -/
theorem bookCell_subset (hw : ∀ i, 0 < w0 i) {q q' : List Bool} (h : AncOrSelf q q') :
    bookCell xlo w0 q' ⊆ bookCell xlo w0 q := by
  sorry

/-- Every book cell lies in the root cell (positive widths). -/
theorem mem_bookCell_nil_of_mem (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) {x : Fin d → ℝ}, x ∈ bookCell xlo w0 q → x ∈ bookCell xlo w0 [] := by
  sorry

/-- Every book cell lies in the closed root box `x_ρ` (positive widths). -/
theorem bookCell_subset_closedBox_nil (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    bookCell xlo w0 q ⊆ closedBox xlo w0 [] := by
  sorry

/-- **(3) Non-nested labels have disjoint cells** (positive widths). A point of both cells has label `q` at depth `|q|`
and `q'` at depth `|q'|` (Locate's `eq_locate`); truncating the deeper label to the shallower depth gives the shallower
one (`truncate_locate`), so one label would be an ancestor-or-self of the other. -/
theorem disjoint_bookCell (hw : ∀ i, 0 < w0 i) {q q' : List Bool} (h : ¬ AncOrSelf q q') (h' : ¬ AncOrSelf q' q) :
    Disjoint (bookCell xlo w0 q) (bookCell xlo w0 q') := by
  sorry

/-- A subset of a non-nested label set is non-nested. -/
theorem nonNested_mono {L A : Finset (List Bool)} (hL : NonNested L) (hA : A ⊆ L) : NonNested A := by
  sorry

/-- The cells of a non-nested label set (the leaves of a paving) are pairwise disjoint (positive widths). -/
theorem pairwise_disjoint_bookCell (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) :
    Set.Pairwise (↑L : Set (List Bool)) (Function.onFun Disjoint (bookCell xlo w0)) := by
  sorry

/-! ### (4): the histogram, its values, measurability and integrability -/

/-- **(4) The histogram is measurable** (a finite sum of indicators of measurable cells). -/
theorem measurable_hist (L : Finset (List Bool)) (val : List Bool → ℝ) : Measurable (hist xlo w0 L val) := by
  sorry

/-- A constant on a book cell, `0` off it, is integrable (the cell has finite volume). -/
theorem integrable_indicator_bookCell (l : List Bool) (c : ℝ) :
    Integrable ((bookCell xlo w0 l).indicator fun _ => c) volume := by
  sorry

/-- **(4) The histogram is integrable** (a finite sum of integrable indicators). -/
theorem integrable_hist (L : Finset (List Bool)) (val : List Bool → ℝ) : Integrable (hist xlo w0 L val) volume := by
  sorry

/-- **(4) The histogram takes the value of the leaf whose cell holds the point** (Dfn-MRP: `f(x) = val(u)` for
`x ∈ x_u`), for non-nested `L` (positive widths). -/
theorem hist_eq_of_mem (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {l : List Bool} (hl : l ∈ L) {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 l) : hist xlo w0 L val x = val l := by
  sorry

/-- **(4) The histogram is `0` off the cells of its labels** (the book: "and `0` outside `x_ρ`"). -/
theorem hist_eq_zero {L : Finset (List Bool)} (val : List Bool → ℝ) {x : Fin d → ℝ}
    (hx : ∀ l ∈ L, x ∉ bookCell xlo w0 l) : hist xlo w0 L val x = 0 := by
  sorry

/-- **(4) The histogram read through point location.** For a point of the closed root box and non-nested `L`
(positive widths), if the leaf `l ∈ L` is above the point's depth-`D` label (`truncate |l| (locate x D) = l`), the
histogram takes the value `val l` (Locate's `truncate_locate` and `locate_eq_iff`: the label names the book's cell). -/
theorem hist_eq_of_locate (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {l : List Bool} (hl : l ∈ L) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) {D : ℕ} (hD : l.length ≤ D)
    (h : truncate l.length (locate xlo w0 x D) = l) : hist xlo w0 L val x = val l := by
  sorry

/-! ### (5), (6): the integral of a histogram -/

/-- **(5) The integral of a histogram is the sum of volume times value**, over all of `ℝ^d`, for any finite label set
(no hypothesis on `L`: linearity of the integral). -/
theorem integral_hist (L : Finset (List Bool)) (val : List Bool → ℝ) :
    ∫ x, hist xlo w0 L val x ∂volume = ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal * val l := by
  sorry

/-- **(5) The integral of a histogram over a finite union of its cells.** For non-nested `L` (positive widths) and
`A ⊆ L`, the integral over the union of the cells of `A` is `∑_{l ∈ A} vol(bookCell l) val l`. -/
theorem integral_hist_union (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {A : Finset (List Bool)} (hA : A ⊆ L) :
    ∫ x in ⋃ l ∈ A, bookCell xlo w0 l, hist xlo w0 L val x ∂volume =
      ∑ l ∈ A, (volume (bookCell xlo w0 l)).toReal * val l := by
  sorry

/-- Cells that cover the closed root box make it up (positive widths): their union is `x_ρ`. -/
theorem biUnion_bookCell_eq_root (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)}
    (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    (⋃ l ∈ L, bookCell xlo w0 l) = closedBox xlo w0 [] := by
  sorry

/-- **(5) The integral of a histogram over the closed root box.** For non-nested leaves `L` whose cells cover `x_ρ`
(positive widths), the integral over `x_ρ` is `∑_{l ∈ L} vol(bookCell l) val l`. -/
theorem integral_hist_root (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L)
    (val : List Bool → ℝ) (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    ∫ x in closedBox xlo w0 [], hist xlo w0 L val x ∂volume =
      ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal * val l := by
  sorry

/-- The book's density's sum: `∑_l vol(bookCell l) · #(l) / (n vol(bookCell l)) = 1` when the counts sum to `n > 0`
(positive widths, so every cell has positive volume). -/
theorem sum_density_eq_one (hw : ∀ i, 0 < w0 i) (L : Finset (List Bool)) (count : List Bool → ℕ) {n : ℕ}
    (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n) :
    ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal *
      ((count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) = 1 := by
  sorry

/-- **(6) The book's histogram is a density: its integral over `ℝ^d` is `1`.** With `val l = #(l) / (n vol(x_l))`
(Dfn-MRP) and counts summing to `n > 0` (positive widths). -/
theorem integral_hist_eq_one (hw : ∀ i, 0 < w0 i) (L : Finset (List Bool)) (count : List Bool → ℕ) {n : ℕ}
    (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n) :
    ∫ x, hist xlo w0 L (fun l => (count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) x ∂volume = 1 := by
  sorry

/-- **(6) over the closed root box.** For non-nested leaves whose cells cover `x_ρ`, the book's histogram integrates to
`1` over `x_ρ` (positive widths, counts summing to `n > 0`). -/
theorem integral_hist_root_eq_one (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L)
    (count : List Bool → ℕ) {n : ℕ} (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n)
    (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    ∫ x in closedBox xlo w0 [],
      hist xlo w0 L (fun l => (count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) x ∂volume = 1 := by
  sorry

end ProveDog.RegularPaving.CellIntegral
