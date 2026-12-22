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
public import ProveDog.ProveDog.RegularPaving.Locate
public import ProveDog.ProveDog.RegularPaving.Aspect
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
# The book's cells as measure-theoretic objects, and the integral of a histogram: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.CellIntegral. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`bookInterval`, `NonNested`, `hist`) live in the Defs layer, `ProveDogDefs.ProveDog.RegularPaving.CellIntegral`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.RegularPaving.CellIntegral`, which this module never imports. It imports the Defs layers
of CellIntegral, Locate, Aspect and Labels (Labels' for `AncOrSelf` and `truncate` only: no Labels theorem is cited),
the proof modules of Locate (for its frozen theorems `mem_bookCell`, `mem_bookCell_of_cons`, `eq_locate`,
`truncate_locate` and `locate_eq_iff`) and Aspect (for `box_snd`, `widths_pos`, `prod_widths` and `volume_closedBox`),
cited, never re-proved, and exactly the Statements' Mathlib files; no tactic file.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/RegularPaving/CellIntegral.lean` (namespace unchanged,
`ProveDog.RegularPaving.CellIntegral`). The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels` read as the
release's `ProveDog.RegularPaving.Labels`. Every hypothesis is the statement's own. Where a proof differs from the
source's:
- The definitions `bookInterval`, `NonNested` and `hist` moved to the Defs layer; the proofs cite them there.
- The `open` lines are the Statements' (they name definitions only), so the Locate and Aspect theorems the source
  opened by name are cited by their names relative to `ProveDog.RegularPaving` (`Locate.mem_bookCell`,
  `Locate.mem_bookCell_of_cons`, `Locate.eq_locate`, `Locate.truncate_locate`, `Locate.locate_eq_iff`;
  `Aspect.box_snd`, `Aspect.widths_pos`, `Aspect.prod_widths`, `Aspect.volume_closedBox`), which resolve inside this
  namespace to the same declarations.
- Two private helpers: `cellIntegral_not_mem_both_aux` holds the body of the source's `disjoint_bookCell` after its
  `rw [Set.disjoint_left]; intro x hx hx'`, pointwise (no point lies in both cells), with the order lemma `le_total` on
  `ℕ` read as `Nat.le_total`; `disjoint_bookCell` and `hist_eq_of_mem` use it. `cellIntegral_mul_div_aux`
  (`v * (c / (n * v)) = c / n` for `v ≠ 0`) holds `sum_density_eq_one`'s per-leaf `rw` step (kept first), with a
  second `rw` by `mul_comm` (twice), `div_div`, `mul_div_assoc'`, `mul_div_assoc`, `div_self` and `mul_one`.
- `volume_bookCell` splits the source's one `rw` chain into three typed `have`s (`ENNReal.toReal_ofReal` on each
  width, `ENNReal.toReal_prod`, and the closing `one_div_pow` / `one_div_mul_eq_div` step), so that each carries a
  `first`; the `apply ENNReal.toReal_ofReal` step is given its side condition as a `have` (`hnn`).
- `hist_eq_of_mem` states the side condition of `Finset.sum_eq_single_of_mem` (`h0`, by the source's
  `apply Set.indicator_of_notMem` step) and the leaf's value (`hv`) as `have`s before the rewrite.
- `sum_density_eq_one` states `∑ #(l) = n` in `ℝ` as a `have` (`hc`) and splits its closing `rw`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `measurableSet_bookInterval` (`measurableSet_Icc` against `IsClosed.measurableSet`; `measurableSet_Ico` against
  `measurableSet_Ici.inter measurableSet_Iio`); `volume_bookInterval` (`Real.volume_Icc` / `Real.volume_Ico` against
  `simp`); `measurableSet_bookCell` (`MeasurableSet.univ_pi` against `MeasurableSet.pi` with `Set.countable_univ`);
  `volume_bookCell_prod` (`volume_pi_pi` against `Measure.pi_pi`); `volume_bookCell_ne_top` (`ENNReal.prod_ne_top`
  against `ENNReal.prod_lt_top`); `volume_bookCell` (`ENNReal.toReal_ofReal` against `ENNReal.toReal_ofReal'` with
  `max_eq_left`; `ENNReal.toReal_prod` against `map_prod ENNReal.toRealHom`; `one_div_pow` with
  `one_div_mul_eq_div` against `one_div`, `inv_pow`, `div_eq_mul_inv` and `mul_comm`); `mem_bookCell_drop`
  (`List.drop_succ_cons` against the recursive call read up to definitional unfolding); `disjoint_bookCell`
  (`Set.disjoint_left` against `Disjoint` read directly); `measurable_hist` (`Finset.measurable_sum` against
  `Finset.measurable_fun_sum`, the lambda form after Mathlib's `fun_` renaming, and a `Finset.induction_on` proof by
  `Measurable.add`); `integrable_indicator_bookCell` (`IntegrableOn.integrable_indicator` against
  `integrable_indicator_iff`, and `integrableOn_const` against `integrableOn_const_iff`); `hist_eq_of_mem`
  (`Set.disjoint_left` against the helper; `Set.indicator_of_mem` with and without its function argument;
  `Finset.sum_eq_single_of_mem` against `Finset.sum_eq_single`); `hist_eq_zero` (`Set.indicator_of_notMem` with and
  without its function argument); `integral_hist` (`measureReal_def` against `rfl`, and `integral_indicator_const`
  against `integral_indicator` with `setIntegral_const`); `integral_hist_union` (`setIntegral_congr_fun` against
  `integral_congr_ae` with `ae_restrict_of_forall_mem`; `measureReal_def` against `rfl`); `biUnion_bookCell_eq_root`
  (`Set.mem_iUnion₂` against two `Set.mem_iUnion`); `sum_density_eq_one` (`Nat.cast_sum` against `exact_mod_cast`;
  `Finset.sum_div` against `div_eq_mul_inv` with `Finset.sum_mul` and `mul_inv_cancel₀`).
- The `#print axioms` lines follow `end`, one per Statements theorem, fully qualified.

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
theorem mem_bookInterval {a b c t : ℝ} : t ∈ bookInterval a b c ↔ a ≤ t ∧ t ≤ b ∧ (b ≠ c → t < b) := Iff.rfl

/-- At the upper end of the root box the book's interval is closed. -/
theorem bookInterval_eq_Icc {a b c : ℝ} (h : b = c) : bookInterval a b c = Set.Icc a b := by
  ext t
  constructor
  · intro ht
    obtain ⟨h1, h2, -⟩ := mem_bookInterval.1 ht
    exact Set.mem_Icc.2 ⟨h1, h2⟩
  · intro ht
    obtain ⟨h1, h2⟩ := Set.mem_Icc.1 ht
    exact mem_bookInterval.2 ⟨h1, h2, fun hne => absurd h hne⟩

/-- Below the upper end of the root box the book's interval is half-open. -/
theorem bookInterval_eq_Ico {a b c : ℝ} (h : b ≠ c) : bookInterval a b c = Set.Ico a b := by
  ext t
  constructor
  · intro ht
    obtain ⟨h1, -, h3⟩ := mem_bookInterval.1 ht
    exact Set.mem_Ico.2 ⟨h1, h3 h⟩
  · intro ht
    obtain ⟨h1, h2⟩ := Set.mem_Ico.1 ht
    exact mem_bookInterval.2 ⟨h1, le_of_lt h2, fun _ => h2⟩

/-- The book's interval is (Borel) measurable. -/
theorem measurableSet_bookInterval (a b c : ℝ) : MeasurableSet (bookInterval a b c) := by
  by_cases h : b = c
  · rw [bookInterval_eq_Icc h]
    first
    | exact measurableSet_Icc
    | exact isClosed_Icc.measurableSet
  · rw [bookInterval_eq_Ico h]
    first
    | exact measurableSet_Ico
    | exact (measurableSet_Ici.inter measurableSet_Iio : MeasurableSet (Set.Ici a ∩ Set.Iio b))

/-- The book's interval has length `b - a`, closed or half-open alike. -/
theorem volume_bookInterval (a b c : ℝ) : volume (bookInterval a b c) = ENNReal.ofReal (b - a) := by
  by_cases h : b = c
  · rw [bookInterval_eq_Icc h]
    first
    | exact Real.volume_Icc
    | (simp; done)
  · rw [bookInterval_eq_Ico h]
    first
    | exact Real.volume_Ico
    | (simp; done)

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-! ### Helpers (private to this proof module) -/

/-- No point lies in the book's cells of two labels neither of which is an ancestor-or-self of the other (positive
widths): the body of the source's `disjoint_bookCell`, pointwise. -/
private theorem cellIntegral_not_mem_both_aux (hw : ∀ i, 0 < w0 i) {q q' : List Bool} (h : ¬ AncOrSelf q q')
    (h' : ¬ AncOrSelf q' q) {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 q) (hx' : x ∈ bookCell xlo w0 q') : False := by
  have e : q = locate xlo w0 x q.length := Locate.eq_locate hw hx
  have e' : q' = locate xlo w0 x q'.length := Locate.eq_locate hw hx'
  rcases Nat.le_total q.length q'.length with hle | hle
  · refine h ⟨hle, ?_⟩
    calc truncate q.length q' = truncate q.length (locate xlo w0 x q'.length) := congrArg (truncate q.length) e'
      _ = locate xlo w0 x q.length := Locate.truncate_locate (xlo := xlo) (w0 := w0) x hle
      _ = q := e.symm
  · refine h' ⟨hle, ?_⟩
    calc truncate q'.length q = truncate q'.length (locate xlo w0 x q.length) := congrArg (truncate q'.length) e
      _ = locate xlo w0 x q'.length := Locate.truncate_locate (xlo := xlo) (w0 := w0) x hle
      _ = q' := e'.symm

/-- `v * (c / (n * v)) = c / n` for `v ≠ 0` (the source's per-leaf step of `sum_density_eq_one`). -/
private theorem cellIntegral_mul_div_aux {v c n : ℝ} (hv : v ≠ 0) : v * (c / (n * v)) = c / n := by
  first
  | (rw [← mul_div_assoc, mul_comm n v, mul_div_mul_left _ _ hv]; done)
  | (rw [mul_comm n v, ← div_div, mul_div_assoc', mul_div_assoc', mul_comm v c, mul_div_assoc, div_self hv,
       mul_one]
     done)

/-! ### (1), (2): the book's cell is measurable, of volume `V / 2^|q|` -/

/-- The book's cell of `q` is the product of the book's intervals of its box (sec-rp). -/
theorem bookCell_eq_pi (q : List Bool) : bookCell xlo w0 q =
    Set.pi Set.univ fun i =>
      bookInterval ((box xlo w0 q).1 i) ((box xlo w0 q).1 i + (box xlo w0 q).2 i) (xlo i + w0 i) := by
  ext x
  rw [Locate.mem_bookCell, Set.mem_univ_pi]
  constructor
  · rintro ⟨hc, hlt⟩ i
    simp only [closedBox, Set.mem_setOf_eq] at hc
    exact mem_bookInterval.2 ⟨(hc i).1, (hc i).2, hlt i⟩
  · intro h
    refine ⟨?_, fun i => (mem_bookInterval.1 (h i)).2.2⟩
    simp only [closedBox, Set.mem_setOf_eq]
    intro i
    exact ⟨(mem_bookInterval.1 (h i)).1, (mem_bookInterval.1 (h i)).2.1⟩

/-- **(1) The book's cell is measurable** (Borel, on `Fin d → ℝ`). -/
theorem measurableSet_bookCell (q : List Bool) : MeasurableSet (bookCell xlo w0 q) := by
  rw [bookCell_eq_pi]
  first
  | exact MeasurableSet.univ_pi fun i => measurableSet_bookInterval _ _ _
  | exact MeasurableSet.pi Set.countable_univ fun i _ => measurableSet_bookInterval _ _ _

/-- The volume of the book's cell of `q` is the product of its widths. -/
theorem volume_bookCell_prod (q : List Bool) :
    volume (bookCell xlo w0 q) = ∏ i, ENNReal.ofReal ((box xlo w0 q).2 i) := by
  rw [bookCell_eq_pi]
  first
  | (rw [MeasureTheory.volume_pi_pi]
     refine Finset.prod_congr rfl fun i _ => ?_
     rw [volume_bookInterval, add_sub_cancel_left])
  | (refine (MeasureTheory.Measure.pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _).trans
       (Finset.prod_congr rfl fun i _ => ?_)
     rw [volume_bookInterval, add_sub_cancel_left])

/-- The book's cell has finite volume. -/
theorem volume_bookCell_ne_top (q : List Bool) : volume (bookCell xlo w0 q) ≠ ⊤ := by
  rw [volume_bookCell_prod]
  first
  | exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  | exact (ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top).ne

/-- **(2) A cell of depth `|q|` has volume `V / 2^|q|`**, `V = ∏_i w0_i` the volume of the root box (the book: "A
node at depth `δ` has volume `vol(x_ρ)/2^δ`"; from Aspect's `prod_widths`). -/
theorem volume_bookCell (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (volume (bookCell xlo w0 q)).toReal = (∏ i, w0 i) / 2 ^ q.length := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (ENNReal.ofReal ((box xlo w0 q).2 i)).toReal = (box xlo w0 q).2 i := by
    intro i _
    have hnn : 0 ≤ (box xlo w0 q).2 i := by
      rw [Aspect.box_snd]
      exact (Aspect.widths_pos hw q.length i).le
    first
    | exact ENNReal.toReal_ofReal hnn
    | (rw [ENNReal.toReal_ofReal']
       exact max_eq_left hnn)
  have hp : (∏ i, ENNReal.ofReal ((box xlo w0 q).2 i)).toReal =
      ∏ i, (ENNReal.ofReal ((box xlo w0 q).2 i)).toReal := by
    first
    | (rw [ENNReal.toReal_prod]; done)
    | exact map_prod ENNReal.toRealHom _ _
  have hk : (1 / 2 : ℝ) ^ q.length * ∏ i, w0 i = (∏ i, w0 i) / 2 ^ q.length := by
    first
    | (rw [one_div_pow, one_div_mul_eq_div]; done)
    | (rw [one_div, inv_pow, div_eq_mul_inv]
       exact mul_comm _ _)
  rw [volume_bookCell_prod, hp, Finset.prod_congr rfl h, Aspect.box_snd, Aspect.prod_widths, hk]

/-- **(2), against the closed root box.** A cell of depth `|q|` has volume `vol(x_ρ) / 2^|q|`, `x_ρ` the closed root box
(Aspect's `volume_closedBox`). -/
theorem volume_bookCell_root (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    (volume (bookCell xlo w0 q)).toReal = (volume (closedBox xlo w0 [])).toReal / 2 ^ q.length := by
  have h0 : (volume (closedBox xlo w0 [])).toReal = ∏ i, w0 i := Aspect.volume_closedBox hw []
  rw [volume_bookCell hw q, h0]

/-- The book's cell has positive volume (positive widths). -/
theorem volume_bookCell_pos (hw : ∀ i, 0 < w0 i) (q : List Bool) : 0 < (volume (bookCell xlo w0 q)).toReal := by
  rw [volume_bookCell hw q]
  exact div_pos (Finset.prod_pos fun i _ => hw i) (pow_pos two_pos _)

/-! ### (3): nested labels have nested cells, non-nested labels disjoint cells -/

/-- The book's cell of `q` lies in the book's cell of each of its ancestors `q.drop j` (positive widths). -/
theorem mem_bookCell_drop (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) (j : ℕ) {x : Fin d → ℝ}, x ∈ bookCell xlo w0 q → x ∈ bookCell xlo w0 (q.drop j)
  | [], 0, _, hx => hx
  | [], _ + 1, _, hx => hx
  | _ :: _, 0, _, hx => hx
  | _ :: q, j + 1, _, hx => by
    first
    | (rw [List.drop_succ_cons]
       exact mem_bookCell_drop hw q j (Locate.mem_bookCell_of_cons hw hx))
    | exact mem_bookCell_drop hw q j (Locate.mem_bookCell_of_cons hw hx)

/-- **(3) Nested labels have nested cells.** If `q` is `q'` or an ancestor of it, the book's cell of `q'` lies in that
of `q` (positive widths). -/
theorem bookCell_subset (hw : ∀ i, 0 < w0 i) {q q' : List Bool} (h : AncOrSelf q q') :
    bookCell xlo w0 q' ⊆ bookCell xlo w0 q := by
  intro x hx
  have e : q'.drop (q'.length - q.length) = q := h.2
  have hd := mem_bookCell_drop hw q' (q'.length - q.length) hx
  rwa [e] at hd

/-- Every book cell lies in the root cell (positive widths). -/
theorem mem_bookCell_nil_of_mem (hw : ∀ i, 0 < w0 i) :
    ∀ (q : List Bool) {x : Fin d → ℝ}, x ∈ bookCell xlo w0 q → x ∈ bookCell xlo w0 []
  | [], _, hx => hx
  | _ :: q, _, hx => mem_bookCell_nil_of_mem hw q (Locate.mem_bookCell_of_cons hw hx)

/-- Every book cell lies in the closed root box `x_ρ` (positive widths). -/
theorem bookCell_subset_closedBox_nil (hw : ∀ i, 0 < w0 i) (q : List Bool) :
    bookCell xlo w0 q ⊆ closedBox xlo w0 [] := by
  intro x hx
  exact (Locate.mem_bookCell.1 (mem_bookCell_nil_of_mem hw q hx)).1

/-- **(3) Non-nested labels have disjoint cells** (positive widths). A point of both cells has label `q` at depth `|q|`
and `q'` at depth `|q'|` (Locate's `eq_locate`); truncating the deeper label to the shallower depth gives the shallower
one (`truncate_locate`), so one label would be an ancestor-or-self of the other. -/
theorem disjoint_bookCell (hw : ∀ i, 0 < w0 i) {q q' : List Bool} (h : ¬ AncOrSelf q q') (h' : ¬ AncOrSelf q' q) :
    Disjoint (bookCell xlo w0 q) (bookCell xlo w0 q') := by
  first
  | (rw [Set.disjoint_left]
     intro x hx hx'
     exact cellIntegral_not_mem_both_aux hw h h' hx hx')
  | exact fun S hS hS' y hy => (cellIntegral_not_mem_both_aux hw h h' (hS hy) (hS' hy)).elim

/-- A subset of a non-nested label set is non-nested. -/
theorem nonNested_mono {L A : Finset (List Bool)} (hL : NonNested L) (hA : A ⊆ L) : NonNested A := by
  intro l hl l' hl' hne
  exact hL l (hA hl) l' (hA hl') hne

/-- The cells of a non-nested label set (the leaves of a paving) are pairwise disjoint (positive widths). -/
theorem pairwise_disjoint_bookCell (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) :
    Set.Pairwise (↑L : Set (List Bool)) (Function.onFun Disjoint (bookCell xlo w0)) := by
  intro l hl l' hl' hne
  exact disjoint_bookCell hw (hL l (Finset.mem_coe.1 hl) l' (Finset.mem_coe.1 hl') hne)
    (hL l' (Finset.mem_coe.1 hl') l (Finset.mem_coe.1 hl) (Ne.symm hne))

/-! ### (4): the histogram, its values, measurability and integrability -/

/-- **(4) The histogram is measurable** (a finite sum of indicators of measurable cells). -/
theorem measurable_hist (L : Finset (List Bool)) (val : List Bool → ℝ) : Measurable (hist xlo w0 L val) := by
  have h : ∀ l ∈ L, Measurable ((bookCell xlo w0 l).indicator fun _ => val l) :=
    fun l _ => measurable_const.indicator (measurableSet_bookCell l)
  first
  | exact Finset.measurable_sum L h
  | exact Finset.measurable_fun_sum L h
  | (show Measurable fun x => ∑ l ∈ L, (bookCell xlo w0 l).indicator (fun _ => val l) x
     clear h
     refine Finset.induction_on L ?_ ?_
     · simp only [Finset.sum_empty]
       exact measurable_const
     · intro a s ha ih
       simp only [Finset.sum_insert ha]
       exact (measurable_const.indicator (measurableSet_bookCell a)).add ih)

/-- A constant on a book cell, `0` off it, is integrable (the cell has finite volume). -/
theorem integrable_indicator_bookCell (l : List Bool) (c : ℝ) :
    Integrable ((bookCell xlo w0 l).indicator fun _ => c) volume := by
  first
  | exact (integrableOn_const (volume_bookCell_ne_top l)).integrable_indicator (measurableSet_bookCell l)
  | exact (integrable_indicator_iff (measurableSet_bookCell l)).2 (integrableOn_const (volume_bookCell_ne_top l))
  | exact ((integrableOn_const_iff (C := c)).2
      (Or.inr (lt_top_iff_ne_top.2 (volume_bookCell_ne_top l)))).integrable_indicator (measurableSet_bookCell l)

/-- **(4) The histogram is integrable** (a finite sum of integrable indicators). -/
theorem integrable_hist (L : Finset (List Bool)) (val : List Bool → ℝ) : Integrable (hist xlo w0 L val) volume := by
  have h : ∀ l ∈ L, Integrable ((bookCell xlo w0 l).indicator fun _ => val l) volume :=
    fun l _ => integrable_indicator_bookCell l (val l)
  exact integrable_finsetSum L h

/-- **(4) The histogram takes the value of the leaf whose cell holds the point** (Dfn-MRP: `f(x) = val(u)` for
`x ∈ x_u`), for non-nested `L` (positive widths). -/
theorem hist_eq_of_mem (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {l : List Bool} (hl : l ∈ L) {x : Fin d → ℝ} (hx : x ∈ bookCell xlo w0 l) : hist xlo w0 L val x = val l := by
  unfold hist
  have h0 : ∀ l' ∈ L, l' ≠ l → (bookCell xlo w0 l').indicator (fun _ => val l') x = 0 := by
    intro l' hl' hne
    apply Set.indicator_of_notMem
    intro hx'
    first
    | exact Set.disjoint_left.1
        (disjoint_bookCell hw (hL l hl l' hl' (Ne.symm hne)) (hL l' hl' l hl hne)) hx hx'
    | exact cellIntegral_not_mem_both_aux hw (hL l hl l' hl' (Ne.symm hne)) (hL l' hl' l hl hne) hx hx'
  have hv : (bookCell xlo w0 l).indicator (fun _ => val l) x = val l := by
    first
    | exact Set.indicator_of_mem hx _
    | exact Set.indicator_of_mem hx
  first
  | (rw [Finset.sum_eq_single_of_mem l hl h0]
     exact hv)
  | exact (Finset.sum_eq_single l h0 fun h => absurd hl h).trans hv

/-- **(4) The histogram is `0` off the cells of its labels** (the book: "and `0` outside `x_ρ`"). -/
theorem hist_eq_zero {L : Finset (List Bool)} (val : List Bool → ℝ) {x : Fin d → ℝ}
    (hx : ∀ l ∈ L, x ∉ bookCell xlo w0 l) : hist xlo w0 L val x = 0 := by
  unfold hist
  first
  | exact Finset.sum_eq_zero fun l hl => Set.indicator_of_notMem (hx l hl) _
  | exact Finset.sum_eq_zero fun l hl => Set.indicator_of_notMem (hx l hl)

/-- **(4) The histogram read through point location.** For a point of the closed root box and non-nested `L`
(positive widths), if the leaf `l ∈ L` is above the point's depth-`D` label (`truncate |l| (locate x D) = l`), the
histogram takes the value `val l` (Locate's `truncate_locate` and `locate_eq_iff`: the label names the book's cell). -/
theorem hist_eq_of_locate (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {l : List Bool} (hl : l ∈ L) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) {D : ℕ} (hD : l.length ≤ D)
    (h : truncate l.length (locate xlo w0 x D) = l) : hist xlo w0 L val x = val l := by
  have e : locate xlo w0 x l.length = l := (Locate.truncate_locate (xlo := xlo) (w0 := w0) x hD).symm.trans h
  exact hist_eq_of_mem hw hL val hl ((Locate.locate_eq_iff hw hx l).1 e)

/-! ### (5), (6): the integral of a histogram -/

/-- **(5) The integral of a histogram is the sum of volume times value**, over all of `ℝ^d`, for any finite label set
(no hypothesis on `L`: linearity of the integral). -/
theorem integral_hist (L : Finset (List Bool)) (val : List Bool → ℝ) :
    ∫ x, hist xlo w0 L val x ∂volume = ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal * val l := by
  have hint : ∀ l ∈ L, Integrable ((bookCell xlo w0 l).indicator fun _ => val l) volume :=
    fun l _ => integrable_indicator_bookCell l (val l)
  calc ∫ x, hist xlo w0 L val x ∂volume
        = ∫ x, ∑ l ∈ L, (bookCell xlo w0 l).indicator (fun _ => val l) x ∂volume := rfl
    _ = ∑ l ∈ L, ∫ x, (bookCell xlo w0 l).indicator (fun _ => val l) x ∂volume := integral_finsetSum L hint
    _ = ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal * val l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        first
        | (rw [integral_indicator_const (val l) (measurableSet_bookCell l), smul_eq_mul, measureReal_def]; done)
        | (rw [integral_indicator_const (val l) (measurableSet_bookCell l), smul_eq_mul]
           all_goals rfl)
        | (rw [integral_indicator (measurableSet_bookCell l), setIntegral_const, smul_eq_mul]
           all_goals rfl)

/-- **(5) The integral of a histogram over a finite union of its cells.** For non-nested `L` (positive widths) and
`A ⊆ L`, the integral over the union of the cells of `A` is `∑_{l ∈ A} vol(bookCell l) val l`. -/
theorem integral_hist_union (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L) (val : List Bool → ℝ)
    {A : Finset (List Bool)} (hA : A ⊆ L) :
    ∫ x in ⋃ l ∈ A, bookCell xlo w0 l, hist xlo w0 L val x ∂volume =
      ∑ l ∈ A, (volume (bookCell xlo w0 l)).toReal * val l := by
  have hmeas : ∀ l ∈ A, MeasurableSet (bookCell xlo w0 l) := fun l _ => measurableSet_bookCell l
  have hdisj : Set.Pairwise (↑A : Set (List Bool)) (Function.onFun Disjoint (bookCell xlo w0)) :=
    pairwise_disjoint_bookCell hw (nonNested_mono hL hA)
  have hint : ∀ l ∈ A, IntegrableOn (hist xlo w0 L val) (bookCell xlo w0 l) volume :=
    fun l _ => (integrable_hist L val).integrableOn
  rw [integral_biUnion_finset A hmeas hdisj hint]
  refine Finset.sum_congr rfl fun l hl => ?_
  calc ∫ x in bookCell xlo w0 l, hist xlo w0 L val x ∂volume = ∫ _ in bookCell xlo w0 l, val l ∂volume := by
        first
        | exact setIntegral_congr_fun (measurableSet_bookCell l) fun x hx => hist_eq_of_mem hw hL val (hA hl) hx
        | exact integral_congr_ae (ae_restrict_of_forall_mem (measurableSet_bookCell l)
            fun x hx => hist_eq_of_mem hw hL val (hA hl) hx)
    _ = (volume (bookCell xlo w0 l)).toReal * val l := by
        first
        | (rw [setIntegral_const, smul_eq_mul, measureReal_def]; done)
        | (rw [setIntegral_const, smul_eq_mul]
           all_goals rfl)

/-- Cells that cover the closed root box make it up (positive widths): their union is `x_ρ`. -/
theorem biUnion_bookCell_eq_root (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)}
    (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    (⋃ l ∈ L, bookCell xlo w0 l) = closedBox xlo w0 [] := by
  ext x
  constructor
  · intro hx
    first
    | (obtain ⟨l, -, hxl⟩ := Set.mem_iUnion₂.1 hx
       exact bookCell_subset_closedBox_nil hw l hxl)
    | (obtain ⟨l, hl'⟩ := Set.mem_iUnion.1 hx
       obtain ⟨-, hxl⟩ := Set.mem_iUnion.1 hl'
       exact bookCell_subset_closedBox_nil hw l hxl)
  · intro hx
    obtain ⟨l, hl, hxl⟩ := hcov x hx
    first
    | exact Set.mem_iUnion₂.2 ⟨l, hl, hxl⟩
    | exact Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨hl, hxl⟩⟩

/-- **(5) The integral of a histogram over the closed root box.** For non-nested leaves `L` whose cells cover `x_ρ`
(positive widths), the integral over `x_ρ` is `∑_{l ∈ L} vol(bookCell l) val l`. -/
theorem integral_hist_root (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L)
    (val : List Bool → ℝ) (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    ∫ x in closedBox xlo w0 [], hist xlo w0 L val x ∂volume =
      ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal * val l := by
  rw [← biUnion_bookCell_eq_root hw hcov]
  exact integral_hist_union hw hL val (Finset.Subset.refl L)

/-- The book's density's sum: `∑_l vol(bookCell l) · #(l) / (n vol(bookCell l)) = 1` when the counts sum to `n > 0`
(positive widths, so every cell has positive volume). -/
theorem sum_density_eq_one (hw : ∀ i, 0 < w0 i) (L : Finset (List Bool)) (count : List Bool → ℕ) {n : ℕ}
    (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n) :
    ∑ l ∈ L, (volume (bookCell xlo w0 l)).toReal *
      ((count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) = 1 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : ∀ l ∈ L, (volume (bookCell xlo w0 l)).toReal *
      ((count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) = (count l : ℝ) / n := by
    intro l _
    have hv : (volume (bookCell xlo w0 l)).toReal ≠ 0 := (volume_bookCell_pos hw l).ne'
    exact cellIntegral_mul_div_aux hv
  have hc : (∑ l ∈ L, (count l : ℝ)) = n := by
    first
    | (rw [← Nat.cast_sum, hsum]; done)
    | exact_mod_cast hsum
  rw [Finset.sum_congr rfl h1]
  first
  | (rw [← Finset.sum_div, hc]
     exact div_self hpos.ne')
  | (simp only [div_eq_mul_inv]
     rw [← Finset.sum_mul, hc]
     exact mul_inv_cancel₀ hpos.ne')

/-- **(6) The book's histogram is a density: its integral over `ℝ^d` is `1`.** With `val l = #(l) / (n vol(x_l))`
(Dfn-MRP) and counts summing to `n > 0` (positive widths). -/
theorem integral_hist_eq_one (hw : ∀ i, 0 < w0 i) (L : Finset (List Bool)) (count : List Bool → ℕ) {n : ℕ}
    (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n) :
    ∫ x, hist xlo w0 L (fun l => (count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) x ∂volume = 1 := by
  rw [integral_hist]
  exact sum_density_eq_one hw L count hn hsum

/-- **(6) over the closed root box.** For non-nested leaves whose cells cover `x_ρ`, the book's histogram integrates to
`1` over `x_ρ` (positive widths, counts summing to `n > 0`). -/
theorem integral_hist_root_eq_one (hw : ∀ i, 0 < w0 i) {L : Finset (List Bool)} (hL : NonNested L)
    (count : List Bool → ℕ) {n : ℕ} (hn : 0 < n) (hsum : ∑ l ∈ L, count l = n)
    (hcov : ∀ x ∈ closedBox xlo w0 [], ∃ l ∈ L, x ∈ bookCell xlo w0 l) :
    ∫ x in closedBox xlo w0 [],
      hist xlo w0 L (fun l => (count l : ℝ) / ((n : ℝ) * (volume (bookCell xlo w0 l)).toReal)) x ∂volume = 1 := by
  rw [integral_hist_root hw hL _ hcov]
  exact sum_density_eq_one hw L count hn hsum

end ProveDog.RegularPaving.CellIntegral

#print axioms ProveDog.RegularPaving.CellIntegral.mem_bookInterval
#print axioms ProveDog.RegularPaving.CellIntegral.bookInterval_eq_Icc
#print axioms ProveDog.RegularPaving.CellIntegral.bookInterval_eq_Ico
#print axioms ProveDog.RegularPaving.CellIntegral.measurableSet_bookInterval
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookInterval
#print axioms ProveDog.RegularPaving.CellIntegral.bookCell_eq_pi
#print axioms ProveDog.RegularPaving.CellIntegral.measurableSet_bookCell
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookCell_prod
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookCell_ne_top
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookCell
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookCell_root
#print axioms ProveDog.RegularPaving.CellIntegral.volume_bookCell_pos
#print axioms ProveDog.RegularPaving.CellIntegral.mem_bookCell_drop
#print axioms ProveDog.RegularPaving.CellIntegral.bookCell_subset
#print axioms ProveDog.RegularPaving.CellIntegral.mem_bookCell_nil_of_mem
#print axioms ProveDog.RegularPaving.CellIntegral.bookCell_subset_closedBox_nil
#print axioms ProveDog.RegularPaving.CellIntegral.disjoint_bookCell
#print axioms ProveDog.RegularPaving.CellIntegral.nonNested_mono
#print axioms ProveDog.RegularPaving.CellIntegral.pairwise_disjoint_bookCell
#print axioms ProveDog.RegularPaving.CellIntegral.measurable_hist
#print axioms ProveDog.RegularPaving.CellIntegral.integrable_indicator_bookCell
#print axioms ProveDog.RegularPaving.CellIntegral.integrable_hist
#print axioms ProveDog.RegularPaving.CellIntegral.hist_eq_of_mem
#print axioms ProveDog.RegularPaving.CellIntegral.hist_eq_zero
#print axioms ProveDog.RegularPaving.CellIntegral.hist_eq_of_locate
#print axioms ProveDog.RegularPaving.CellIntegral.integral_hist
#print axioms ProveDog.RegularPaving.CellIntegral.integral_hist_union
#print axioms ProveDog.RegularPaving.CellIntegral.biUnion_bookCell_eq_root
#print axioms ProveDog.RegularPaving.CellIntegral.integral_hist_root
#print axioms ProveDog.RegularPaving.CellIntegral.sum_density_eq_one
#print axioms ProveDog.RegularPaving.CellIntegral.integral_hist_eq_one
#print axioms ProveDog.RegularPaving.CellIntegral.integral_hist_root_eq_one
