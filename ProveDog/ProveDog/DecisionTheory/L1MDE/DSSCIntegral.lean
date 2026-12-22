/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCIntegral
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDog.ProveDog.RegularPaving.CellIntegral
public import ProveDog.ProveDog.RegularPaving.Canonical
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Locate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Thm-DSSC (ii) with the Lebesgue integral: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral. Of the three layers (definitions, statements, proofs), this is the proof
layer. The definitions (`rowDev`, `stateHist`, `yatSet`, `rowSet`, `devTermLeb`, `deltaTauLeb`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCIntegral`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCIntegral`, which this module never imports. It imports the Defs
layers the Statements import (its own, and those of DSSCTheorem, DSSCConditions, MergeNoG, PathRefine, Scan,
CellIntegral, SparseUnion, Canonical, ThresholdPaving, CountMap, Labels, Locate and Aspect); the proof modules of
DSSCTheorem (ported in parallel; cited by its frozen Statements names `below_leaf_of_depth`, `leaf_length_le`,
`points_in_cell`, `sStar_piStar_setting`, `ptPaving_of_mass`, `delta_eq_score` and `thm_dssc_book`), PathRefine
(`cl_not_mem`, `onLeaves_cl`, `onLeaves_N`, `onLeaves_up`, `onLeaves_node`, `lem_pathRefine_iii_keep`, `minimise_sum`,
`thm_dssc_i`, `thm_dssc_ii`), CellIntegral (`hist_eq_of_mem`, `hist_eq_zero`, `integrable_hist`,
`measurableSet_bookCell`, `volume_bookCell`, `disjoint_bookCell`, `bookCell_subset_closedBox_nil`), Canonical
(`below_cases`, `anc_of_eq_cons`, `not_anc_both`), ThresholdPaving (`mem_leavesOf`, `exists_leafOf`, `leafOf_unique`),
Labels (`ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `ancOrSelf_comparable`, `strictLeft_not_nested`) and
Locate (`length_locate`), cited, never re-proved; and exactly the Statements' Mathlib files (no tactic file: every tactic
used here is Lean core's).

DEPARTURES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
- `f_τ` on `R^d` is the histogram of the state's leaves with PathRefine's label values `f τ` (the same function: the
  readings agree, `stateHist_locate`); the book's `vol` is Lebesgue measure, so the book's `V` is `vol(x_ρ) = ∏_i w0_i`,
  the hypothesis `hV` of `thm_dssc_full` (thm_dssc_book's `V` is arbitrary);
- `Δ_τ`'s maximum is over a list of pairs (`foldr max 0`), as in DSSCTheorem; floating point is not modelled here.
Not here: what DSSCTheorem leaves out ((E) as a statement about Spark, floating-point arithmetic, Prop-PointImage's
binary search, the aggregated `κ*` records, the code's TimSort, Lem-Scan's cost bound). The integral identity itself is
complete: no part of (ii)'s `∫_{A_{θ,ϑ}} f_τ` is left as a cell sum.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/ProveDog/DecisionTheory/L1MDE/DSSCIntegral.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.DSSCIntegral`, unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.MergeNoG`, `IasCert.L1MDE.Scan`, `IasCert.L1MDE.SparseUnion`,
`ProveDog.L1MDE.Canonical` and `ProveDog.L1MDE.PathRefine` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.MergeNoG`,
`ProveDog.DecisionTheory.L1MDE.Scan`, `ProveDog.RegularPaving.SparseUnion`, `ProveDog.RegularPaving.Canonical` and
`ProveDog.DecisionTheory.L1MDE.PathRefine`. The statements are unchanged and in the Statements layer's order. Every
hypothesis is the statement's own. Where a proof departs from the source's:
- The six definitions moved to the Defs layer and are not repeated (the source defined `rowDev` between
  `row_length_le` and `row_val`, and the other five before `mem_yatSet`).
- OPEN: this module keeps the Statements' exact `open` lines (they name definitions only) and ADDS five further `open`
  lines (not in the Statements) naming the proof-layer declarations the source's own `open` lines named: PathRefine's
  `OnLeaves`, `rowW` and the nine theorems above; DSSCTheorem's seven theorems above; Canonical's `SibEq` and its three
  theorems above; Locate's `length_locate`; CellIntegral's `hist` and its seven theorems above. The source's selective
  open of the v4.32 development module `IasCert.L1MDE.MergeWalk` (`ancOrSelf_trans`, `ancOrSelf_truncate`,
  `ancOrSelf_comparable`, `strictLeft_not_nested`) is gone: the four are Labels' now, reached through the Statements'
  open of `ProveDog.RegularPaving.Labels`.
- Three private helpers (prefix `dsscIntegral_`, suffix `_aux`), never in Defs: `dsscIntegral_ite_pos_aux` and
  `dsscIntegral_ite_neg_aux` stand for core's deprecated `if_pos` / `if_neg` (as ThmExact's and Depth's helpers do), in
  `row_val` (`hadd`'s three cases, `hzero`, `hone`, `hd`) and `integral_rowSet` (`hw'`, both cases);
  `dsscIntegral_map_congr_aux` re-proves core's `List.map_congr_left` by induction on the list (as Stream's
  `stream_map_congr_aux`), behind it in `deltaTauLeb_eq`.
- List facts: the source's `List.mem_cons_self ..` / `List.mem_cons_of_mem _` become the constructors
  `List.Mem.head _` / `List.Mem.tail _` (`sum_map_eq_zero`, `integral_rowSet`), as DSSCConditions' port does.
- Tactics outside the imports are replaced: `left` / `right` (`row_val`'s `hiff`, `integral_rowSet`'s `hrs`) by
  `refine Or.inl ?_` / `refine Or.inr ?_`, or the terms `Or.inl` / `Or.inr`.
- Order lemma: `le_of_lt` on `ℕ` (`row_length_le`) becomes `Nat.le_of_lt`.
- `row_val`: the closing `sub_eq_zero.mp` step is given its hypothesis as a `have` (`hz`).
- `integral_rowSet`: the two set equalities `hrs` read membership in the rows' union through `mem_rowSet.1` / `.2` (the
  source rewrote with `rw [mem_rowSet]`), and the forward and backward directions of the first one are stated as
  `have`s (`hfwd`, `hbwd`); the emptiness of the rows' union of `[]` is stated pointwise first (`hno`); the empty
  integral (`h0`), the pointwise disjointness (`hpt`), the union split (`hunion`) and the cell integral's two steps
  (`hc1`, `hc2`, the source's `calc`) are stated as `have`s before the source's `rw` chain.
- `deltaTauLeb_eq`: the per-pair terms and the two mapped lists are stated as `have`s (`hterm`, `hmap`) before the
  source's `unfold` and `congrArg` step.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `sum_row_unique` (`cases hp` on `p ∈ []` against `simp at hp`); `row_val` (`sub_eq_zero.mp` against
  `eq_of_sub_eq_zero`, against a `rw` by `sub_add_cancel` and `zero_add`); `cellVol_eq_volume` (`unfold cellVol` with
  `rw [volume_bookCell]` against `(volume_bookCell hw q).symm`); `integral_rowSet` (`Set.eq_empty_of_forall_notMem`
  against `Set.eq_empty_iff_forall_notMem` against `Set.ext`; `setIntegral_empty` against `Measure.restrict_empty` with
  `integral_zero_measure`, against `simp`; the nil cell sum's `rw [List.map_nil, List.sum_nil]` against `rfl`;
  `rw [Set.mem_union]` against the union's membership read by its definition; `Set.disjoint_left` with `rw` against
  `Set.disjoint_left.2`, against `Disjoint` read directly; `setIntegral_congr_fun` against `integral_congr_ae` with
  `ae_restrict_of_forall_mem`; `setIntegral_const` with `smul_eq_mul` and `measureReal_def` against `all_goals rfl`;
  `setIntegral_union` against `setIntegral_union₀` with `Disjoint.aedisjoint`, against `Measure.restrict_union` with
  `integral_add_measure`); `devTermLeb_eq` (`unfold` with `rw [h]` against `congrArg`); `deltaTauLeb_eq`
  (`List.map_congr_left` against `dsscIntegral_map_congr_aux`; `unfold` with `rw [hmap]` against `congrArg`).
- Every other proof step is the source's own, read against the release PathRefine, CellIntegral, Canonical,
  ThresholdPaving, Labels and Locate proof modules' confirmed signatures and DSSCTheorem's frozen Statements.
- The `#print axioms` lines follow `end`, one per Statements theorem, fully qualified, in the Statements' order.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCIntegral

open MeasureTheory
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.MergeNoG (outFinset internalOf)
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted scanCount before)
open ProveDog.RegularPaving.SparseUnion (InCl)
open ProveDog.RegularPaving.Canonical (minimiseStack)
open ProveDog.DecisionTheory.L1MDE.PathRefine (PtPaving States Hist cellVol rowsInt kappa)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (CondC sortRecs)
open ProveDog.DecisionTheory.L1MDE.DSSCTheorem (roundRows roundTotal countA kstar devTerm deltaTau)
open ProveDog.RegularPaving.Aspect (closedBox)
open ProveDog.RegularPaving.Locate (locate bookCell)
open ProveDog.RegularPaving.CellIntegral (NonNested)

open ProveDog.DecisionTheory.L1MDE.PathRefine (OnLeaves rowW cl_not_mem onLeaves_cl onLeaves_N onLeaves_up
  onLeaves_node lem_pathRefine_iii_keep minimise_sum thm_dssc_i thm_dssc_ii)
open ProveDog.DecisionTheory.L1MDE.DSSCTheorem (below_leaf_of_depth leaf_length_le points_in_cell
  sStar_piStar_setting ptPaving_of_mass delta_eq_score thm_dssc_book)
open ProveDog.RegularPaving.Canonical (SibEq below_cases anc_of_eq_cons not_anc_both)
open ProveDog.RegularPaving.Locate (length_locate)
open ProveDog.RegularPaving.CellIntegral (hist hist_eq_of_mem hist_eq_zero integrable_hist measurableSet_bookCell
  volume_bookCell disjoint_bookCell bookCell_subset_closedBox_nil)

variable {X ι : Type*}

/-! ### Helpers (private to this proof module) -/

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`, as ThmExact's and Depth's). -/
private theorem dsscIntegral_ite_pos_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`, as ThmExact's and Depth's). -/
private theorem dsscIntegral_ite_neg_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ic with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- Two maps that agree on a list map it alike (core's `List.map_congr_left`, re-proved as Stream's). -/
private theorem dsscIntegral_map_congr_aux {α β : Type*} {f g : α → β} :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    have h1 : f a = g a := h a (List.Mem.head l)
    have h2 : l.map f = l.map g := dsscIntegral_map_congr_aux l fun b hb => h b (List.Mem.tail a hb)
    show f a :: l.map f = g a :: l.map g
    rw [h1, h2]

/-! ### Sums over the rows -/

/-- A sum of real weights that vanish on a list is `0`. -/
theorem sum_map_eq_zero {α : Type*} (w : α → ℝ) : ∀ l : List α, (∀ a ∈ l, w a = 0) → (l.map w).sum = 0
  | [], _ => by rw [List.map_nil, List.sum_nil]
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a (List.Mem.head l),
      sum_map_eq_zero w l fun b hb => h b (List.Mem.tail a hb), add_zero]

/-- On rows with strictly sorted cells (pairwise disjoint cells), a weight that vanishes off the rows containing `v`
sums to its value at the one row containing `v`. -/
theorem sum_row_unique {β : Type*} (w : Label × β → ℝ) {v : Label} (hw : ∀ r, ¬ AncOrSelf r.1 v → w r = 0) :
    ∀ F : List (Label × β), (F.map Prod.fst).Pairwise IsStrictLeftOf → ∀ p ∈ F, AncOrSelf p.1 v →
      (F.map w).sum = w p
  | [], _, p, hp, _ => by
    first
    | cases hp
    | (simp at hp)
  | q :: F, h, p, hp, hpv => by
    rw [List.map_cons, List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    have hsep : ∀ r ∈ F, ¬ (AncOrSelf q.1 v ∧ AncOrSelf r.1 v) := by
      rintro r hr ⟨hq, hr'⟩
      have hlt := h.1 r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)
      rcases ancOrSelf_comparable hq hr' with h' | h'
      · exact (strictLeft_not_nested hlt).1 h'
      · exact (strictLeft_not_nested hlt).2 h'
    rcases List.mem_cons.1 hp with e | hp'
    · rw [e] at hpv
      rw [e, sum_map_eq_zero w F (fun r hr => hw r (fun hrv => hsep r hr ⟨hpv, hrv⟩)), add_zero]
    · rw [hw q (fun hqv => hsep p hp' ⟨hqv, hpv⟩), zero_add]
      exact sum_row_unique w hw F h.2 p hp' hpv

/-- The leaves of an ancestor-closed paving are non-nested (CellIntegral's `NonNested`). -/
theorem nonNested_leavesOf {R : Finset Label} (hR : AncClosed (· ∈ R)) : NonNested (leavesOf R) := by
  intro l hl l' hl' hne h
  exact hne (leafOf_unique hR ((mem_leavesOf hR).1 hl) ((mem_leavesOf hR).1 hl') h.2 (ancOrSelf_refl l').2)

/-! ### The round's rows: depth and values -/

/-- The rows' cells have depth at most `D` (each is a node of `S`, internal or a leaf: PathRefine's
`lem_pathRefine_iii_keep` and `onLeaves_node`). -/
theorem row_length_le [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label} (P : PtPaving S trn)
    (H : States S trn N T) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) (keep : Label → Bool)
    (f : ι → Label → ℝ) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) : ∀ p ∈ roundRows f C keep, p.1.length ≤ D := by
  intro p hp
  have hon : ∀ c ∈ C, OnLeaves S c := fun c hc => onLeaves_cl (fun n hn => onLeaves_N P.anc H hn) ((hC c).1 hc)
  have hpS : OnLeaves S p.1 := (lem_pathRefine_iii_keep hon keep (fun u k => f k u)).2 p hp
  rcases onLeaves_node P.anc hpS with h | h
  · exact Nat.le_of_lt (hint _ h)
  · exact leaf_length_le P.anc hint h

/-- **The rows carry the states' values.** At a label `v` below a leaf of `S` lying in the cell of a row `p` of the
round, `p.2 τ = f τ v`: MinimiseLeaves keeps the sum of `rowDev` over the rows (PathRefine's `minimise_sum`; a merge of
two siblings with equal vectors adds their terms, as in `inRows_minimise`), which is `0` over the kept cells of `cl(N)`
(each state is constant on such a cell, `cl_not_mem`) and is the one row term over the strictly sorted rows. -/
theorem row_val [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label} (P : PtPaving S trn)
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {C : List Label}
    (hC : ∀ u, u ∈ C ↔ InCl N u) {keep : Label → Bool}
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {v : Label}
    (hv : ∃ l ∈ leavesOf S, AncOrSelf l v) {p : Label × (ι → ℝ)} (hp : p ∈ roundRows f C keep)
    (hpv : AncOrSelf p.1 v) (τ : ι) : p.2 τ = f τ v := by
  obtain ⟨l, hl, hlv⟩ := hv
  have hrr : roundRows f C keep = minimiseStack ((C.filter keep).map fun u => (u, fun k => f k u)) := rfl
  rw [hrr] at hcs hp
  have hval : ∀ c, InCl N c → AncOrSelf c v → f τ c = f τ v := by
    intro c hc hcv
    obtain ⟨m, -, hm⟩ := exists_leafOf (H.anc τ) (cl_not_mem P H hc τ)
    have hmT := (mem_leavesOf (H.anc τ)).2 hm
    have hmc := ancOrSelf_truncate m c
    rw [hf τ _ hmT c hmc, hf τ _ hmT v (ancOrSelf_trans hmc hcv)]
  have hon : ∀ r ∈ (C.filter keep).map (fun u => (u, fun k => f k u)), OnLeaves S r.1 := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact onLeaves_cl (fun n hn => onLeaves_N P.anc H hn) ((hC c).1 (List.mem_filter.1 hc).1)
  have hadd : ∀ a b : Label × (ι → ℝ), SibEq a b → OnLeaves S a.1 → OnLeaves S b.1 →
      rowDev v τ (f τ v) (parent b.1, b.2) = rowDev v τ (f τ v) a + rowDev v τ (f τ v) b := by
    rintro a b ⟨ha1, hb1, hab⟩ ha _
    have hiff : AncOrSelf (parent b.1) v ↔ AncOrSelf a.1 v ∨ AncOrSelf b.1 v := by
      constructor
      · intro h
        rcases below_cases h with e | h0 | h1
        · -- `v` would be the merged node, and the leaf of `S` above it would strictly contain the row `a`
          exfalso
          have hlu : AncOrSelf l (parent b.1) := by
            rw [← e]
            exact hlv
          have e2 := ha l hl (ancOrSelf_trans hlu (anc_of_eq_cons ha1))
          have h3 := hlu.1
          rw [e2, ha1, List.length_cons] at h3
          omega
        · refine Or.inl ?_
          rw [ha1]
          exact h0
        · refine Or.inr ?_
          rw [hb1]
          exact h1
      · rintro (h | h)
        · exact ancOrSelf_trans (anc_of_eq_cons ha1) h
        · exact ancOrSelf_trans (anc_of_eq_cons hb1) h
    have hnot : ¬ (AncOrSelf a.1 v ∧ AncOrSelf b.1 v) := by
      rintro ⟨h0, h1⟩
      rw [ha1] at h0
      rw [hb1] at h1
      exact not_anc_both h0 h1
    show (if AncOrSelf (parent b.1) v then b.2 τ - f τ v else 0) =
      (if AncOrSelf a.1 v then a.2 τ - f τ v else 0) + (if AncOrSelf b.1 v then b.2 τ - f τ v else 0)
    rw [hab]
    by_cases h0 : AncOrSelf a.1 v
    · rw [dsscIntegral_ite_pos_aux (hiff.2 (Or.inl h0)), dsscIntegral_ite_pos_aux h0,
        dsscIntegral_ite_neg_aux (fun h1 => hnot ⟨h0, h1⟩), add_zero]
    · by_cases h1 : AncOrSelf b.1 v
      · rw [dsscIntegral_ite_pos_aux (hiff.2 (Or.inr h1)), dsscIntegral_ite_neg_aux h0,
          dsscIntegral_ite_pos_aux h1, zero_add]
      · rw [dsscIntegral_ite_neg_aux (fun h => (hiff.1 h).elim h0 h1), dsscIntegral_ite_neg_aux h0,
          dsscIntegral_ite_neg_aux h1, add_zero]
  have hsum := (minimise_sum (Q := OnLeaves S) (fun m c hc hmc => onLeaves_up hc hmc) (rowDev v τ (f τ v)) hadd
    ((C.filter keep).map fun u => (u, fun k => f k u)) hon).2
  have hzero : (((C.filter keep).map fun u => (u, fun k => f k u)).map (rowDev v τ (f τ v))).sum = 0 := by
    refine sum_map_eq_zero _ _ fun r hr => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    show (if AncOrSelf c v then f τ c - f τ v else 0) = 0
    by_cases hcv : AncOrSelf c v
    · rw [dsscIntegral_ite_pos_aux hcv, hval c ((hC c).1 (List.mem_filter.1 hc).1) hcv, sub_self]
    · exact dsscIntegral_ite_neg_aux hcv
  have hone : ((minimiseStack ((C.filter keep).map fun u => (u, fun k => f k u))).map (rowDev v τ (f τ v))).sum =
      rowDev v τ (f τ v) p :=
    sum_row_unique (v := v) (rowDev v τ (f τ v)) (fun r hr => dsscIntegral_ite_neg_aux hr) _ hcs p hp hpv
  have hd : rowDev v τ (f τ v) p = p.2 τ - f τ v := dsscIntegral_ite_pos_aux hpv
  have hz : p.2 τ - f τ v = 0 := hd.symm.trans (hone.symm.trans (hsum.trans hzero))
  first
  | exact sub_eq_zero.mp hz
  | exact eq_of_sub_eq_zero hz
  | (rw [← sub_add_cancel (p.2 τ) (f τ v), hz, zero_add])

/-! ### The states and their Yatracos sets on `R^d` -/

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-- Membership in `A_{θ,ϑ}`, unfolded. -/
theorem mem_yatSet {T : ι → Finset Label} {f : ι → Label → ℝ} {θ ϑ : ι} {x : Fin d → ℝ} :
    x ∈ yatSet xlo w0 T f θ ϑ ↔ stateHist xlo w0 T f ϑ x < stateHist xlo w0 T f θ x :=
  Iff.rfl

/-- Membership in the rows' union, unfolded. -/
theorem mem_rowSet {F : List (Label × (ι → ℝ))} {θ ϑ : ι} {x : Fin d → ℝ} :
    x ∈ rowSet xlo w0 F θ ϑ ↔ ∃ p ∈ F, p.2 ϑ < p.2 θ ∧ x ∈ bookCell xlo w0 p.1 :=
  Iff.rfl

/-- **The normalisation.** `cellVol V u = V / 2^|u|` with `V = ∏_i w0_i`, the volume of the root box, is the Lebesgue
volume of the book's cell of `u` (CellIntegral's `volume_bookCell`: a cell of depth `h` has volume
`2^{-h} vol(x_ρ)`). -/
theorem cellVol_eq_volume (hw : ∀ i, 0 < w0 i) (q : Label) :
    cellVol (∏ i, w0 i) q = (volume (bookCell xlo w0 q)).toReal := by
  first
  | (unfold cellVol
     rw [volume_bookCell hw q]
     done)
  | exact (volume_bookCell hw q).symm

/-- **The two readings of a state agree.** At a point of the closed root box, the state on `R^d` takes the value of its
depth-`D` label (`D` above the internal nodes of `S`): the leaf of `T k` above the label holds the point
(`points_in_cell`), and `Hist` gives the label that leaf's value. -/
theorem stateHist_locate (hw : ∀ i, 0 < w0 i) {S trn N : Finset Label} {T : ι → Finset Label}
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {D : ℕ}
    (hint : ∀ u ∈ S, u.length < D) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (k : ι) :
    stateHist xlo w0 T f k x = f k (locate xlo w0 x D) := by
  have hlen : (locate xlo w0 x D).length = D := length_locate x D
  have hvT : locate xlo w0 x D ∉ T k := fun h => by
    have h1 := hint _ (H.sub k h)
    omega
  obtain ⟨m, -, hm⟩ := exists_leafOf (H.anc k) hvT
  have hl : truncate m (locate xlo w0 x D) ∈ leavesOf (T k) := (mem_leavesOf (H.anc k)).2 hm
  have hlv : AncOrSelf (truncate m (locate xlo w0 x D)) (locate xlo w0 x D) := ancOrSelf_truncate m _
  have hxl : x ∈ bookCell xlo w0 (truncate m (locate xlo w0 x D)) := ((points_in_cell hw hx D _).1 hlv).2
  show hist xlo w0 (leavesOf (T k)) (f k) x = f k (locate xlo w0 x D)
  rw [hist_eq_of_mem hw (nonNested_leavesOf (H.anc k)) (f k) hl hxl, hf k _ hl _ hlv, hf k _ hl _ (ancOrSelf_refl _)]

/-- **Outside the root box every state is `0`** (every book cell lies in the closed root box). -/
theorem stateHist_eq_zero (hw : ∀ i, 0 < w0 i) (T : ι → Finset Label) (f : ι → Label → ℝ) {x : Fin d → ℝ}
    (hx : x ∉ closedBox xlo w0 []) (k : ι) : stateHist xlo w0 T f k x = 0 := by
  show hist xlo w0 (leavesOf (T k)) (f k) x = 0
  exact hist_eq_zero (f k) fun l _ hxl => hx (bookCell_subset_closedBox_nil hw l hxl)

/-- **`A_{θ,ϑ}` is the union of the cells of the rows with `f_θ > f_ϑ`** (Thm-DSSC's proof of (i), as sets of points
of `R^d`). Inside the closed root box: a point lies in `A_{θ,ϑ}` iff its depth-`D` label does (`stateHist_locate`), iff
it lies in a row with `f_θ > f_ϑ` (PathRefine's `thm_dssc_i`: the skipping and MinimiseLeaves keep every Yatracos set),
iff the point lies in that row's book cell (`points_in_cell`, the rows' depths `<= D`). Outside it, both sides are
empty (`stateHist_eq_zero`). -/
theorem yatSet_eq_rowSet [DecidableEq (ι → ℝ)] (hw : ∀ i, 0 < w0 i) {S trn N : Finset Label}
    {T : ι → Finset Label} (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist trn V T f) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc)) {D : ℕ}
    (hint : ∀ u ∈ S, u.length < D) (θ ϑ : ι) :
    yatSet xlo w0 T f θ ϑ = rowSet xlo w0 (roundRows f C keep) θ ϑ := by
  ext x
  by_cases hx : x ∈ closedBox xlo w0 []
  · have hv : ∃ l ∈ leavesOf S, AncOrSelf l (locate xlo w0 x D) :=
      below_leaf_of_depth P.anc hint (length_locate (xlo := xlo) (w0 := w0) x D)
    have hi := (thm_dssc_i P H hf hC hch hkeep hv θ ϑ).2.2
    have hdep := row_length_le P H hC keep f hint
    rw [mem_yatSet, mem_rowSet, stateHist_locate hw H hf hint hx ϑ, stateHist_locate hw H hf hint hx θ]
    constructor
    · intro hlt
      obtain ⟨p, hp, hpv, hlt'⟩ := hi.2 hlt
      exact ⟨p, hp, hlt', ((points_in_cell hw hx D p.1).1 hpv).2⟩
    · rintro ⟨p, hp, hlt, hxp⟩
      exact hi.1 ⟨p, hp, (points_in_cell hw hx D p.1).2 ⟨hdep p hp, hxp⟩, hlt⟩
  · rw [mem_yatSet, mem_rowSet, stateHist_eq_zero hw T f hx ϑ, stateHist_eq_zero hw T f hx θ]
    constructor
    · intro h
      exact absurd h (lt_irrefl 0)
    · rintro ⟨p, -, -, hxp⟩
      exact absurd (bookCell_subset_closedBox_nil hw p.1 hxp) hx

/-! ### The integral over the rows' cells -/

/-- **The integral over the rows' union is the cell sum.** For rows with strictly sorted cells (pairwise disjoint book
cells, positive widths) and an integrable `G` equal to each row's `τ` entry on its cell, the Lebesgue integral of `G`
over the union of the cells of the rows with `θ` entry above `ϑ` entry is `rowsInt (∏_i w0_i)` (additivity over disjoint
measurable cells, CellIntegral's `volume_bookCell`). -/
theorem integral_rowSet (hw : ∀ i, 0 < w0 i) {G : (Fin d → ℝ) → ℝ} (hG : Integrable G volume) (θ ϑ τ : ι) :
    ∀ F : List (Label × (ι → ℝ)), (F.map Prod.fst).Pairwise IsStrictLeftOf →
      (∀ p ∈ F, ∀ x ∈ bookCell xlo w0 p.1, G x = p.2 τ) →
      ∫ x in rowSet xlo w0 F θ ϑ, G x ∂volume = rowsInt (∏ i, w0 i) θ ϑ τ F
  | [], _, _ => by
    have hno : ∀ x, x ∉ rowSet xlo w0 ([] : List (Label × (ι → ℝ))) θ ϑ := fun x hx => by
      obtain ⟨p, hp, -⟩ := mem_rowSet.1 hx
      first
      | cases hp
      | (simp at hp)
    have e : rowSet xlo w0 ([] : List (Label × (ι → ℝ))) θ ϑ = ∅ := by
      first
      | exact Set.eq_empty_of_forall_notMem hno
      | exact Set.eq_empty_iff_forall_notMem.2 hno
      | exact Set.ext fun x => ⟨fun hx => absurd hx (hno x), fun hx => False.elim hx⟩
    have h0 : ∫ x in (∅ : Set (Fin d → ℝ)), G x ∂volume = 0 := by
      first
      | exact setIntegral_empty
      | (rw [Measure.restrict_empty, integral_zero_measure]; done)
      | (simp; done)
    rw [e, h0]
    unfold rowsInt
    first
    | (rw [List.map_nil, List.sum_nil]; done)
    | rfl
  | q :: F, h, hGF => by
    rw [List.map_cons, List.pairwise_cons] at h
    have hq_not : ∀ p ∈ F, Disjoint (bookCell xlo w0 q.1) (bookCell xlo w0 p.1) := by
      intro p hp
      have hlt := h.1 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      exact disjoint_bookCell hw (strictLeft_not_nested hlt).1 (strictLeft_not_nested hlt).2
    have ih : ∫ x in rowSet xlo w0 F θ ϑ, G x ∂volume = rowsInt (∏ i, w0 i) θ ϑ τ F :=
      integral_rowSet hw hG θ ϑ τ F h.2 fun p hp => hGF p (List.Mem.tail _ hp)
    by_cases hlt : q.2 ϑ < q.2 θ
    · have hfwd : ∀ x, x ∈ rowSet xlo w0 (q :: F) θ ϑ →
          x ∈ rowSet xlo w0 F θ ϑ ∨ x ∈ bookCell xlo w0 q.1 := by
        intro x hx
        obtain ⟨p, hp, hplt, hxp⟩ := mem_rowSet.1 hx
        rcases List.mem_cons.1 hp with e | hp'
        · refine Or.inr ?_
          rw [← e]
          exact hxp
        · exact Or.inl (mem_rowSet.2 ⟨p, hp', hplt, hxp⟩)
      have hbwd : ∀ x, x ∈ rowSet xlo w0 F θ ϑ ∨ x ∈ bookCell xlo w0 q.1 →
          x ∈ rowSet xlo w0 (q :: F) θ ϑ := by
        rintro x (hx | hxq)
        · obtain ⟨p, hp', hplt, hxp⟩ := mem_rowSet.1 hx
          exact mem_rowSet.2 ⟨p, List.Mem.tail _ hp', hplt, hxp⟩
        · exact mem_rowSet.2 ⟨q, List.Mem.head _, hlt, hxq⟩
      have hrs : rowSet xlo w0 (q :: F) θ ϑ = rowSet xlo w0 F θ ϑ ∪ bookCell xlo w0 q.1 := by
        ext x
        first
        | (rw [Set.mem_union]
           exact ⟨hfwd x, hbwd x⟩)
        | exact ⟨hfwd x, hbwd x⟩
        | exact Iff.intro (fun hx => hfwd x hx) (fun hx => hbwd x hx)
      have hpt : ∀ x, x ∈ rowSet xlo w0 F θ ϑ → x ∈ bookCell xlo w0 q.1 → False := by
        intro x hx hxq
        obtain ⟨p, hp, -, hxp⟩ := mem_rowSet.1 hx
        exact Set.disjoint_left.1 (hq_not p hp) hxq hxp
      have hdisj : Disjoint (rowSet xlo w0 F θ ϑ) (bookCell xlo w0 q.1) := by
        first
        | (rw [Set.disjoint_left]
           intro x hx hxq
           exact hpt x hx hxq)
        | exact Set.disjoint_left.2 fun x hx hxq => hpt x hx hxq
        | exact fun S hS hS' y hy => (hpt y (hS hy) (hS' hy)).elim
      have hunion : ∫ x in rowSet xlo w0 F θ ϑ ∪ bookCell xlo w0 q.1, G x ∂volume =
          ∫ x in rowSet xlo w0 F θ ϑ, G x ∂volume + ∫ x in bookCell xlo w0 q.1, G x ∂volume := by
        first
        | exact setIntegral_union hdisj (measurableSet_bookCell q.1) hG.integrableOn hG.integrableOn
        | exact setIntegral_union₀ hdisj.aedisjoint (measurableSet_bookCell q.1).nullMeasurableSet
            hG.integrableOn hG.integrableOn
        | (rw [Measure.restrict_union hdisj (measurableSet_bookCell q.1)]
           exact integral_add_measure hG.integrableOn hG.integrableOn)
      have hc1 : ∫ x in bookCell xlo w0 q.1, G x ∂volume = ∫ _ in bookCell xlo w0 q.1, q.2 τ ∂volume := by
        first
        | exact setIntegral_congr_fun (measurableSet_bookCell q.1) fun x hx => hGF q (List.Mem.head F) x hx
        | exact integral_congr_ae (ae_restrict_of_forall_mem (measurableSet_bookCell q.1)
            fun x hx => hGF q (List.Mem.head F) x hx)
      have hc2 : ∫ _ in bookCell xlo w0 q.1, q.2 τ ∂volume = (volume (bookCell xlo w0 q.1)).toReal * q.2 τ := by
        first
        | (rw [setIntegral_const, smul_eq_mul, measureReal_def]; done)
        | (rw [setIntegral_const, smul_eq_mul]
           all_goals rfl)
      have hcell : ∫ x in bookCell xlo w0 q.1, G x ∂volume = cellVol (∏ i, w0 i) q.1 * q.2 τ := by
        rw [hc1, hc2, cellVol_eq_volume (xlo := xlo) hw q.1]
      have hw' : rowW (∏ i, w0 i) θ ϑ τ q = cellVol (∏ i, w0 i) q.1 * q.2 τ := dsscIntegral_ite_pos_aux hlt
      rw [hrs, hunion, ih, hcell]
      unfold rowsInt
      rw [List.map_cons, List.sum_cons, hw']
      exact add_comm _ _
    · have hrs : rowSet xlo w0 (q :: F) θ ϑ = rowSet xlo w0 F θ ϑ := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, hplt, hxp⟩ := mem_rowSet.1 hx
          rcases List.mem_cons.1 hp with e | hp'
          · rw [e] at hplt
            exact absurd hplt hlt
          · exact mem_rowSet.2 ⟨p, hp', hplt, hxp⟩
        · intro hx
          obtain ⟨p, hp', hplt, hxp⟩ := mem_rowSet.1 hx
          exact mem_rowSet.2 ⟨p, List.Mem.tail _ hp', hplt, hxp⟩
      have hw' : rowW (∏ i, w0 i) θ ϑ τ q = 0 := dsscIntegral_ite_neg_aux hlt
      rw [hrs, ih]
      unfold rowsInt
      rw [List.map_cons, List.sum_cons, hw', zero_add]

/-- **Thm-DSSC (ii)'s integral, for any `V`.** In one round (DSSCTheorem's setting: the states refined by `S`, whose
internal nodes have depth `< D`; `C` listing `cl(N)`; the skip; the rows with strictly sorted cells), on the root box
with positive widths: `∫_{A_{θ,ϑ}} f_τ = Σ vol(c) f_τ(c)` over the round's rows with `f_θ > f_ϑ`, the volumes in
absolute units (`rowsInt` at `∏_i w0_i`). -/
theorem integral_eq_rowsInt_rows [DecidableEq (ι → ℝ)] (hw : ∀ i, 0 < w0 i) {S trn N : Finset Label}
    {T : ι → Finset Label} (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist trn V T f) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    (θ ϑ τ : ι) :
    ∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume =
      rowsInt (∏ i, w0 i) θ ϑ τ (roundRows f C keep) := by
  have hval : ∀ p ∈ roundRows f C keep, ∀ x ∈ bookCell xlo w0 p.1, stateHist xlo w0 T f τ x = p.2 τ := by
    intro p hp x hx
    have hxb : x ∈ closedBox xlo w0 [] := bookCell_subset_closedBox_nil hw p.1 hx
    have hv : ∃ l ∈ leavesOf S, AncOrSelf l (locate xlo w0 x D) :=
      below_leaf_of_depth P.anc hint (length_locate (xlo := xlo) (w0 := w0) x D)
    have hpv : AncOrSelf p.1 (locate xlo w0 x D) :=
      (points_in_cell hw hxb D p.1).2 ⟨row_length_le P H hC keep f hint p hp, hx⟩
    rw [stateHist_locate hw H hf hint hxb τ]
    exact (row_val P H hf hC hcs hv hp hpv τ).symm
  have hG : Integrable (stateHist xlo w0 T f τ) volume := integrable_hist (leavesOf (T τ)) (f τ)
  rw [yatSet_eq_rowSet hw P H hf hC hch hkeep hint θ ϑ]
  exact integral_rowSet hw hG θ ϑ τ (roundRows f C keep) hcs hval

/-- **Thm-DSSC (ii)'s integral** (the book's `∫_{A_{θ,ϑ}} f_τ = Σ_{l : f_θ(c_l) > f_ϑ(c_l)} vol(c_l) f_τ(c_l)`). With
`V` the volume of the root box (`hV`, so `cellVol V` is the Lebesgue volume of a cell), the Lebesgue integral of `f_τ`
over `A_{θ,ϑ}` is PathRefine's cell sum `rowsInt V` over the round's rows, over the kept cells, and over all of `cl(N)`
(PathRefine's `thm_dssc_ii`: the skipping and MinimiseLeaves keep the cell sum). -/
theorem integral_eq_rowsInt [DecidableEq (ι → ℝ)] (hw : ∀ i, 0 < w0 i) {S trn N : Finset Label}
    {T : ι → Finset Label} (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist trn V T f) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    (hV : V = ∏ i, w0 i) (θ ϑ τ : ι) :
    (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ (roundRows f C keep) ∧
    (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) =
      rowsInt V θ ϑ τ ((C.filter keep).map fun u => (u, fun k => f k u)) ∧
    (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) =
      rowsInt V θ ϑ τ (C.map fun u => (u, fun k => f k u)) := by
  have h0 := integral_eq_rowsInt_rows (xlo := xlo) hw P H hf hC hch hkeep hcs hint θ ϑ τ
  rw [← hV] at h0
  have h2 := thm_dssc_ii H hf hch hkeep θ ϑ τ
  exact ⟨h0, h0.trans h2.2, (h0.trans h2.2).trans h2.1⟩

/-! ### `Δ_τ` with the Lebesgue integral -/

/-- The driver's term with the Lebesgue integral is DSSCTheorem's term with the cell sum, when they agree. -/
theorem devTermLeb_eq {T : ι → Finset Label} {f : ι → Label → ℝ} {V : ℝ} {F : List (Label × (ι → ℝ))} (n : ℕ)
    (Ncnt : ι → ι → ℕ) (θ ϑ τ : ι)
    (h : (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ F) :
    devTermLeb xlo w0 T f n Ncnt θ ϑ τ = devTerm V n F Ncnt θ ϑ τ := by
  first
  | (unfold devTermLeb devTerm
     rw [h]
     done)
  | exact congrArg (fun t : ℝ => |t - (Ncnt θ ϑ : ℝ) / (n : ℝ)|) h

/-- `Δ_τ` with the Lebesgue integral is DSSCTheorem's `deltaTau`, when the integrals are the cell sums. -/
theorem deltaTauLeb_eq {T : ι → Finset Label} {f : ι → Label → ℝ} {V : ℝ} {F : List (Label × (ι → ℝ))} (n : ℕ)
    (Ncnt : ι → ι → ℕ) (prs : List (ι × ι)) (τ : ι)
    (h : ∀ θ ϑ : ι, (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ F) :
    deltaTauLeb xlo w0 T f n Ncnt prs τ = deltaTau V n F Ncnt prs τ := by
  have hterm : ∀ pr ∈ prs, devTermLeb xlo w0 T f n Ncnt pr.1 pr.2 τ = devTerm V n F Ncnt pr.1 pr.2 τ :=
    fun pr _ => devTermLeb_eq n Ncnt pr.1 pr.2 τ (h pr.1 pr.2)
  have hmap : (prs.map fun pr => devTermLeb xlo w0 T f n Ncnt pr.1 pr.2 τ) =
      prs.map fun pr => devTerm V n F Ncnt pr.1 pr.2 τ := by
    first
    | exact List.map_congr_left hterm
    | exact dsscIntegral_map_congr_aux prs hterm
  first
  | (unfold deltaTauLeb deltaTau
     rw [hmap]
     done)
  | exact congrArg (List.foldr max 0) hmap

/-! ### Thm-DSSC, with the Lebesgue integral -/

/-- **Thm-DSSC, as written, with (ii)'s Lebesgue integral** (Exactness of the distributed Yatracos-set count), for
`s*` and for `π*_D` (`hSstar`). Under thm_dssc_book's hypotheses, on the root box with positive widths `w0` whose volume
is `V` (`hV`): thm_dssc_book's conclusion, verbatim, and
- `A_{θ,ϑ} = {f_θ > f_ϑ} ⊆ R^d` is the union of the book's cells of the round's rows with `f_θ > f_ϑ`
  (`yatSet_eq_rowSet`);
- `∫_{A_{θ,ϑ}} f_τ` (Lebesgue) is the cell sum over the round's rows, the kept cells and `cl(N)`
  (`integral_eq_rowsInt`);
- each term `|∫_{A_{θ,ϑ}} f_τ - N/n|` and `Δ_τ` with the Lebesgue integral are DSSCTheorem's `devTerm` and `deltaTau`,
  for any counts (`devTermLeb_eq`, `deltaTauLeb_eq`);
- (ii): for every partitioning with (S) and (E), the driver's `Δ_τ` (cell sums over the round's rows, the totals over
  `φn`) is the score of `τ` over the Yatracos class, `max |∫_{A_{θ,ϑ}} f_τ - N_{θ,ϑ}/φn|` with the Lebesgue integral and
  `N_{θ,ϑ}` the number of validation points in `A_{θ,ϑ}` (DSSCTheorem's `delta_eq_score`, then `deltaTauLeb_eq`). -/
theorem thm_dssc_full [DecidableEq (ι → ℝ)] {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label}
    (hSstar : S = internalSet cap c D ∨ ∃ (x0 : Label) (rest : List Label), (x0 :: rest).Pairwise IsStrictLeftOf ∧
      (∀ x ∈ x0 :: rest, 0 < mass c x) ∧ (∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) ∧
      S = internalOf (outFinset cap c x0 rest))
    {trn : Finset Label} (htrnD : ∀ y ∈ trn, D ≤ y.length) (htrn : ∀ l ∈ c.support, ∃ y ∈ trn, AncOrSelf l y)
    {N : Finset Label} {T : ι → Finset Label} (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist trn V T f) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf)
    {pts : List X} {inBox : X → Bool} {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D)
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    (hN : pts.length < 2 ^ 63) (hw : ∀ i, 0 < w0 i) (hV : V = ∏ i, w0 i) :
    (-- (i)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ θ ϑ : ι, roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts = countA pts inBox lab f θ ϑ ∧
        (∀ p ∈ parts, scanCount ((roundRows f C keep).map Prod.fst) g θ ϑ 0 p ≤
          roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) ∧
        roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts ≤ pts.length ∧
        roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts < 2 ^ 63) ∧
    -- (ii)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ (prs : List (ι × ι)) (τ : ι),
        deltaTau V pts.length (roundRows f C keep)
            (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) prs τ =
          deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ) ∧
    (∀ (prs : List (ι × ι)) (τ : ι) (Ncnt : ι → ι → ℕ),
      deltaTau V pts.length (roundRows f C keep) Ncnt prs τ =
          deltaTau V pts.length ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ ∧
        deltaTau V pts.length ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ =
          deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) Ncnt prs τ) ∧
    (∀ parts parts' : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      parts'.flatten.Perm recs → (∀ p ∈ parts', Sorted (p.map (·.1))) → ∀ (β : Type) (fl : (ι → ι → ℕ) → β),
        fl (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) =
          fl (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts')) ∧
    -- (iii)
    (∀ v : Label, (∃ l ∈ leavesOf S, AncOrSelf l v) →
      ∀ (κ : Type) (T' : κ → Finset Label) (N' : Finset Label), States S trn N' T' →
        ∀ C' : List Label, (∀ u ∈ C', InCl N' u) →
          ∀ (keep' : Label → Bool) (A : Type) [DecidableEq A] (val : Label → A),
            (∀ i, ∀ u ∈ leavesOf (T' i), ¬ IsAncestorOf v u) ∧ (∀ u ∈ C'.filter keep', ¬ IsAncestorOf v u) ∧
              ∀ p ∈ minimiseStack ((C'.filter keep').map fun u => (u, val u)), ¬ IsAncestorOf v p.1) ∧
    (∀ p : List (Label × ℕ), (∀ r ∈ p, r.1.length ≤ D) → (∀ a ∈ p, ∀ b ∈ p, AncOrSelf a.1 b.1 → a.1 = b.1) →
      (sortRecs D p).Perm p ∧ Sorted ((sortRecs D p).map (·.1))) ∧
    (∀ toLeaf : Label → Label,
      (∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x)) →
      ∀ recs' : List (Label × ℕ), (recs' = (pts.filter inBox).map (fun x => (lab x, 1)) ∨
          recs' = (pts.filter inBox).map (fun x => (toLeaf (lab x), 1))) →
        ∀ (R : Type) (rparts : R → List (List (Label × ℕ))), (∀ Θ, (rparts Θ).flatten.Perm recs') →
          CondC pts inBox lab recs' ∧ (∀ r ∈ recs', ∃ l ∈ leavesOf S, AncOrSelf l r.1) ∧
            (∀ Θ, ((rparts Θ).map (sortRecs D)).flatten.Perm recs') ∧
            ∀ Θ, ∀ p ∈ (rparts Θ).map (sortRecs D), Sorted (p.map (·.1))) ∧
    (trn.Nonempty → (∃ i, T i = S) → (∃ j, T j = ∅) →
      (∀ u, u ∈ C ↔ u ∈ leavesOf S) ∧ ∀ u ∈ leavesOf S, u ∈ leavesOf (∅ : Finset Label) → u = [] ∧ S = ∅) ∧
    (∀ cs' : List Label, cs'.Pairwise IsStrictLeftOf → (∀ u, u ∈ cs' ↔ u ∈ leavesOf S) →
      ∀ v l : Label, l ∈ leavesOf S → AncOrSelf l v → ∃ h : before cs' v < cs'.length, cs'[before cs' v]'h = l) ∧
    -- (iv)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ θ ϑ : ι, roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts =
        ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kstar pts inBox lab l else 0) ∧
    (∀ toLeaf : Label → Label,
      (∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x)) →
      (∀ l ∈ leavesOf S, kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l ∧
        kappa ((pts.filter inBox).map fun x => (toLeaf (lab x), 1)) l = kstar pts inBox lab l) ∧
      ∀ r ∈ (pts.filter inBox).map (fun x => (toLeaf (lab x), 1)), r.1 ∈ leavesOf S) ∧
    (∀ (parts' : List (List (Label × ℕ))) (recs' : List (Label × ℕ)), parts'.flatten.Perm recs' →
      ∀ l, kappa parts'.flatten l = kappa recs' l) ∧
    (leavesOf S).card ≤ 1 + D * (total c / (cap + 1))) ∧
    -- (ii), with the Lebesgue integral (this module)
    ((∀ θ ϑ : ι, yatSet xlo w0 T f θ ϑ = rowSet xlo w0 (roundRows f C keep) θ ϑ) ∧
    (∀ θ ϑ τ : ι,
      (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ (roundRows f C keep) ∧
      (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) =
        rowsInt V θ ϑ τ ((C.filter keep).map fun u => (u, fun k => f k u)) ∧
      (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) =
        rowsInt V θ ϑ τ (C.map fun u => (u, fun k => f k u))) ∧
    (∀ (n : ℕ) (Ncnt : ι → ι → ℕ) (θ ϑ τ : ι),
      devTermLeb xlo w0 T f n Ncnt θ ϑ τ = devTerm V n (roundRows f C keep) Ncnt θ ϑ τ) ∧
    (∀ (n : ℕ) (Ncnt : ι → ι → ℕ) (prs : List (ι × ι)) (τ : ι),
      deltaTauLeb xlo w0 T f n Ncnt prs τ = deltaTau V n (roundRows f C keep) Ncnt prs τ) ∧
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ (prs : List (ι × ι)) (τ : ι),
        deltaTau V pts.length (roundRows f C keep)
            (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) prs τ =
          deltaTauLeb xlo w0 T f pts.length (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ)) := by
  obtain ⟨hS, hint⟩ := sStar_piStar_setting hc hSstar
  have P : PtPaving S trn := ptPaving_of_mass hS hint htrnD htrn
  have hint' : ∀ u ∈ S, u.length < D := fun u hu => (hint u hu).2
  have hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x) :=
    fun x hx' => below_leaf_of_depth hS hint' (hlab x hx')
  have hI := fun θ ϑ τ : ι => integral_eq_rowsInt (xlo := xlo) hw P H hf hC hch hkeep hcs hint' hV θ ϑ τ
  refine ⟨thm_dssc_book hc hSstar htrnD htrn H hf hC hch hkeep hg hcs hlab hCC hR hN,
    fun θ ϑ => yatSet_eq_rowSet hw P H hf hC hch hkeep hint' θ ϑ, hI, ?_, ?_, ?_⟩
  · intro n Ncnt θ ϑ τ
    exact devTermLeb_eq n Ncnt θ ϑ τ (hI θ ϑ τ).1
  · intro n Ncnt prs τ
    exact deltaTauLeb_eq n Ncnt prs τ fun θ ϑ => (hI θ ϑ τ).1
  · intro parts hE hSrt prs τ
    exact (delta_eq_score P H hf hC hch hkeep hg hcs hx hCC hR hE hSrt prs τ).trans
      (deltaTauLeb_eq pts.length (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ fun θ ϑ => (hI θ ϑ τ).2.2).symm

end ProveDog.DecisionTheory.L1MDE.DSSCIntegral

#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.sum_map_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.sum_row_unique
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.nonNested_leavesOf
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.row_length_le
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.row_val
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.mem_yatSet
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.mem_rowSet
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.cellVol_eq_volume
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.stateHist_locate
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.stateHist_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.yatSet_eq_rowSet
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.integral_rowSet
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.integral_eq_rowsInt_rows
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.integral_eq_rowsInt
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.devTermLeb_eq
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.deltaTauLeb_eq
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCIntegral.thm_dssc_full
