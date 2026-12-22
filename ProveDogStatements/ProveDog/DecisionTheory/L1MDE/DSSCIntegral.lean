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
# Thm-DSSC (ii) with the Lebesgue integral: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral (beside DSSCTheorem). This is the `ProveDogStatements`
layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs
layers (its own, and those of DSSCTheorem, DSSCConditions, MergeNoG, PathRefine, Scan, CellIntegral, SparseUnion,
Canonical, ThresholdPaving, CountMap, Labels, Locate and Aspect) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's (the
proof module imports no tactic file), so that each statement elaborates with the same instances on both sides. The
`variable` lines (`X`, `ι`; then `d` with `NeZero d`, and the root box's `xlo`, `w0`) are part of the statements and are
kept.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral`, after the proofs. The
statement text is unchanged here. The names stay in `ProveDog.DecisionTheory.L1MDE.DSSCIntegral`. The namespaces opened
move from the v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.ThresholdPaving`. The
selective opens move to the new namespaces of MergeNoG (`ProveDog.DecisionTheory.L1MDE.MergeNoG`), Scan
(`ProveDog.DecisionTheory.L1MDE.Scan`), SparseUnion (`ProveDog.RegularPaving.SparseUnion`), Canonical
(`ProveDog.RegularPaving.Canonical`, from `ProveDog.L1MDE.Canonical`) and PathRefine
(`ProveDog.DecisionTheory.L1MDE.PathRefine`, from `ProveDog.L1MDE.PathRefine`); those of DSSCConditions, DSSCTheorem,
Aspect, Locate and CellIntegral keep their namespaces. This layer sees Defs layers only, so each selective open names
only the definitions the statements use: MergeNoG's `outFinset` and `internalOf`; Scan's `Sorted`, `scanCount` and
`before`; SparseUnion's `InCl`; Canonical's `minimiseStack`; PathRefine's `PtPaving`, `States`, `Hist`, `cellVol`,
`rowsInt` and `kappa`; DSSCConditions' `CondC` and `sortRecs`; DSSCTheorem's `roundRows`, `roundTotal`, `countA`,
`kstar`, `devTerm` and `deltaTau`; Aspect's `closedBox`; Locate's `locate` and `bookCell`; CellIntegral's `NonNested`.
The theorems the source's opens also named, and the source's selective open of the v4.32 development module
`L1MDE.MergeWalk` (four label lemmas that are Labels' now), serve only the proofs and are opened in the proof layer.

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

variable {X ι : Type*}

/-! ### Sums over the rows -/

/-- A sum of real weights that vanish on a list is `0`. -/
theorem sum_map_eq_zero {α : Type*} (w : α → ℝ) : ∀ l : List α, (∀ a ∈ l, w a = 0) → (l.map w).sum = 0 := by
  sorry

/-- On rows with strictly sorted cells (pairwise disjoint cells), a weight that vanishes off the rows containing `v`
sums to its value at the one row containing `v`. -/
theorem sum_row_unique {β : Type*} (w : Label × β → ℝ) {v : Label} (hw : ∀ r, ¬ AncOrSelf r.1 v → w r = 0) :
    ∀ F : List (Label × β), (F.map Prod.fst).Pairwise IsStrictLeftOf → ∀ p ∈ F, AncOrSelf p.1 v →
      (F.map w).sum = w p := by
  sorry

/-- The leaves of an ancestor-closed paving are non-nested (CellIntegral's `NonNested`). -/
theorem nonNested_leavesOf {R : Finset Label} (hR : AncClosed (· ∈ R)) : NonNested (leavesOf R) := by
  sorry

/-! ### The round's rows: depth and values -/

/-- The rows' cells have depth at most `D` (each is a node of `S`, internal or a leaf: PathRefine's
`lem_pathRefine_iii_keep` and `onLeaves_node`). -/
theorem row_length_le [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label} (P : PtPaving S trn)
    (H : States S trn N T) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) (keep : Label → Bool)
    (f : ι → Label → ℝ) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) : ∀ p ∈ roundRows f C keep, p.1.length ≤ D := by
  sorry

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
  sorry

/-! ### The states and their Yatracos sets on `R^d` -/

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ}

/-- Membership in `A_{θ,ϑ}`, unfolded. -/
theorem mem_yatSet {T : ι → Finset Label} {f : ι → Label → ℝ} {θ ϑ : ι} {x : Fin d → ℝ} :
    x ∈ yatSet xlo w0 T f θ ϑ ↔ stateHist xlo w0 T f ϑ x < stateHist xlo w0 T f θ x := by
  sorry

/-- Membership in the rows' union, unfolded. -/
theorem mem_rowSet {F : List (Label × (ι → ℝ))} {θ ϑ : ι} {x : Fin d → ℝ} :
    x ∈ rowSet xlo w0 F θ ϑ ↔ ∃ p ∈ F, p.2 ϑ < p.2 θ ∧ x ∈ bookCell xlo w0 p.1 := by
  sorry

/-- **The normalisation.** `cellVol V u = V / 2^|u|` with `V = ∏_i w0_i`, the volume of the root box, is the Lebesgue
volume of the book's cell of `u` (CellIntegral's `volume_bookCell`: a cell of depth `h` has volume
`2^{-h} vol(x_ρ)`). -/
theorem cellVol_eq_volume (hw : ∀ i, 0 < w0 i) (q : Label) :
    cellVol (∏ i, w0 i) q = (volume (bookCell xlo w0 q)).toReal := by
  sorry

/-- **The two readings of a state agree.** At a point of the closed root box, the state on `R^d` takes the value of its
depth-`D` label (`D` above the internal nodes of `S`): the leaf of `T k` above the label holds the point
(`points_in_cell`), and `Hist` gives the label that leaf's value. -/
theorem stateHist_locate (hw : ∀ i, 0 < w0 i) {S trn N : Finset Label} {T : ι → Finset Label}
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {D : ℕ}
    (hint : ∀ u ∈ S, u.length < D) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (k : ι) :
    stateHist xlo w0 T f k x = f k (locate xlo w0 x D) := by
  sorry

/-- **Outside the root box every state is `0`** (every book cell lies in the closed root box). -/
theorem stateHist_eq_zero (hw : ∀ i, 0 < w0 i) (T : ι → Finset Label) (f : ι → Label → ℝ) {x : Fin d → ℝ}
    (hx : x ∉ closedBox xlo w0 []) (k : ι) : stateHist xlo w0 T f k x = 0 := by
  sorry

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
  sorry

/-! ### The integral over the rows' cells -/

/-- **The integral over the rows' union is the cell sum.** For rows with strictly sorted cells (pairwise disjoint book
cells, positive widths) and an integrable `G` equal to each row's `τ` entry on its cell, the Lebesgue integral of `G`
over the union of the cells of the rows with `θ` entry above `ϑ` entry is `rowsInt (∏_i w0_i)` (additivity over disjoint
measurable cells, CellIntegral's `volume_bookCell`). -/
theorem integral_rowSet (hw : ∀ i, 0 < w0 i) {G : (Fin d → ℝ) → ℝ} (hG : Integrable G volume) (θ ϑ τ : ι) :
    ∀ F : List (Label × (ι → ℝ)), (F.map Prod.fst).Pairwise IsStrictLeftOf →
      (∀ p ∈ F, ∀ x ∈ bookCell xlo w0 p.1, G x = p.2 τ) →
      ∫ x in rowSet xlo w0 F θ ϑ, G x ∂volume = rowsInt (∏ i, w0 i) θ ϑ τ F := by
  sorry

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
  sorry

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
  sorry

/-! ### `Δ_τ` with the Lebesgue integral -/

/-- The driver's term with the Lebesgue integral is DSSCTheorem's term with the cell sum, when they agree. -/
theorem devTermLeb_eq {T : ι → Finset Label} {f : ι → Label → ℝ} {V : ℝ} {F : List (Label × (ι → ℝ))} (n : ℕ)
    (Ncnt : ι → ι → ℕ) (θ ϑ τ : ι)
    (h : (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ F) :
    devTermLeb xlo w0 T f n Ncnt θ ϑ τ = devTerm V n F Ncnt θ ϑ τ := by
  sorry

/-- `Δ_τ` with the Lebesgue integral is DSSCTheorem's `deltaTau`, when the integrals are the cell sums. -/
theorem deltaTauLeb_eq {T : ι → Finset Label} {f : ι → Label → ℝ} {V : ℝ} {F : List (Label × (ι → ℝ))} (n : ℕ)
    (Ncnt : ι → ι → ℕ) (prs : List (ι × ι)) (τ : ι)
    (h : ∀ θ ϑ : ι, (∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) = rowsInt V θ ϑ τ F) :
    deltaTauLeb xlo w0 T f n Ncnt prs τ = deltaTau V n F Ncnt prs τ := by
  sorry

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
  sorry

end ProveDog.DecisionTheory.L1MDE.DSSCIntegral
