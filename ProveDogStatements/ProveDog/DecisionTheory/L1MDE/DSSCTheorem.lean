/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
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
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Defs.PartialOrder

/-!
# Thm-DSSC as written: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem (beside DSSC and DSSCConditions). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers (its own, and those of DSSCConditions, MergeNoG, PathRefine, Scan, DSSC, SparseUnion,
Canonical, ThresholdPaving, CountMap, Labels, Locate and Aspect) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's, so
that each statement elaborates with the same instances on both sides. The `section Points` with its `variable` line is
part of the statements of `points_in_cell` and `point_leaf`, and is kept.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem`, after the proofs. The statement
text is unchanged here. The names stay in `ProveDog.DecisionTheory.L1MDE.DSSCTheorem`. The namespaces opened move from
the v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving` and `L1MDE.DSSC` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving` and
`ProveDog.DecisionTheory.L1MDE.DSSC`. The selective opens move to the new namespaces of MergeNoG
(`ProveDog.DecisionTheory.L1MDE.MergeNoG`), Scan (`ProveDog.DecisionTheory.L1MDE.Scan`), SparseUnion
(`ProveDog.RegularPaving.SparseUnion`), Canonical (`ProveDog.RegularPaving.Canonical`, from `ProveDog.L1MDE.Canonical`)
and PathRefine (`ProveDog.DecisionTheory.L1MDE.PathRefine`, from `ProveDog.L1MDE.PathRefine`); those of DSSCConditions,
Aspect and Locate keep their namespaces. This layer sees Defs layers only, so each selective open names only the
definitions the statements use: MergeNoG's `outFinset` and `internalOf`; Scan's `Sorted`, `scanCount` and `before`;
SparseUnion's `InCl`; Canonical's `minimiseStack`; PathRefine's `PtPaving`, `States`, `Hist`, `rowsInt` and `kappa`;
DSSCConditions' `CondC` and `sortRecs`; Aspect's `closedBox`; Locate's `locate` and `bookCell`. The theorems the
source's opens also named, and the source's selective open of the v4.32 development module `L1MDE.MergeWalk`
(`exists_of_mass_pos`, and three label lemmas that are Labels' now), serve only the proofs and are opened in the proof
layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCTheorem

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.DSSC
open ProveDog.DecisionTheory.L1MDE.MergeNoG (outFinset internalOf)
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted scanCount before)
open ProveDog.RegularPaving.SparseUnion (InCl)
open ProveDog.RegularPaving.Canonical (minimiseStack)
open ProveDog.DecisionTheory.L1MDE.PathRefine (PtPaving States Hist rowsInt kappa)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (CondC sortRecs)
open ProveDog.RegularPaving.Aspect (closedBox)
open ProveDog.RegularPaving.Locate (locate bookCell)

variable {X ι : Type*}

/-! ### Elementary bounds -/

/-- An entry of a list of naturals is at most their sum (a partition's entry is at most the total). -/
theorem le_sum_map {α : Type*} (w : α → ℕ) : ∀ (l : List α) (a : α), a ∈ l → w a ≤ (l.map w).sum := by
  sorry

/-- A sum of `0`/`1` weights over a filtered list is at most the length of the list. -/
theorem sum_filter_le_length {α : Type*} (p : α → Bool) (w : α → ℕ) (hw : ∀ a, w a ≤ 1) :
    ∀ l : List α, ((l.filter p).map w).sum ≤ l.length := by
  sorry

/-- `N_{θ,ϑ} <= φn`: at most all the validation points. -/
theorem countA_le (pts : List X) (inBox : X → Bool) (lab : X → Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ ≤ pts.length := by
  sorry

/-! ### `s*` and `π*_D` -/

/-- A label of depth `D` lies at or below a leaf of a paving whose internal nodes have depth `< D`. -/
theorem below_leaf_of_depth {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    {v : Label} (hv : v.length = D) : ∃ l ∈ leavesOf S, AncOrSelf l v := by
  sorry

/-- The leaves of a paving whose internal nodes have depth `< D` have depth at most `D`. -/
theorem leaf_length_le {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    {l : Label} (hl : l ∈ leavesOf S) : l.length ≤ D := by
  sorry

/-- **`s*` and `π*_D`** (Thm-DSSC's last sentence; Lem-PathRefine's "such as `s*` or `π*_D`"). The truncated threshold
paving `s*_D` (`s*` under (G)) and the paving the merge walk returns (`π*_D`, Lem-MergeNoG) are ancestor-closed, and
each internal node has depth `< D` and holds more than `cap` points (MergeNoG's `lem_mergeNoG` (i)). -/
theorem sStar_piStar_setting {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label}
    (hSstar : S = internalSet cap c D ∨ ∃ (x0 : Label) (rest : List Label), (x0 :: rest).Pairwise IsStrictLeftOf ∧
      (∀ x ∈ x0 :: rest, 0 < mass c x) ∧ (∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) ∧
      S = internalOf (outFinset cap c x0 rest)) :
    AncClosed (· ∈ S) ∧ ∀ u ∈ S, InternalD D cap c u := by
  sorry

/-- **`s*` and `π*_D` in PathRefine's model.** A paving whose internal nodes have depth `< D` and hold more than
`cap >= 0` points, with training labels of depth `>= D` one in each stored depth-`D` cell, is a `PtPaving`: every
internal node holds a training point, and no training label is an internal node. -/
theorem ptPaving_of_mass {D cap : ℕ} {c : CountMap} {S : Finset Label} (hS : AncClosed (· ∈ S))
    (hint : ∀ u ∈ S, InternalD D cap c u) {trn : Finset Label} (htrnD : ∀ y ∈ trn, D ≤ y.length)
    (htrn : ∀ l ∈ c.support, ∃ y ∈ trn, AncOrSelf l y) : PtPaving S trn := by
  sorry

/-- **Thm-DSSC (iv), the entries.** Such a paving has at most `1 + D floor(n'/(cap+1))` leaves (ThresholdPaving's
`card_leafSet_le` argument: its internal nodes lie in `S_#` cut at `D`). -/
theorem card_leaves_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label} (hS : AncClosed (· ∈ S))
    (hint : ∀ u ∈ S, InternalD D cap c u) : (leavesOf S).card ≤ 1 + D * (total c / (cap + 1)) := by
  sorry

/-- "The leaf of `s*` containing it" exists for every depth-`D` label (the pushforward map of (iii) and (iv)). -/
theorem exists_toLeaf {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) :
    ∃ toLeaf : Label → Label, ∀ v : Label, v.length = D → toLeaf v ∈ leavesOf S ∧ AncOrSelf (toLeaf v) v := by
  sorry

/-- The scan's values: rows with pairwise distinct cells (sorted strictly left to right) are read by some `g`. -/
theorem exists_rowFun : ∀ F : List (Label × (ι → ℝ)), (F.map Prod.fst).Pairwise IsStrictLeftOf →
    ∃ g : ι → Label → ℝ, ∀ p ∈ F, ∀ k, g k p.1 = p.2 k := by
  sorry

/-! ### Thm-DSSC (i) and (N) -/

/-- **Lem-Scan, every partition.** Under (S) for each partition and (R), the total is the sum of the partitions'
counts `yCount` (Scan's `scanCount_eq_yCount`, partition by partition). -/
theorem roundTotal_eq {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (g : ι → Label → ℝ)
    {recs : List (Label × ℕ)} (hR : ∀ r ∈ recs, ∀ u ∈ cs, ¬ IsAncestorOf r.1 u) {parts : List (List (Label × ℕ))}
    (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1))) (θ ϑ : ι) :
    roundTotal cs g θ ϑ parts = (parts.map (yCount cs g θ ϑ)).sum := by
  sorry

/-- **Thm-DSSC (i).** In one round, under (C), (S), (R) and (E), the total for every ordered pair is `N_{θ,ϑ}`, the
number of validation points in `A_{θ,ϑ}`, whatever the number of partitions and the spread of the records: the scan's
entries (Lem-Scan, `scanCount_eq_yCount`) add up to the count over all records (`dssc_partition_invariant`), which
under (C) and (R) counts each point of the root box once at its label (`count_points`), and a point's label lies in a
row with `f_θ > f_ϑ` exactly when it lies in `A_{θ,ϑ}` (`inSet_rows`, `thm_dssc_i`: the skipping and MinimiseLeaves
keep every Yatracos set). -/
theorem total_eq_count_A [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f)
    {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf)
    {keep : Label → Bool} (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x))
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    {parts : List (List (Label × ℕ))} (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1)))
    (θ ϑ : ι) :
    roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts = countA pts inBox lab f θ ϑ := by
  sorry

/-- **Thm-DSSC (N).** When the total is `N_{θ,ϑ}`: every partition's entry is at most the total, the total is at most
`φn`, and with `φn < 2^63` every entry and the total are below `2^63` (the sum of nonnegative integers below `2^63`). -/
theorem total_le_phin {cs : List Label} {g : ι → Label → ℝ} {θ ϑ : ι} {parts : List (List (Label × ℕ))}
    {pts : List X} {inBox : X → Bool} {lab : X → Label} {f : ι → Label → ℝ}
    (htot : roundTotal cs g θ ϑ parts = countA pts inBox lab f θ ϑ) (hN : pts.length < 2 ^ 63) :
    (∀ p ∈ parts, scanCount cs g θ ϑ 0 p ≤ roundTotal cs g θ ϑ parts) ∧ roundTotal cs g θ ϑ parts ≤ pts.length ∧
      roundTotal cs g θ ϑ parts < 2 ^ 63 := by
  sorry

/-! ### Thm-DSSC (ii) -/

/-- **Thm-DSSC (ii), one fixed computation.** Any function `fl` of the count matrix (the driver's floating-point
operations, the refinement fixed) gives on the totals what it gives on the counts over all records (Lem-Scan per
partition, then DSSC's `dssc_deviation_invariant`), whatever the partitioning. -/
theorem fl_total_eq {β : Type*} {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (g : ι → Label → ℝ)
    {recs : List (Label × ℕ)} (hR : ∀ r ∈ recs, ∀ u ∈ cs, ¬ IsAncestorOf r.1 u) {parts : List (List (Label × ℕ))}
    (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1))) (fl : (ι → ι → ℕ) → β) :
    fl (fun θ ϑ => roundTotal cs g θ ϑ parts) = fl (fun θ ϑ => yCount cs g θ ϑ recs) := by
  sorry

/-- `Δ_τ` depends on the rows only through the cell sums and on the counts only through their values. -/
theorem delta_congr {V : ℝ} {n : ℕ} {F F' : List (Label × (ι → ℝ))} {Ncnt Ncnt' : ι → ι → ℕ}
    (prs : List (ι × ι)) (τ : ι) (h : ∀ θ ϑ, rowsInt V θ ϑ τ F = rowsInt V θ ϑ τ F' ∧ Ncnt θ ϑ = Ncnt' θ ϑ) :
    deltaTau V n F Ncnt prs τ = deltaTau V n F' Ncnt' prs τ := by
  sorry

/-- **Thm-DSSC (ii), in exact arithmetic.** For any counts, `Δ_τ` is unchanged by MinimiseLeaves and by the skipping
(PathRefine's `thm_dssc_ii`: the cell sums are). -/
theorem delta_skip_minimise [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {C : List Label} {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc)) (n : ℕ) (prs : List (ι × ι))
    (τ : ι) (Ncnt : ι → ι → ℕ) :
    deltaTau V n (roundRows f C keep) Ncnt prs τ =
        deltaTau V n ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ ∧
      deltaTau V n ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ =
        deltaTau V n (C.map fun u => (u, fun k => f k u)) Ncnt prs τ := by
  sorry

/-- **Thm-DSSC (ii).** Under (C), (S), (R), (E), the driver's `Δ_τ` (from the round's rows and the totals over `φn`)
is the score of `τ` over the Yatracos class of the states: the cell sums over all of `cl(N)` (nothing skipped or
merged, `thm_dssc_ii`) against `μ_{φn}(A_{θ,ϑ}) = N_{θ,ϑ}/φn`, the empirical measure of all validation points
(`total_eq_count_A`). -/
theorem delta_eq_score [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f)
    {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf)
    {keep : Label → Bool} (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x))
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    {parts : List (List (Label × ℕ))} (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1)))
    (prs : List (ι × ι)) (τ : ι) :
    deltaTau V pts.length (roundRows f C keep)
        (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) prs τ =
      deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ := by
  sorry

/-! ### Thm-DSSC (iv) -/

/-- `N_{θ,ϑ}` as the count over the depth-`D` records (one record `(lab x, 1)` per point of the root box). -/
theorem countA_eq (pts : List X) (inBox : X → Bool) (lab : X → Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ =
      (((pts.filter inBox).map fun x => (lab x, 1)).map fun r => if f ϑ r.1 < f θ r.1 then r.2 else 0).sum := by
  sorry

/-- PathRefine's `κ*` of the depth-`D` records is `kstar`. -/
theorem kappa_depth (pts : List X) (inBox : X → Bool) (lab : X → Label) (l : Label) :
    kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l := by
  sorry

/-- **Thm-DSSC (iv), `κ*` is the pushforward.** At every leaf `ℓ` of `S`, the count of the depth-`D` validation labels
in `ℓ`, and the count of their pushforward by "the leaf of `S` containing it", are both `κ*(ℓ)`, the number of
validation points in `ℓ`. -/
theorem kappa_pushforward {S : Finset Label} (hS : AncClosed (· ∈ S)) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (toLeaf : Label → Label)
    (htoLeaf : ∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x))
    {l : Label} (hl : l ∈ leavesOf S) :
    kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l ∧
      kappa ((pts.filter inBox).map fun x => (toLeaf (lab x), 1)) l = kstar pts inBox lab l := by
  sorry

/-- **Thm-DSSC (iv), the counts from the leaf counts.** `N_{θ,ϑ} = Σ {κ*(ℓ) : ℓ ∈ L(S), f_θ(ℓ) > f_ϑ(ℓ)}`
(PathRefine's `thm_dssc_iv` on the depth-`D` records). -/
theorem countA_eq_sum_kstar {S trn N : Finset Label} {T : ι → Finset Label} (hS : AncClosed (· ∈ S))
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x)) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ = ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kstar pts inBox lab l else 0 := by
  sorry

/-! ### Points of `R^d`: the book's cells -/

section Points

variable {d : ℕ} [NeZero d] {xlo w0 : Fin d → ℝ}

/-- **(C)'s "lies in `x_v`".** For a point of the closed root box (positive widths) labelled at depth `D` by Locate's
`locate`, `v` is at or above the label exactly when `|v| <= D` and the point lies in the book's cell of `v`. -/
theorem points_in_cell (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (D : ℕ) (v : Label) :
    AncOrSelf v (locate xlo w0 x D) ↔ v.length ≤ D ∧ x ∈ bookCell xlo w0 v := by
  sorry

/-- **"The leaf of `s*` containing it".** A point of the closed root box lies in the book's cell of exactly one leaf
of a paving whose internal nodes have depth `< D` (`s*` or `π*_D`), the leaf at or above its depth-`D` label. -/
theorem point_leaf (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) {S : Finset Label}
    (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) :
    ∃ l ∈ leavesOf S, AncOrSelf l (locate xlo w0 x D) ∧ x ∈ bookCell xlo w0 l ∧
      ∀ l' ∈ leavesOf S, x ∈ bookCell xlo w0 l' → l' = l := by
  sorry

end Points

/-! ### Thm-DSSC, as written -/

/-- **Thm-DSSC, as written** (Exactness of the distributed Yatracos-set count), for `s*` and for `π*_D` (`hSstar`).
In one round (the states `T` refined by `S`, histograms `f`, `C` listing `cl(N)`, the chain `θ_c ⊆ T k ⊆ θ_f`, the skip
`keep`, the rows after MinimiseLeaves with sorted cells `c_1 ≺ ... ≺ c_M` read by the scan as `g`), with the validation
points `pts` at their depth-`D` labels, assume (C) (`hCC`), (R) (`hR`) and (N) (`hN`, `φn = pts.length`); (S) and
(E) are the hypotheses on each partitioning `parts`. Then:
- (i) for every partitioning with (S) and (E), the total for each ordered pair is `N_{θ,ϑ}`, the number of validation
  points in `A_{θ,ϑ}` (so it does not depend on `q` or on the spread); every entry and the total are at most `φn` and
  below `2^63` (`total_eq_count_A`, `total_le_phin`);
- (ii) the driver's `Δ_τ` is the score of `τ` over the Yatracos class with `μ_{φn}` (`delta_eq_score`); in exact
  arithmetic it is unchanged by MinimiseLeaves and by the skipping (`delta_skip_minimise`); any fixed computation from
  the counts (floating point, the winner) gives the same result for every partitioning, one partition included
  (`fl_total_eq`);
- (iii) a record label at or below a leaf of `S` meets (R) for every family of states `S` refines, with or without
  skipping and MinimiseLeaves (`thm_dssc_iii_R`); one sort puts a partition whose distinct labels form an antichain in
  (S) (`sortRecs_sorted`); the depth-`D` labels and their pushforward to the leaves meet (C), lie at or below the
  leaves, and after one sort per partition meet (S) for every round (`thm_dssc_iii`); in the first round (`s*` and the
  root among the states, a nonempty training sample) `C = L(S)` and a skipped cell forces `S` to be the root paving
  (`thm_dssc_iii_first`); and the scan returns a record at the leaf of `S` above it (`scan_finds_leaf`);
- (iv) `N_{θ,ϑ} = Σ {κ*(ℓ) : ℓ ∈ L(S), f_θ(ℓ) > f_ϑ(ℓ)}` for every round (`thm_dssc_iv`, `countA_eq_sum_kstar`);
  `κ*` is the pushforward of the depth-`D` labels by the leaf map (`kappa_pushforward`), partition-invariant
  (`kappa_perm`), with at most `|L(S)| <= 1 + D floor(n'/(cap+1))` entries (`card_leaves_le`). -/
theorem thm_dssc_book [DecidableEq (ι → ℝ)] {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label}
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
    (hN : pts.length < 2 ^ 63) :
    -- (i)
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
    (leavesOf S).card ≤ 1 + D * (total c / (cap + 1)) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.DSSCTheorem
