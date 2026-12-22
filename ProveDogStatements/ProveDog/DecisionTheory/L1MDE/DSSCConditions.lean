/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Defs.PartialOrder

/-!
# Thm-DSSC (iii), conditions (C) and (S) for the records: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions (beside DSSC and Scan). This is the `ProveDogStatements`
layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs
layers (its own, and those of PathRefine, Scan, DSSC, ThresholdPaving and Labels) and Mathlib, never a proof module, and
it is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof
module's, so that each statement elaborates with the same instances on both sides. The source's `noncomputable section`
with `open Classical` is kept as a plain `section` (a Statements module carries no modifier: the statements gate), so
`open Classical` stays scoped as in the source: the statements of `yCount_witness` and `count_points` decide `InSet`
classically, as DSSC's `yCount` does.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions`, after the proofs. The
statement text is unchanged here. The names stay in `ProveDog.DecisionTheory.L1MDE.DSSCConditions`. The namespaces
opened move from ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.ThresholdPaving`, `L1MDE.DSSC` and
`L1MDE.Scan` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.DSSC` and `ProveDog.DecisionTheory.L1MDE.Scan`; the selective open of PathRefine moves
from `ProveDog.L1MDE.PathRefine` to `ProveDog.DecisionTheory.L1MDE.PathRefine` and keeps only its definition
`OnLeaves` (this layer sees PathRefine's Defs layer, not its theorems `inSet_record` and `condR_of_onLeaves`, which only
the proofs use). The source's selective open of `ancOrSelf_trans` from ProveDog's v4.32 development module
`L1MDE.MergeWalk` is dropped: no statement uses it, and it is Labels' now.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCConditions

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.DecisionTheory.L1MDE.DSSC
  ProveDog.DecisionTheory.L1MDE.Scan
open ProveDog.DecisionTheory.L1MDE.PathRefine (OnLeaves)

section

open Classical

variable {X ι R : Type*}

/-! ### (S) after one sort per partition -/

/-- One sort is a permutation of the partition (Lean core's `List.mergeSort_perm`). -/
theorem sortRecs_perm (D : ℕ) (p : List (Label × ℕ)) : (sortRecs D p).Perm p := by
  sorry

/-- A list ordered by the block start, of depth at most `D`, whose distinct labels form an antichain, is in (S). -/
theorem sorted_of_key {D : ℕ} :
    ∀ l : List (Label × ℕ), (∀ r ∈ l, r.1.length ≤ D) → (∀ a ∈ l, ∀ b ∈ l, AncOrSelf a.1 b.1 → a.1 = b.1) →
      l.Pairwise (fun r s => decide (lo D r.1 ≤ lo D s.1) = true) → Sorted (l.map (·.1)) := by
  sorry

/-- **Thm-DSSC (iii), (S) after one sort.** A partition whose distinct labels form an antichain, all of depth at most
`D`, is in (S) once sorted: left-right order, repeated labels allowed (Scan's `Sorted`). -/
theorem sortRecs_sorted (D : ℕ) (p : List (Label × ℕ)) (hD : ∀ r ∈ p, r.1.length ≤ D)
    (hA : ∀ a ∈ p, ∀ b ∈ p, AncOrSelf a.1 b.1 → a.1 = b.1) : Sorted ((sortRecs D p).map (·.1)) := by
  sorry

/-- Sorting each partition keeps the flattened round a permutation of the unsorted one. -/
theorem flatten_sort_perm (D : ℕ) :
    ∀ ps : List (List (Label × ℕ)), (ps.map (sortRecs D)).flatten.Perm ps.flatten := by
  sorry

/-- **Thm-DSSC (iii), (S) after one sort per partition, in ThmExact's shape.** If each round's partitions hold the
records once each (ThmExact's `hperm`) and the records' distinct labels form an antichain of depth at most `D`, then
after one sort per partition they still do (`hperm`), and every partition is in (S) (`hS`). -/
theorem thm_dssc_iii_S (D : ℕ) (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs) (hD : ∀ r ∈ recs, r.1.length ≤ D)
    (hA : ∀ a ∈ recs, ∀ b ∈ recs, AncOrSelf a.1 b.1 → a.1 = b.1) :
    (∀ Θ, ((parts Θ).map (sortRecs D)).flatten.Perm recs) ∧
      ∀ Θ, ∀ p ∈ (parts Θ).map (sortRecs D), Sorted (p.map (·.1)) := by
  sorry

/-! ### (C) over the points -/

/-- The witness of one singleton record per point flattens back to the points (a helper for `condC_depth`). -/
theorem flatten_singletons (lab : X → Label) :
    ∀ ys : List X, ((ys.map fun x => (lab x, [x])).map Prod.snd).flatten = ys := by
  sorry

/-- **Thm-DSSC (iii), (C) for the depth-`D` labels** (Phase 2): one record `(lab x, 1)` per point of the root box. -/
theorem condC_depth (pts : List X) (inBox : X → Bool) (lab : X → Label) :
    CondC pts inBox lab ((pts.filter inBox).map fun x => (lab x, 1)) := by
  sorry

/-- **Thm-DSSC (iii), (C) is kept by any map that sends a label to an ancestor-or-self:** the record `(v, κ)` becomes
`(g v, κ)` and represents the same points. -/
theorem condC_map {pts : List X} {inBox : X → Bool} {lab : X → Label} {recs : List (Label × ℕ)}
    (hC : CondC pts inBox lab recs) (g : Label → Label) (hg : ∀ r ∈ recs, AncOrSelf (g r.1) r.1) :
    CondC pts inBox lab (recs.map fun r => (g r.1, r.2)) := by
  sorry

/-- **Thm-DSSC (iii), (C) for the pushforward to the leaves:** each point's record at the node `g (lab x)` at or above
its label, such as the leaf of `S` that contains it (the first round's records, returned before MinimiseLeaves). -/
theorem condC_leaves (pts : List X) (inBox : X → Bool) (lab : X → Label) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, AncOrSelf (g (lab x)) (lab x)) :
    CondC pts inBox lab ((pts.filter inBox).map fun x => (g (lab x), 1)) := by
  sorry

/-- A count of the points satisfying `P`, when `P` agrees with one proposition `Q` on the whole list: all of them or
none (a helper for `yCount_witness`). -/
theorem sum_ind (P : X → Prop) (Q : Prop) :
    ∀ l : List X, (∀ x ∈ l, P x ↔ Q) → (l.map fun x => if P x then (1 : ℕ) else 0).sum = if Q then l.length else 0 := by
  sorry

/-- Under (R) for the cells `cs`, the count `yCount` over a witness's records equals the count, over the points the
witness lists, of those whose label is in `InSet` (PathRefine's `inSet_record` for each record). -/
theorem yCount_witness (cs : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (lab : X → Label) :
    ∀ W : List (Label × List X), (∀ w ∈ W, ∀ c ∈ cs, ¬ IsAncestorOf w.1 c) →
      (∀ w ∈ W, ∀ x ∈ w.2, AncOrSelf w.1 (lab x)) →
      yCount cs f θ ϑ (W.map fun w => (w.1, w.2.length)) =
        (((W.map Prod.snd).flatten).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum := by
  sorry

/-- **Thm-DSSC (i)'s use of (C), with (R).** Under (C) and (R) (ThmExact's `hR` for the round's cells `cs`), the count
over the records (`yCount`, ThmExact's `seqCount`) is the number of validation points of the root box whose label lies
in `A_{θ,ϑ}` (`InSet`; PathRefine's `thm_dssc_i` identifies it with `f_ϑ < f_θ` there): each point is counted once. -/
theorem count_points {cs : List Label} (f : ι → Label → ℝ) (θ ϑ : ι) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} {recs : List (Label × ℕ)} (hC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) :
    yCount cs f θ ϑ recs = ((pts.filter inBox).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum := by
  sorry

/-! ### The records of Thm-DSSC (iii) -/

/-- The depth-`D` validation labels have depth `D` and their distinct labels form an antichain. -/
theorem depth_records {D : ℕ} {pts : List X} {inBox : X → Bool} {lab : X → Label}
    (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) :
    (∀ r ∈ (pts.filter inBox).map (fun x => (lab x, 1)), r.1.length ≤ D) ∧
      ∀ a ∈ (pts.filter inBox).map (fun x => (lab x, 1)), ∀ b ∈ (pts.filter inBox).map (fun x => (lab x, 1)),
        AncOrSelf a.1 b.1 → a.1 = b.1 := by
  sorry

/-- Their pushforward to the leaves of `S` has depth at most `D`, and distinct leaves are not nested. -/
theorem leaf_records {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, g (lab x) ∈ leavesOf S ∧ AncOrSelf (g (lab x)) (lab x)) :
    (∀ r ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)), r.1.length ≤ D) ∧
      ∀ a ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)),
        ∀ b ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)), AncOrSelf a.1 b.1 → a.1 = b.1 := by
  sorry

/-- **Thm-DSSC (iii), (C) and (S).** Let every depth-`D` validation label lie at or below a leaf `g (lab x)` of a paving
`S` (`s*`, or `π*_D` when (G) fails), and let the records be the depth-`D` labels or their pushforward to the leaves of
`S` (also the first round's records), spread over each round's partitions once each. Then (C) holds; every record
lies at or below a leaf of `S` (so (R) holds for every round, PathRefine's `thm_dssc_iii_R`); and after one sort per
partition, ThmExact's `hperm` and `hS` hold. -/
theorem thm_dssc_iii {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, g (lab x) ∈ leavesOf S ∧ AncOrSelf (g (lab x)) (lab x))
    {recs : List (Label × ℕ)} (hrecs : recs = (pts.filter inBox).map (fun x => (lab x, 1)) ∨
      recs = (pts.filter inBox).map (fun x => (g (lab x), 1)))
    (parts : R → List (List (Label × ℕ))) (hperm : ∀ Θ, (parts Θ).flatten.Perm recs) :
    CondC pts inBox lab recs ∧ (∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) ∧
      (∀ Θ, ((parts Θ).map (sortRecs D)).flatten.Perm recs) ∧
      ∀ Θ, ∀ p ∈ (parts Θ).map (sortRecs D), Sorted (p.map (·.1)) := by
  sorry

/-- **Thm-DSSC (iii), (R) in ThmExact's shape (cited).** Records at or below the leaves of `S` strictly contain no cell
of a round whose cells no leaf of `S` strictly contains: ThmExact's `hR`, by PathRefine's `condR_of_onLeaves`. Every
round's cells are such, with or without skipping and MinimiseLeaves (Lem-PathRefine (i), (iii): PathRefine's
`lem_pathRefine_i`, `lem_pathRefine_iii_keep`, composed in `thm_dssc_iii_R`). -/
theorem hR_of_records {S : Finset Label} {recs : List (Label × ℕ)}
    (hL : ∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) (cells : R → List Label)
    (hcells : ∀ Θ, ∀ c ∈ cells Θ, OnLeaves S c) : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x := by
  sorry

end

end ProveDog.DecisionTheory.L1MDE.DSSCConditions
