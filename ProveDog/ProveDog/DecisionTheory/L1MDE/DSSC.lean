/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Thm-DSSC (i), the distributed Yatracos-set count: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`InSet`, `yCount`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSC`, which this module never imports. It imports the Defs layers of
DSSC and Labels (for `Label` and `AncOrSelf`) and exactly the Mathlib files of the Statements layer (no tactic file:
every tactic used here is Lean core's). No theorem of Labels is cited, so Labels' proof module is not imported.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/DSSC.lean` (namespace
`IasCert.L1MDE.DSSC`), with `IasCert.L1MDE.Labels` read as the release's `ProveDog.RegularPaving.Labels`. Every
hypothesis is the statement's own. No private helpers. Where a proof differs from the source's:
- `#print axioms` lines follow `end`, with full names, one for every theorem; `yCount_nil` gains one (the source had
  none for it).
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own (`done` added after
  the source's `simp` and `rw` closings), in:
  `yCount_nil` (`simp` after `unfold`, against `rw [List.map_nil, List.sum_nil]`, then `rfl`);
  `yCount_append` (`rw [List.map_append, List.sum_append]` against `simp`, then an induction on `a` over
  `List.cons_append`, `List.map_cons` and `List.sum_cons`, closed by `omega` against `Nat.add_assoc`);
  `yCount_flatten` (the `[]` case: `simp [yCount_nil]` against `rw [List.flatten_nil, List.map_nil, List.sum_nil]`
  with `yCount_nil`, then `yCount_nil` up to unfolding; the `p :: ps` case: the source's `rw` chain through
  `List.flatten_cons`, `List.map_cons` and `List.sum_cons` against `simp` with `yCount_append` and the recursive call);
  `yCount_perm` (Mathlib's `List.Perm.sum_eq` of `List.Perm.map`, against an induction on `List.Perm` in the shape of
  CountMap's `countOf_perm`, the swap closed by `omega` against `Nat.add_left_comm`);
  `dssc_partition_invariant` (the source's `rw [← yCount_flatten, yCount_perm ...]` against the term
  `(yCount_flatten ...).symm.trans (yCount_perm ...)`);
  `dssc_deviation_invariant` (the source's `congr 1`, `funext`, `exact` against the term `congrArg dev (funext ...)`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSC

open ProveDog.RegularPaving.Labels

variable {ι : Type*}

/-- The count `yCount leaves f θ ϑ` of the empty list of records is `0`. -/
theorem yCount_nil (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) : yCount leaves f θ ϑ [] = 0 := by
  unfold yCount
  first
  | (simp; done)
  | (rw [List.map_nil, List.sum_nil]; done)
  | rfl

theorem yCount_append (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (a b : List (Label × ℕ)) :
    yCount leaves f θ ϑ (a ++ b) = yCount leaves f θ ϑ a + yCount leaves f θ ϑ b := by
  unfold yCount
  first
  | (rw [List.map_append, List.sum_append]; done)
  | (simp; done)
  | (induction a with
     | nil =>
       first
       | (simp; done)
       | rw [List.nil_append, List.map_nil, List.sum_nil, Nat.zero_add]
     | cons _x _t ih =>
       simp only [List.cons_append, List.map_cons, List.sum_cons]
       rw [ih]
       first
       | omega
       | exact (Nat.add_assoc _ _ _).symm)

/-- **Over partitions.** The count of the concatenated partitions is the sum of the partitions' counts. -/
theorem yCount_flatten (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    ∀ parts : List (List (Label × ℕ)),
      yCount leaves f θ ϑ parts.flatten = (parts.map (yCount leaves f θ ϑ)).sum
  | [] => by
    first
    | (simp [yCount_nil]; done)
    | (rw [List.flatten_nil, List.map_nil, List.sum_nil]
       exact yCount_nil leaves f θ ϑ)
    | exact yCount_nil leaves f θ ϑ
  | p :: ps => by
    first
    | (rw [List.flatten_cons, yCount_append, yCount_flatten leaves f θ ϑ ps, List.map_cons, List.sum_cons]; done)
    | (simp [yCount_append, yCount_flatten leaves f θ ϑ ps]; done)

/-- **Order does not matter.** -/
theorem yCount_perm (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) {a b : List (Label × ℕ)} (h : a.Perm b) :
    yCount leaves f θ ϑ a = yCount leaves f θ ϑ b := by
  unfold yCount
  first
  | exact (h.map _).sum_eq
  | (induction h with
     | nil => rfl
     | cons _x _ ih =>
       first
       | (simp only [List.map_cons, List.sum_cons, ih]; done)
       | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; done)
     | swap _x _y _l =>
       simp only [List.map_cons, List.sum_cons]
       first
       | omega
       | exact Nat.add_left_comm _ _ _
     | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- **Thm-DSSC (i).** However the records are spread over partitions (`parts`, whose concatenation is a reordering of
`recs`), the summed partition counts of every ordered pair equal the count over all records. -/
theorem dssc_partition_invariant (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι)
    (recs : List (Label × ℕ)) (parts : List (List (Label × ℕ))) (h : parts.flatten.Perm recs) :
    (parts.map (yCount leaves f θ ϑ)).sum = yCount leaves f θ ϑ recs := by
  first
  | (rw [← yCount_flatten, yCount_perm leaves f θ ϑ h]; done)
  | exact (yCount_flatten leaves f θ ϑ parts).symm.trans (yCount_perm leaves f θ ϑ h)

/-- **Thm-DSSC (ii), in exact arithmetic.** Any deviation computed from the counts (`dev` is a function of the count
map `N` and the validation size; Thm-Oracle's `Δ_τ` is one) is the same for every partitioning. -/
theorem dssc_deviation_invariant (leaves : List Label) (f : ι → Label → ℝ) (recs : List (Label × ℕ))
    (parts : List (List (Label × ℕ))) (h : parts.flatten.Perm recs) {β : Type*} (dev : (ι → ι → ℕ) → β) :
    dev (fun θ ϑ => (parts.map (yCount leaves f θ ϑ)).sum) = dev (fun θ ϑ => yCount leaves f θ ϑ recs) := by
  first
  | (congr 1
     funext θ ϑ
     exact dssc_partition_invariant leaves f θ ϑ recs parts h)
  | exact congrArg dev (funext fun θ => funext fun ϑ => dssc_partition_invariant leaves f θ ϑ recs parts h)

end ProveDog.DecisionTheory.L1MDE.DSSC

#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.yCount_nil
#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.yCount_append
#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.yCount_flatten
#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.yCount_perm
#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.dssc_partition_invariant
#print axioms ProveDog.DecisionTheory.L1MDE.DSSC.dssc_deviation_invariant
