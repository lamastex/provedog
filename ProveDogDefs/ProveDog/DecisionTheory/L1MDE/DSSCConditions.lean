/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Thm-DSSC (iii), conditions (C) and (S) for the records: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions (beside DSSC and Scan). This is the `ProveDogDefs`
layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCConditions`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions`). It holds no theorem.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions` (already at its home, in the
namespace `ProveDog.DecisionTheory.L1MDE.DSSCConditions`, which is unchanged). The definitions are moved here verbatim,
in source order: `sortRecs` (one sort of a partition's records: Lean core's `List.mergeSort` by the first depth-`D`
integer of a record's block, Labels' `lo D`) and `CondC` (condition (C), with its witness: each record listed with the
points it represents). No definition body uses a theorem of the module. As in the source they sit in a
`noncomputable section` under `open Classical`. The labels, `lo` and `AncOrSelf` are Labels'
(`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace `ProveDog.RegularPaving.Labels` is opened in place of
ProveDog's v4.32 development module `L1MDE.Labels`; no definition uses ThresholdPaving, DSSC, Scan or PathRefine, so
this layer neither imports nor opens them. It needs no Mathlib file beyond those of Labels' Defs layer:
`List.mergeSort`, `List.Perm`, `List.filter` and `List.flatten` are Lean core's.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCConditions

open ProveDog.RegularPaving.Labels

noncomputable section

open Classical

variable {X : Type*}

/-! ### (S) after one sort per partition -/

/-- One sort of a partition's records: Lean's merge sort, by the first depth-`D` integer of each record's block. -/
def sortRecs (D : ℕ) (p : List (Label × ℕ)) : List (Label × ℕ) :=
  p.mergeSort fun r s => decide (lo D r.1 ≤ lo D s.1)

/-! ### (C) over the points -/

/-- **(C)**, with its witness `W`: each record `(v, κ)` listed with the points it represents. Together they are a
permutation of the root box's points (each represented by exactly one record, a point outside the box by none), each
lies in `x_v` (`v` is at or above its depth-`D` label), and `κ` is their number. -/
def CondC (pts : List X) (inBox : X → Bool) (lab : X → Label) (recs : List (Label × ℕ)) : Prop :=
  ∃ W : List (Label × List X), W.map (fun w => (w.1, w.2.length)) = recs ∧
    (W.map Prod.snd).flatten.Perm (pts.filter inBox) ∧ ∀ w ∈ W, ∀ x ∈ w.2, AncOrSelf w.1 (lab x)

end

end ProveDog.DecisionTheory.L1MDE.DSSCConditions
