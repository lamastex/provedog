/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Filter

/-!
# Lem-MergeNoG, the merge walk without condition (G): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoG`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.MergeNoG`. The definitions are moved here verbatim, in source
order, into the namespace `ProveDog.DecisionTheory.L1MDE.MergeNoG`: the walk's invariant without (G) `WalkInvN`, the
output nodes `outFinset`, the internal nodes `internalOf`, and, for Lem-MergeNoG (iii), `OneCell`, `InternalStar` and
the finite set `starSet` of `I*`. No definition body uses a theorem of the module. The walk, the raising and the
emitted set are MergeWalk's (`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk`), the internal-node set
`internalSet` is ThresholdPaving's, and the labels and count maps are Labels' and CountMap's; their namespaces are
opened in place of the v4.32 development's `L1MDE.MergeWalk`, `L1MDE.ThresholdPaving`, `L1MDE.Labels` and
`L1MDE.CountMap`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoG

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### The walk without (G) -/

/-- The walk's invariant without (G): the current subtree holds at most `cap` points, or every remaining atom lies
strictly to its right (so the walk will emit it unchanged). The remaining atoms need not be within `cap`. -/
structure WalkInvN (cap : ℕ) (c : CountMap) (e : Option Label) (w : Label) (rest : List Label) : Prop where
  cap_w : mass c w ≤ cap ∨ ∀ y ∈ rest, IsStrictLeftOf w y
  pos_w : 0 < mass c w
  rest_right : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y
  rest_sorted : rest.Pairwise IsStrictLeftOf
  rest_pos : ∀ y ∈ rest, 0 < mass c y
  last : ∀ e0, e = some e0 → IsStrictLeftOf e0 w ∧ Heavy cap c e0 w

/-! ### The paving returned by the walk -/

/-- The output nodes of the merge, as a finite set: the emitted subtrees, raised. -/
noncomputable def outFinset (cap : ℕ) (c : CountMap) (x0 : Label) (rest : List Label) : Finset Label :=
  ((walk cap c none x0 rest).map (raise (emitted cap c x0 rest))).toFinset

/-- The internal nodes of the paving: the proper ancestors of the output nodes. -/
noncomputable def internalOf (out : Finset Label) : Finset Label :=
  out.biUnion fun r => (Finset.range r.length).image fun k => truncate k r

/-! ### The paving `π*_D` (Lem-MergeNoG (iii)) -/

/-- The points of `u` all lie in one stored cell (one depth-`D` cell, for a count map at depth `D`). -/
def OneCell (c : CountMap) (u : Label) : Prop := ∃ l0, ∀ l ∈ c.support, AncOrSelf u l → l = l0

/-- `I*`: shallower than `D`, more than `cap` points, and the points not all in one depth-`D` cell. -/
def InternalStar (D cap : ℕ) (c : CountMap) (u : Label) : Prop :=
  u.length < D ∧ cap < mass c u ∧ ¬ OneCell c u

/-- `I*` as a finite set: the internal nodes of `π*_D`. -/
noncomputable def starSet (D cap : ℕ) (c : CountMap) : Finset Label := by
  classical
  exact (internalSet cap c D).filter fun u => ¬ OneCell c u

end ProveDog.DecisionTheory.L1MDE.MergeNoG
