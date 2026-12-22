/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Lem-MergeNoG (iv), the distributed merge without condition (G): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist (the distributed execution of the paper's own merge,
beside MergeNoG; the three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoGDist`)
and the proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist`). It holds no theorem.

Split from the v4.32 development's module at this home (which already declared in the namespace
`ProveDog.DecisionTheory.L1MDE.MergeNoGDist` and imported ProveDog's v4.32 development module `L1MDE.MergeNoG`). The
definitions are moved here verbatim, in source order, in the same namespace: the local walk's invariant without (G)
`WalkInvDN`, and a partition's local walk `localWalk`. No definition body uses a theorem of the module. The walk
`walkD` is MergeWalk's (`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk`), and the labels and count maps are
Labels' and CountMap's (`ProveDogDefs.ProveDog.RegularPaving.Labels`, `ProveDogDefs.ProveDog.RegularPaving.CountMap`);
their namespaces are opened in place of the v4.32 development's `L1MDE.MergeWalk`, `L1MDE.Labels` and
`L1MDE.CountMap`. No definition here uses MergeNoG or ThresholdPaving, so this layer neither imports them nor opens
their namespaces.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoGDist

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### The local walk `W(delta)` without (G) -/

/-- The local walk's invariant without (G): the current subtree holds at most `cap` points, or every remaining atom
lies strictly to its right. -/
structure WalkInvDN (δ cap : ℕ) (c : CountMap) (e : Option Label) (w : Label) (rest : List Label) : Prop where
  cap_w : mass c w ≤ cap ∨ ∀ y ∈ rest, IsStrictLeftOf w y
  pos_w : 0 < mass c w
  depth_w : δ ≤ w.length
  rest_right : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y
  rest_sorted : rest.Pairwise IsStrictLeftOf
  rest_pos : ∀ y ∈ rest, 0 < mass c y
  rest_depth : ∀ y ∈ rest, δ ≤ y.length
  last : ∀ e0, e = some e0 → IsStrictLeftOf e0 w

/-! ### Lem-MergeNoG (iv) -/

/-- A partition's local walk over its sorted stored labels; an empty partition emits nothing. -/
noncomputable def localWalk (δ cap : ℕ) (c : CountMap) : List Label → List Label
  | [] => []
  | x0 :: rest => walkD δ cap c none x0 rest

end ProveDog.DecisionTheory.L1MDE.MergeNoGDist
