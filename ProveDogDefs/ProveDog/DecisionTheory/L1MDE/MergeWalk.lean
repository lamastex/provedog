/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations

/-!
# Lem-Merge, the merge walk and the raising: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk, minus its generic label lemmas (the three layers:
definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both
the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeWalk`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.MergeWalk`. The definitions are moved here verbatim, in source
order, into the namespace `ProveDog.DecisionTheory.L1MDE.MergeWalk`: `SafeDepth`, `localCounts`, `Alone`, `raise`,
`Heavy`, `ConsecHeavy`, `overlapsLast`, `walk`, `WalkInv`, `emitted`, `mergeOutput`, `walkD`, `WalkInvD`, `raiseD`,
`emittedD` and `driverAtoms`. No definition body uses a theorem of the module. The source's instance
`Decidable (AncOrSelf a x)` is not here: it moved into Labels' Defs layer (its home in ProveDog's library layout),
where `overlapsLast` now finds it. The labels and count maps are Labels' and CountMap's
(`ProveDogDefs.ProveDog.RegularPaving.Labels`, `ProveDogDefs.ProveDog.RegularPaving.CountMap`), whose namespaces are
opened in place of the v4.32 development's `L1MDE.Labels` and `L1MDE.CountMap`; no definition here uses ThresholdPaving,
so this layer neither imports it nor opens its namespace.

The definitions are read off MergeEstimator.scala at c0a1837 (`maximalCountSubtreeGeneration`, `mergeLeavesRDD`;
Apache-2.0, copyright 2022 Johannes Graner, 2023 Axel Sandstedt).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.MergeWalk

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap

/-! ### Distributed execution under a safe depth limit -/

/-- Dfn-Safe, first condition: every node of depth at least `delta` has all its stored labels on one partition.
`part` is the partitioner (Scala: the subtree partitioner's assignment of finest labels to partitions). -/
def SafeDepth (part : Label → ℕ) (δ : ℕ) (c : CountMap) : Prop :=
  ∀ u : Label, δ ≤ u.length → ∀ l₁ ∈ c.support, ∀ l₂ ∈ c.support,
    AncOrSelf u l₁ → AncOrSelf u l₂ → part l₁ = part l₂

/-- The local count map of partition `p`: the stored labels the partitioner sends to `p`. -/
noncomputable def localCounts (part : Label → ℕ) (p : ℕ) (c : CountMap) : CountMap :=
  c.filter fun l => part l = p

/-! ### Part 2a: raising the emitted subtrees -/

/-- `r` overlaps no emitted subtree other than `e`. -/
def Alone (E : Set Label) (e r : Label) : Prop := ∀ e' ∈ E, e' ≠ e → ¬ AncOrSelf r e'

/-- Raising: the shallowest ancestor-or-self of `e` overlapping no other emitted subtree. -/
noncomputable def raise (E : Set Label) (e : Label) : Label := by
  classical
  exact if h : ∃ k, Alone E e (truncate k e) then truncate (Nat.find h) e else e

/-! ### Part 2b: the walk `W(0)` (Scala `maximalCountSubtreeGeneration`, depth limit `0`) -/

/-- Every common ancestor of `a` and `b` holds more than `cap` points. -/
def Heavy (cap : ℕ) (c : CountMap) (a b : Label) : Prop :=
  ∀ u, AncOrSelf u a → AncOrSelf u b → cap < mass c u

/-- Consecutive elements of a list are `Heavy`. -/
def ConsecHeavy (cap : ℕ) (c : CountMap) : List Label → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Heavy cap c a b ∧ ConsecHeavy cap c (b :: l)

/-- Does `A` contain the subtree last emitted? -/
def overlapsLast : Option Label → Label → Bool
  | none, _ => false
  | some e0, A => decide (AncOrSelf A e0)

/-- The walk `W(0)`: last emitted subtree, current subtree, remaining atoms; returns the emitted subtrees in order. -/
noncomputable def walk (cap : ℕ) (c : CountMap) : Option Label → Label → List Label → List Label
  | _, w, [] => [w]
  | e, w, x :: rest =>
    if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then walk cap c e (join w x) rest
    else w :: walk cap c (some w) x rest

/-- The walk's invariant on its state. -/
structure WalkInv (cap : ℕ) (c : CountMap) (e : Option Label) (w : Label) (rest : List Label) : Prop where
  cap_w : mass c w ≤ cap
  pos_w : 0 < mass c w
  rest_right : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y
  rest_sorted : rest.Pairwise IsStrictLeftOf
  rest_cap : ∀ y ∈ rest, mass c y ≤ cap
  rest_pos : ∀ y ∈ rest, 0 < mass c y
  last : ∀ e0, e = some e0 → IsStrictLeftOf e0 w ∧ Heavy cap c e0 w

/-- The emitted subtrees of the walk over the atoms `x0 :: rest`. -/
noncomputable def emitted (cap : ℕ) (c : CountMap) (x0 : Label) (rest : List Label) : Set Label :=
  {o | o ∈ walk cap c none x0 rest}

/-- The output of the merge: the emitted subtrees, raised. -/
noncomputable def mergeOutput (cap : ℕ) (c : CountMap) (x0 : Label) (rest : List Label) : Set Label :=
  raise (emitted cap c x0 rest) '' emitted cap c x0 rest

/-! ### Part 3: the local walks `W(delta)` and the driver's atoms -/

/-- The walk with depth limit `delta` (Scala `maximalCountSubtreeGeneration` with `depthLimit = delta`). -/
noncomputable def walkD (δ cap : ℕ) (c : CountMap) : Option Label → Label → List Label → List Label
  | _, w, [] => [w]
  | e, w, x :: rest =>
    if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
      walkD δ cap c e (join w x) rest
    else w :: walkD δ cap c (some w) x rest

/-- The local walk's invariant. -/
structure WalkInvD (δ cap : ℕ) (c : CountMap) (e : Option Label) (w : Label) (rest : List Label) : Prop where
  cap_w : mass c w ≤ cap
  pos_w : 0 < mass c w
  depth_w : δ ≤ w.length
  rest_right : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y
  rest_sorted : rest.Pairwise IsStrictLeftOf
  rest_cap : ∀ y ∈ rest, mass c y ≤ cap
  rest_pos : ∀ y ∈ rest, 0 < mass c y
  rest_depth : ∀ y ∈ rest, δ ≤ y.length
  last : ∀ e0, e = some e0 → IsStrictLeftOf e0 w

/-- Raising within a partition: the shallowest ancestor-or-self of `e` of depth `>= delta` overlapping no other
emitted subtree of the partition. -/
noncomputable def raiseD (δ : ℕ) (E : Set Label) (e : Label) : Label := by
  classical
  exact if h : ∃ k, δ ≤ k ∧ Alone E e (truncate k e) then truncate (Nat.find h) e else e

/-- The emitted subtrees of the local walk over the atoms `x0 :: rest`. -/
noncomputable def emittedD (δ cap : ℕ) (c : CountMap) (x0 : Label) (rest : List Label) : Set Label :=
  {o | o ∈ walkD δ cap c none x0 rest}

/-- The driver's atoms: the raised local outputs of every partition. -/
noncomputable def driverAtoms (δ : ℕ) (E : ℕ → Set Label) : Set Label := {y | ∃ p, ∃ e ∈ E p, y = raiseD δ (E p) e}

end ProveDog.DecisionTheory.L1MDE.MergeWalk
