/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff

/-!
# The threshold paving: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.ThresholdPaving. Of the three layers (definitions, statements, proofs),
this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.ThresholdPaving`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.ThresholdPaving`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.ThresholdPaving`: the definitions are moved here verbatim,
from the namespace `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.ThresholdPaving`. The definition `IsCherry` is
moved here, last, from the v4.32 development module `L1MDE.Exact` (Exact's generic paving declarations move into
RegularPaving, beside the threshold paving).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.ThresholdPaving

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap

/-- `u ∈ S_#`: the cell of `u` holds more than `cap` points. -/
def Internal (cap : ℕ) (c : CountMap) (u : Label) : Prop := cap < mass c u

/-- `u` is a leaf of the threshold paving `s*`: not internal, and the root or a child of an internal node. -/
def IsLeaf (cap : ℕ) (c : CountMap) (u : Label) : Prop :=
  ¬ Internal cap c u ∧ (u = [] ∨ Internal cap c (parent u))

/-- Condition (G): every depth-`D` cell holds at most `cap` points. -/
def CondG (D cap : ℕ) (c : CountMap) : Prop := ∀ l : Label, l.length = D → c l ≤ cap

/-! ### Counting the internal nodes -/

/-- The internal nodes at depth `j`: the depth-`j` cells holding more than `cap` points. -/
noncomputable def internalAt (cap : ℕ) (c : CountMap) (j : ℕ) : Finset Label :=
  (coarsen j c).support.filter fun u => cap < coarsen j c u

/-- `S_#` as a finite set: the internal nodes at the depths `0, ..., D - 1`. -/
noncomputable def internalSet (cap : ℕ) (c : CountMap) (D : ℕ) : Finset Label :=
  (Finset.range D).biUnion (internalAt cap c)

/-! ### Finite binary trees as ancestor-closed sets of internal nodes

A regular paving is determined by its set `I` of internal (split) nodes, which is closed under taking ancestors;
its leaves are the root when `I` is empty, and otherwise the children of `I` that are not in `I`. -/

/-- `P` is closed under taking ancestors. -/
def AncClosed (P : Label → Prop) : Prop := ∀ (k : ℕ) (u : Label), P u → P (truncate k u)

/-- The leaves of the tree whose internal nodes are `P`. -/
def LeafOf (P : Label → Prop) (u : Label) : Prop := ¬ P u ∧ (u = [] ∨ P (parent u))

/-- The children of a set of nodes. -/
def children (I : Finset Label) : Finset Label := I.biUnion fun u => {false :: u, true :: u}

/-- The leaves of the tree with internal-node set `I`. -/
def leavesOf (I : Finset Label) : Finset Label := if [] ∈ I then children I \ I else {[]}

/-! ### The depth-`D` truncated threshold paving (no (G) needed) -/

/-- The internal nodes of the code's paving without (G): `#(u) > cap` and shallower than `D`. -/
def InternalD (D cap : ℕ) (c : CountMap) (u : Label) : Prop := Internal cap c u ∧ u.length < D

/-- The leaves of the depth-`D` truncated threshold paving. -/
abbrev IsLeafD (D cap : ℕ) (c : CountMap) : Label → Prop := LeafOf (InternalD D cap c)

/-- The leaves of the truncated threshold paving, as a finite set. -/
noncomputable def leafSet (D cap : ℕ) (c : CountMap) : Finset Label := leavesOf (internalSet cap c D)

/-! ### Cherries of a split set, moved from `Exact` -/

/-- `v` is a cherry of the split set `S`: split, with both children unsplit (leaves). -/
def IsCherry (S : Finset Label) (v : Label) : Prop := v ∈ S ∧ (false :: v) ∉ S ∧ (true :: v) ∉ S

end ProveDog.RegularPaving.ThresholdPaving
