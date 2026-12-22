/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card

/-!
# Lem-SEBFrame, SEBTreeMC in a frame: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBFrame. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. The module adds no definition, so it has no Defs
layer of its own: this file imports only the Defs layers of ThresholdPaving (`AncClosed`, `leavesOf`, `internalSet`),
CountMap (`CountMap`, `AtDepth`, `mass`) and Labels (`Label`), and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side.

A frame `θ = (x_ρ, T, 𝔞, B, e)` (Dfn-Frame) enters Lem-SEBFrame only through its counts. Its frame tree is the binary
tree of labels (`Label`: the root `[]`, the children of `v` are `false :: v` and `true :: v`), whatever the map `T`, the
root box, the split rule `𝔞` and the cut `B`; and `m v` is `#_θ(v)`, the number of training points in the cell
`c_θ(v) = T⁻¹(x_v) ∩ B`. The book's proof uses two properties of the cells (the sentence before the lemma): the
children's cells partition the parent's, and a child is deeper. The first is the hypothesis `hpart`, at the depths
below `D`, the only ones the lemma reads; the second is the label's length. The root's cell holds the `n'` training
points, so the book's `n'` is `m []`. That the cells of a frame meet `hpart` (`T⁻¹` and the cut keep the midpoint split
a partition: the book's proof of (i), first sentence) is the frame's geometry, which this module does not formalise.

`S_θ = {v : #_θ(v) > cap, |v| < D}` is a finite set of labels named by its members (`hS`), so no definition is needed.
SEBTreeMC(`θ`) is a run of `k` splits from the root, its states `s j` (the split sets) and its split nodes `x j`: each
split takes a leaf `x j` of `s j` with `#_θ > cap` and depth `< D`, of largest count among such leaves, ties broken in
any way (the statements hold for every such choice, so for every tie rule, random or not), with no leaf cap. A paving of
`θ` is given by its finite, ancestor-closed set of internal nodes (Dfn-Frame), which is what (i) shows of `S_θ`.

The identity frame `(x_ρ, id, 𝔞_0, x_ρ, 0)`, the regular paving with its count map `c` at depth `D`, is the case
`m = mass c`: it meets `hpart` (`frameCount_mass`, CountMap's tree recursion of counts) and its `S_θ` is
ThresholdPaving's `S_{cap,D}` (`frameSet_mass`), with `n' = total c`; so Lem-Threshold (i) and Lem-SEB are its case, as
the book's Marks say.

Labels such as Lem-SEBFrame refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBFrame

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

variable {D cap : ℕ} {m : Label → ℕ}

/-- **`S_θ` is a finite set.** For every count function `m` on the frame tree, the nodes of depth `< D` holding more
than `cap` points form a finite set: so `S_θ` exists as a set of internal nodes. -/
theorem exists_frameSet (D cap : ℕ) (m : Label → ℕ) :
    ∃ S : Finset Label, ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D := by
  sorry

/-- **Lem-SEBFrame (i), the first part.** If the children's cells partition the parent's below depth `D` (`hpart`),
`S_θ` contains the parent of each of its elements other than the root, and so every ancestor of each of them. -/
theorem frameSet_ancClosed (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) : AncClosed (· ∈ S) := by
  sorry

/-- **Lem-SEBFrame (i), the second part.** If the children's cells partition the parent's below depth `D`, `S_θ` has
at most `D ⌊n'/(cap + 1)⌋` elements, `n' = m []` the count of the root's cell: its nodes of one depth have disjoint
cells, each holding at least `cap + 1` of the `n'` points, at each of the depths `0, ..., D - 1`. -/
theorem frameSet_card_le (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) :
    S.card ≤ D * (m [] / (cap + 1)) := by
  sorry

/-- **Lem-SEBFrame (i)**, as written. If the children's cells partition the parent's below depth `D`, then
`S_θ = {v : #_θ(v) > cap, |v| < D}` is a finite set that contains the parent of each of its elements other than the
root and has at most `D ⌊n'/(cap + 1)⌋` elements, `n' = m []`; so it is the set of internal nodes of a paving `s*_θ` of
`θ`. -/
theorem lem_sebFrame_i (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v)) :
    ∃ S : Finset Label, (∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) ∧ AncClosed (· ∈ S) ∧
      S.card ≤ D * (m [] / (cap + 1)) := by
  sorry

/-- **Lem-SEBFrame (ii)**, as written. If the children's cells partition the parent's below depth `D`, let
SEBTreeMC(`θ`) start from the root (`s 0 = ∅`) and make `k` splits, the `j`-th splitting a leaf `x j` of `s j` with
`#_θ(x j) > cap` and `|x j| < D` of largest count among such leaves, ties broken in any way, with no leaf cap. Then
`s k` lies inside `S_θ` and has `k` elements, so no run makes more than `|S_θ|` splits; the run has stopped (no leaf of
`s k` holds more than `cap` points at depth `< D`) exactly when `s k = S_θ`, that is, at `s*_θ`, and then it made
exactly `|S_θ|` splits. The priority and the ties order the path, never the terminal state. -/
theorem lem_sebFrame_ii (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D)
    {k : ℕ} {s : ℕ → Finset Label} {x : ℕ → Label} (h0 : s 0 = ∅)
    (hrun : ∀ j < k, x j ∈ leavesOf (s j) ∧ cap < m (x j) ∧ (x j).length < D ∧
      (∀ v ∈ leavesOf (s j), cap < m v → v.length < D → m v ≤ m (x j)) ∧ s (j + 1) = insert (x j) (s j)) :
    s k ⊆ S ∧ (s k).card = k ∧ k ≤ S.card ∧
      ((¬ ∃ v ∈ leavesOf (s k), cap < m v ∧ v.length < D) ↔ s k = S) ∧
      ((¬ ∃ v ∈ leavesOf (s k), cap < m v ∧ v.length < D) → k = S.card) := by
  sorry

/-- **The identity frame meets `hpart`.** On a count map `c` at one finest depth `D` (the regular paving of the frame
`(x_ρ, id, 𝔞_0, x_ρ, 0)`), the counts `mass c` satisfy the partition hypothesis of Lem-SEBFrame: every node above
depth `D` holds exactly the points of its two children (CountMap's `mass_children`). -/
theorem frameCount_mass {c : CountMap} (hc : AtDepth D c) :
    ∀ v : Label, v.length < D → mass c v = mass c (false :: v) + mass c (true :: v) := by
  sorry

/-- **The identity frame's `S_θ` is `S_{cap,D}`.** On a count map `c` at one finest depth `D`, the set `S_θ` of the
counts `mass c` is ThresholdPaving's `internalSet cap c D`, so Lem-SEBFrame (i) for this frame is Lem-Threshold (i)
(with `n' = mass c [] = total c`), and (ii) is Lem-SEB's terminal state. -/
theorem frameSet_mass {c : CountMap} (hc : AtDepth D c) :
    ∀ v : Label, v ∈ internalSet cap c D ↔ cap < mass c v ∧ v.length < D := by
  sorry

end ProveDog.DecisionTheory.L1MDE.SEBFrame
