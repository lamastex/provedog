/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sparse count maps: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.CountMap. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.CountMap`) and the proof layer (`ProveDog.ProveDog.RegularPaving.CountMap`).
It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.CountMap`: the definitions are moved here verbatim, from the
namespace `L1MDE.CountMap` to `ProveDog.RegularPaving.CountMap`. The definition `maxCnt` is moved here, last, from
`ProveDog.DecisionTheory.L1MDE.CorMergeNoG` (CorMergeNoG's generic count-map declarations move into CountMap).

The definitions are read off the implemented Scala (github.com/lamastex/SparkDensityTree @
c0a1837379719b445de7d4bcde6f76e41123b8a6, Apache-2.0: LeafMap.scala, copyright 2017 Tilo Wiklund, 2022 Johannes
Graner, 2023 Axel Sandstedt; MergeEstimator.scala and MinimumDistanceEstimation.scala, copyright 2022 Johannes Graner,
2023 Axel Sandstedt).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.CountMap

open ProveDog.RegularPaving.Labels

/-- A sparse count map: Scala `LeafMap[Count]`, or an `RDD[(NodeLabel, Count)]` with unique keys. -/
abbrev CountMap := Label →₀ ℕ

/-- The number of points in a count map (Scala `Histogram.totalCount`, `vals.sum`). -/
def total (c : CountMap) : ℕ := c.sum fun _ n => n

/-! ### The pushforward: relabel, then reduce by key -/

/-- "Map each key through `f`, then `reduceByKey(_ + _)`": the pushforward of a count map along `f`. -/
noncomputable def relabel (f : Label → Label) (c : CountMap) : CountMap := Finsupp.mapDomain f c

/-! ### Coarsening -/

/-- Scala `map(t => (t._1.truncate(d), t._2)).reduceByKey(_ + _)` (MinimumDistanceEstimation L264 at c0a1837, in
`mdeStepPrime`; `getMDE` truncates per record at L368): the counts of the cells at depth `d`. -/
noncomputable def coarsen (d : ℕ) (c : CountMap) : CountMap := relabel (truncate d) c

/-! ### Count maps at one depth -/

/-- Every stored label of `c` has depth `D` (Scala: the finest counts of Phase 2, all at the depth `D` of
`quickToLabeled`). -/
def AtDepth (D : ℕ) (c : CountMap) : Prop := ∀ l ∈ c.support, l.length = D

/-! ### Counting a sample: Scala `quickToLabeled` -/

/-- Scala `quickToLabeled` (MergeEstimator L101): each point, given as its label, contributes `(label, 1L)`, and
`reduceByKey(_ + _)` adds them. -/
noncomputable def countOf (xs : List Label) : CountMap := (xs.map fun l => Finsupp.single l 1).sum

/-! ### Merging a subtree: Scala `LeafMap.mergeSubtree(at, _ + _)` -/

/-- The label a leaf `p` moves to when the subtree at `a` is merged: `a` itself if `p` is at or below `a`. -/
def collapse (a p : Label) : Label := if a.length ≤ p.length ∧ truncate a.length p = a then a else p

/-- Scala `LeafMap.mergeSubtree(at, _ + _)` on counts: the leaves at or below `at` become the single leaf `at`,
carrying the sum of their counts. -/
noncomputable def mergeSubtree (a : Label) (c : CountMap) : CountMap := relabel (collapse a) c

/-! ### The mass of a node: the companion monograph's `#(u)` -/

/-- `#(u)`: the number of points in the cell of node `u`, i.e. the count at `u` after coarsening to `u`'s depth. -/
noncomputable def mass (c : CountMap) (u : Label) : ℕ := coarsen u.length c u

/-! ### The largest cell count, moved from `CorMergeNoG` -/

/-- The largest count of a stored cell. -/
noncomputable def maxCnt (c : CountMap) : ℕ := c.support.sup c

end ProveDog.RegularPaving.CountMap
