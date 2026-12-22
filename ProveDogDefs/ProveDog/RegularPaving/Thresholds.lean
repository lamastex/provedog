/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import Mathlib.Data.Nat.Notation

/-!
# L1 of the L1MDE spines, the threshold paving: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Thresholds. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Thresholds`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.Thresholds`). It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines at L1
: the COMPUTABLE threshold paving `s*_D`, written against the one-time oracle `spark/l1mde-reference/L1mdeT4.hs`
with its names and cases (its section "The threshold paving": `thresholdInternal`, `condG`, `leavesOf`; `nodeCounts`,
which feeds it; and `runCell`'s use of them, `i0 = thresholdInternal dD cap (nodeCounts dD lc)` and `l0 = leavesOf i0`,
Spec.hs's `sStar d`), over L0's heap codes (`Numbers.HeapCode`), CountTables' tables, `ℕ` and `List` only, every
definition total and computable (no `noncomputable`). It is the computable twin of layer F's threshold paving
(ThresholdPaving's `internalSet`, `leafSet`, `leavesOf`, `CondG`; CountMap's `mass`), bridged in the Statements layer
through Labels' `enc`. The book: Dfn-Threshold and
Lem-Threshold, over Dfn-Scheme, Dfn-RP and Lem-Internal.

Generic in the count function. Dfn-Threshold reads the scheme only through the counts `#(u)` of the nodes: under any
splitting scheme (Dfn-Scheme) a node's cell is the disjoint union of its children's, and the internal nodes
`S_{cap,D} = {u : #(u) > cap, |u| < D}` are read off a table of node counts. So `thresholdInternal` takes any table of
node counts and `leavesOf` any set of internal nodes; the later levels (L2's axis-rule pavings, L4's frames) reuse them
with their own counts. The regular paving (Dfn-RP) is the first instance: its node counts are `nodeCounts` of the
sample's depth-`D` count table, its threshold paving `thresholdPaving`, and its leaf set `sStar`.

- `nodeCountsLevels`, `unionLeft` and `nodeCounts`: the counts `#(u)` of the nodes of depth at most `D` holding a point.
- `thresholdInternal`: the internal nodes `S_{cap,D}` of a table of node counts, as a set; `condG`: condition (G);
  `leavesOf`: the leaves of the paving with the given internal nodes, as a set.
- `thresholdPaving`: `s*_D` as Pavings' `Paving` (its internal nodes); `sStar`: its leaves (a paving is the leaf set of
  its tree, Dfn-Scheme).

How the twin reads the Haskell (each a mechanical change, named here once):
- The oracle's `Code` (an `Integer`) is L0's `HeapCode`; `depth` is L0's `codeDepth`; `cnt cs u`
  (`M.findWithDefault 0 u cs`) is CountTables' `countAt cs u`, reused, not redefined. The count limit and the depth are
  `ℕ` where the Haskell's are `Int` (its `capFor` is at least `0`, its depths at least `0`), so `v > cap` is `cap < v`.
- A `Data.Map Code Int` is CountTables' `CountTable` (codes ascending, counts `ℕ`): `M.fromListWith (+)` over relabelled
  codes is CountTables' `relabel`, `M.empty` is `emptyCT`, `M.toList` is `entries`. A `Data.Set Code` is a list of
  codes strictly ascending, Pavings' `codeSet` (`S.fromList`); `S.null` is `isEmpty`, `S.member` is Pavings'
  `memCodes`.
- `nodeCounts`' `where` clause `levels` is the named helper `nodeCountsLevels`, defined just before its user. It halves
  each code as the Haskell's `c div 2` does, the root going to `0` as there (CountTables' `truncateTo` keeps the root).
  `M.unions` is `foldl union empty` (Data.Map's definition), and `M.union` is left-biased: `unionLeft`, which keeps
  `a`'s pair where both tables list a code. Its `normalize` drops a zero count, which `M.union` and `M.fromListWith (+)`
  keep: a zero count is never above a count limit, so `thresholdInternal`'s output is the Haskell's on every table.
- A list comprehension is `List.filter` and `List.map`; `all p` is `!(any (!p))` (Pavings' convention).
- The oracle's `leavesOf` is Pavings' `pavingLeaves`, reused, read as a set (`codeSet`): the same cases (`S.null i`;
  the children `2u` and `2u + 1` of the internal nodes, not in `i`), in ascending code (`S.toList`'s order) where
  `pavingLeaves` gives the left-right order.
- No refusal: every definition here is total, and the Haskell has no `error` here.

The setting. The oracle feeds `nodeCounts` the count table of the sample's depth-`D` labels (`sampleCounts`). On such a
table its levels hold the nodes of depths `D, D - 1, ..., 0`, no two levels share a code, and `nodeCounts` lists `#(u)`
at every node of depth at most `D` holding a point. On a table with codes of other depths the oracle's `nodeCounts` is
not the book's `#`: a code deeper than `D` is coarsened only `D` levels, a shallower one is halved past the root to `0`,
and the left-biased union keeps one level's count where two levels list one code. The twin follows the oracle there
too; the Statements state the bridges on depth-`D` tables (F's `AtDepth`).

Out of scope: the sampler (`SplitMix`, `sampleCounts`), the densities, the backtrack (`isCherry`, `backtrackPath`,
`Rule`), the exact L1 error (`contrib`) and the study cell (`runCell`, `capFor`), which are later modules';
Lem-Threshold (iii) and the (G)-depth `D^G` (DecisionTheory.L1MDE's Depth and GDepthBound, on count maps at a finest
depth).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Thresholds

/-! ### The counts of the nodes -/

/-- `nodeCounts`' `levels k m`: the table `m`, then `k` more tables, each the one before with every code halved (the
Haskell's `c div 2`, the root going to `0`) and the counts summed by code (`M.fromListWith (+)`, CountTables'
`relabel`). -/
def nodeCountsLevels : ℕ → CountTables.CountTable → List CountTables.CountTable
  | 0, m => [m]
  | k + 1, m =>
      m :: nodeCountsLevels k (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m)

/-- `M.union`, left-biased: the pairs of `a`, and those of `b` at the codes `a` does not list, as one table. -/
def unionLeft (a b : CountTables.CountTable) : CountTables.CountTable :=
  CountTables.normalize
    (a.entries ++
      (b.entries.filter fun (e : Numbers.HeapCode × ℕ) =>
        !(a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val)))

/-- The counts `#(u)` of every node of depth at most `dD` holding a point, from the depth-`dD` count table `leafCounts`
(Haskell `nodeCounts`, `M.unions (levels dD leafCounts)`, `M.unions` being `foldl union empty`): the coarsenings of
the table, level by level. -/
def nodeCounts (dD : ℕ) (leafCounts : CountTables.CountTable) : CountTables.CountTable :=
  (nodeCountsLevels dD leafCounts).foldl unionLeft CountTables.emptyCT

/-! ### The threshold paving, generic in the count function -/

/-- The internal nodes of the threshold paving (Dfn-Threshold's `S_{cap,D}`): the nodes `u` of the table of node counts
`cs` with `#(u) > cap` and `|u| < dD`, as a set (Haskell `thresholdInternal`). Generic in the count function, which `cs`
tabulates: `#(u)` is CountTables' `countAt cs u` (the Haskell's `cnt cs u`, `0` off the table). The regular paving's
table is `nodeCounts`. -/
def thresholdInternal (dD cap : ℕ) (cs : CountTables.CountTable) : List Numbers.HeapCode :=
  Pavings.codeSet
    ((cs.entries.filter fun (e : Numbers.HeapCode × ℕ) =>
        decide (cap < e.2) && decide (Numbers.codeDepth e.1 < dD)).map Prod.fst)

/-- Condition (G) at the table's depth: every cell of the count table holds at most `cap` points (Haskell `condG`, its
`all (<= cap)` over `M.elems` written with `any`). -/
def condG (cap : ℕ) (leafCounts : CountTables.CountTable) : Bool :=
  !(leafCounts.entries.any fun (e : Numbers.HeapCode × ℕ) => !(decide (e.2 ≤ cap)))

/-- The leaves of the paving with internal nodes `i`, as a set (Haskell `leavesOf`): the root alone when `i` is empty,
else the children of the internal nodes that are not internal. Pavings' `pavingLeaves`, reused, read in ascending code
(`codeSet`, the Haskell's `S.fromList`) where `pavingLeaves` gives the left-right order. -/
def leavesOf (i : List Numbers.HeapCode) : List Numbers.HeapCode :=
  Pavings.codeSet (Pavings.pavingLeaves (Pavings.Paving.mk i))

/-! ### The regular paving's instance: `s*_D` -/

/-- The threshold paving `s*_D` of the regular paving (Dfn-Threshold): the paving whose internal nodes are the nodes of
`#(u) > cap` and `|u| < dD`, with `#` tabulated by `nodeCounts dD leafCounts` from the depth-`dD` count table (the
oracle's `i0 = thresholdInternal dD cap (nodeCounts dD lc)` in `runCell`). -/
def thresholdPaving (dD cap : ℕ) (leafCounts : CountTables.CountTable) : Pavings.Paving :=
  Pavings.Paving.mk (thresholdInternal dD cap (nodeCounts dD leafCounts))

/-- `s*_D` as its leaf set (a paving is the leaf set of its tree, Dfn-Scheme), in ascending code: the oracle's
`l0 = leavesOf i0` (`runCell`, the backtrack's first state), Spec.hs's `sStar d`. -/
def sStar (dD cap : ℕ) (leafCounts : CountTables.CountTable) : List Numbers.HeapCode :=
  leavesOf (thresholdPaving dD cap leafCounts).splits

end ProveDog.RegularPaving.Thresholds
