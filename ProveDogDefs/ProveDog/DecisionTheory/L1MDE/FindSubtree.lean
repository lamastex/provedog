/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Thm-Find (iv) and Cor-Safe, the subtree partitioner's `findSubtree`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.FindSubtree`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.FindSubtree`. The definitions are moved here verbatim, in source
order, into the namespace `ProveDog.DecisionTheory.L1MDE.FindSubtree`: `lrCompare` (`leftRightOrd.compare`,
NodeLabel.scala lines 207--210), `loop` (the search loop of SubtreePartitioner.scala lines 405--415, with fuel),
`findCore` (the search, then the fallback of lines 422--438, seeing the leaf only through `cmp` and `jd`), `findSubtree`
(lines 401--439 at c0a1837) and `maxSubtreeDepth` (lines 126--135). No definition body uses a theorem of the module. As
in the source they sit in a `noncomputable section` under `open Classical`; every decision they make is by a computable
instance (equality of labels, Labels' `IsStrictLeftOf`, the order of `Int`), so none of them is marked `noncomputable`.
The labels are Labels' (`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace `ProveDog.RegularPaving.Labels`
is opened in place of ProveDog's v4.32 development module `L1MDE.Labels`; no definition here uses CountMap or
MergeWalk, so this layer neither imports them nor opens their namespaces.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.FindSubtree

open ProveDog.RegularPaving.Labels

noncomputable section

open Classical

/-- `leftRightOrd.compare` (NodeLabel.scala lines 207--210): 0 if equal, -1 if `isLeftOf`, else +1. For distinct labels
`isLeftOf a b` is `isStrictLeftOf a b`. -/
def lrCompare (a b : Label) : Int := if a = b then 0 else if IsStrictLeftOf a b then -1 else 1

/-- The search loop (lines 405--415) on `(low, high, midIndex)`, with fuel. It returns the index found (case 0), or the
final `(low, high, midIndex)` for the fallback. -/
def loop (cmp : ℕ → Int) : ℕ → Int → Int → Int → Option ℕ × Int × Int × Int
  | 0, lo, hi, m => (none, lo, hi, m)
  | f + 1, lo, hi, m =>
    if lo ≤ hi then
      let mid := lo + ((hi - lo) - (hi - lo) % 2) / 2
      if cmp mid.toNat = 0 then (some mid.toNat, lo, hi, mid)
      else if cmp mid.toNat = -1 then loop cmp f lo (mid - 1) mid
      else loop cmp f (mid + 1) hi mid
    else (none, lo, hi, m)

/-- `findSubtree`'s control flow over the subtrees `us`, seeing the leaf only through `cmp k` (the comparison with the
`k`-th subtree) and `jd k` (the depth of the leaf's join with it). The search, then the fallback (lines 422--438). -/
def findCore (cmp : ℕ → Int) (jd : ℕ → ℕ) (us : List Label) : Label :=
  match loop cmp (us.length + 1) 0 ((us.length : Int) - 1) (-1) with
  | (some k, _, _, _) => us.getD k []
  | (none, lo, hi, m) =>
    if hi < m ∧ 0 ≤ hi then
      (if jd m.toNat < jd hi.toNat then us.getD hi.toNat [] else us.getD m.toNat [])
    else if lo ≤ (us.length : Int) - 1 then
      (if jd m.toNat < jd lo.toNat then us.getD lo.toNat [] else us.getD m.toNat [])
    else us.getD m.toNat []

/-- `findSubtree(leaf, subtrees)` (SubtreePartitioner.scala lines 401--439). -/
def findSubtree (x : Label) (us : List Label) : Label :=
  findCore (fun k => lrCompare (truncate (us.getD k []).length x) (us.getD k []))
    (fun k => (join x (us.getD k [])).length) us

/-- The code's `maxSubtreeDepth` (lines 126--135): the largest subtree depth, 0 for none. -/
def maxSubtreeDepth (us : List Label) : ℕ := us.foldl (fun m u => max m u.length) 0

end

end ProveDog.DecisionTheory.L1MDE.FindSubtree
