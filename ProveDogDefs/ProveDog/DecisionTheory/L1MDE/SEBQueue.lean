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
public import Mathlib.Data.Int.Notation

/-!
# L1 of the L1MDE spines, the SEBTreeMC splitting queue: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBQueue. Of the three layers (definitions, statements, proofs), this
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBQueue`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.SEBQueue`). It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines at L1
: the COMPUTABLE SEBTreeMC, its path and its terminal state, and the splitting queue of any integer priority
with its threshold (Prop-PQThreshold (i)), over L0's heap codes (`Numbers.HeapCode`), CountTables' tables, Pavings'
pavings, `ℕ`, `ℤ`, `List` and `Option` only, every definition total and computable (no `noncomputable`). From L1 up,
Lean C is the reference that constructs the objects, and SEB has no Haskell oracle: C is
written from the book and from the code the book describes, SplitEstimator.scala at c0a1837. It is the computable twin of layer F's queue (SEB's `psiD` and
`CountCrit`; PQThreshold's `IsMaxLeaf` and `SplitRun`; Consistency's `SEBTerminal`), bridged in the Statements layer
through Labels' `enc`. The book: Dfn-SEB, the priority `ψ_D`
of sec-seb (after Dfn-SEB), Lem-SEB and Prop-PQThreshold (i), over Dfn-Threshold and Lem-Threshold.

- `psiD`: the priority `ψ_D` (a node of depth `< D` has its count `#(u)`, a deeper node `-1`).
- `maxLeafFrom` and `maxLeaf`: the leaf of largest priority, ties to the smallest heap code; `splitLeaf`: one split.
- `splitQueueGo`: the splitting queue of a priority, with a loop test and fuel; `pqRun`, `pqSplits`, `pqState`: `k`
  splits from the root (Prop-PQThreshold (i)); `pqThreshold`: its threshold `t = p_k`, the last split's priority.
- `countCrit`: Dfn-SEB's count criterion; `sebTest`: Algorithm 1's loop test; `sebRun`, `sebSplits`, `sebTerminal`:
  SEBTreeMC with depth cap `D`, count limit `cap` and leaf cap `mbar`, its path's split nodes and its terminal state.

How C reads the book and the code (each choice named here once):
- The state is the paving by its internal nodes, Pavings' `Paving` (a set, codes strictly ascending; Lem-Internal (i)),
  from Pavings' `rootPaving`; its leaves are Pavings' `pavingLeaves` (the root alone, or the children of the internal
  nodes that are not internal); a split inserts the leaf into the internal nodes (Pavings' `codeSetInsert`, `S.insert`).
  All reused, not redefined.
- The count `#(u)` is CountTables' `mass t u` on the sample's depth-`D` count table (Dfn-Relabel's `#_c(u)`), reused.
  Counts and priorities are `ℕ` and `ℤ` (R8). The code decides a point's side by a float midpoint
  (SplitEstimator.scala l.74, `x(along) <= centre`); C takes the points' depth-`D` labels (L0's `labelAt`, exact)
  through their count table, so no float enters and no float decides.
- The order of splits is the book's: a splittable leaf of largest count. C reads it through `ψ_D` (Lem-SEB's proof, the
  general of its two constructions; sec-seb): while a splittable leaf exists, the leaves of largest `ψ_D` are exactly
  the splittable leaves of largest count. The code splits in rounds instead (a FINDING, below).
- Ties: the book draws uniformly among the splittable leaves of largest count (probability, R7: not here); F leaves the
  tie open (PQThreshold's `IsMaxLeaf`, any tie-breaking). The code has no ties to break: each round splits every leaf
  its rule admits at once (l.60-71), round after round, one depth per round. A queue splits one leaf at a time, so C
  takes the code's breadth-first order among the tied leaves: the smallest heap code, the shallowest and then the
  leftmost (heap codes run depth by depth, left to right). The choice is a function of the set of leaves, not of
  their order in a list (the Statements' `maxLeaf_spec`). Lem-SEB's terminal state does not depend on it; the path does.
- The stopping rule is the book's (Dfn-SEB and its first remark, Algorithm 1 of Sainudiin and Teng): the loop runs while
  a splittable leaf exists, the paving has fewer than `mbar` leaves, and the largest count of a splittable leaf exceeds
  `cap`; `sebTest` reads the first and third through `ψ_D` (`cap < ψ_D(u)` for the leaf `u` of largest `ψ_D`).
- Fuel: `splitQueueGo` recurses on its fuel. `pqRun`'s fuel is its number of splits `k`, never cut short (a paving
  always has a leaf). `sebRun`'s is `mbar`, provably enough: each split is made with fewer than `mbar` leaves and a
  paving with `j` internal nodes has `j + 1` leaves (Lem-Internal (ii)), so a run makes at most `mbar - 1` splits and
  ends at its own loop test (the Statements' `sebTerminal_stop`). Leaf cap `0` (outside Dfn-SEB's `mbar ≥ 1`) stops
  at the root, as F's `SEBTerminal` does.
- A list comprehension's `all p` is `!(any (!p))` (Pavings' convention); `mass` is recomputed per leaf (quadratic, as
  CountTables' `normalize` is; the vectors are small).
- No refusal: every definition here is total; `maxLeaf`'s `none` (no leaf) never occurs on a paving's leaves.

FINDINGS, the code (SplitEstimator.scala, `splitAndCountFrom`, l.43-79), F and the book compared:
- The code is no priority queue: each round splits every active leaf whose rule holds (l.60, `partitioned.splittable`),
  breadth first. On the depth-2 cells `LL, LR, RL, RR` holding `3, 3, 4, 0` points, `cap = 3`, `D = 2`, the book (and
  C) split the root (10), then `L` (6), then `R` (4); the code splits the root, then `L` and `R` in one round. With
  `noEarlyStop` and the rule `count > cap && depth < D` both end at the nonempty leaves of `s*_D` (the code's test,
  src/test ScalaDensityTest.scala l.598-609).
- The code's leaf cap (`boundLeaves`, l.39) counts only the finished leaves (`accCounts`, l.63) and is tested after a
  whole round (l.76), and when it fires the children of that round's splits are never recorded: their points are lost.
  Depth-3 sample with `L = 6` (`LL = 3`, `LR = 3`), `R = 4` (`RL = 4`, `RR = 0`), `cap = 3`, `D = 3`, bound `1`: rounds
  `{ρ}`, `{L, R}`, then `{RL}` with `LL` and `LR` finished; the stop returns `LL` and `LR` only, `6` of the `10`
  points. Dfn-SEB with `mbar = 1` stops at the root, with `mbar = 2` after one split.
- The code returns the nonempty leaves with their counts (`countByKey` over the points, Partitioned.scala l.30), not
  the tree: an empty child (`RR` above) is never represented. The book's terminal state is the tree; C returns it (its
  internal nodes) and its path.
- The code puts a point on a midpoint in the LEFT half (l.74, `<=`); the book's cells are half-open, so it lies in the
  right half (L0's `labelAt`): `x = 1` on the root `[0, 2)` is in the code's left child and the book's right child.
- At c0a1837 `SplitEstimatorFunctions` and `Partitioned` are `@deprecated` ("not used anywhere"): the live pipeline
  builds `s*_D` from below (Lem-Merge). Where the book fixes the order and the stop, C follows the book.
- Known, not new: F's `Exact.SEBStep` takes the largest count over ALL leaves, so without (G) an over-full depth-`D`
  leaf blocks it (Exact's docstring): depth-2 cells `LL = 4`, `RL = RR = 1`, `cap = 1`, `D = 2`: after the root and `L`
  Exact stops, the book and C split `R` (`ψ_D(LL) = -1`). C is F's `ψ_D` queue (SEB, Consistency), not Exact's chain.

The setting. The count table is a sample's depth-`D` table (the codes of its points' depth-`D` cells, `labelAt`'s, each
valid); Lem-SEB is stated there, against Thresholds' `thresholdPaving` and `sStar` (`s*_D`). On any table the queue
is defined and the bridges to F hold.

Out of scope: Dfn-SEB's `D = ∞` (F's SEBInfinite); the uniform law of the ties (probability); the pruning queue of
Prop-PQThreshold (ii) and (iv), the backtrack's (Lem-BottomUp, Lem-Backtrack; Histogram.scala's `backtrackNumSteps`;
a later module); (iii)'s law and (v); frames (Lem-SEBFrame, L4); the histogram on the leaves; the vectors (a later
VectorSpec step).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.SEBQueue

open ProveDog.RegularPaving

/-! ### The priority `ψ_D` -/

/-- The priority `ψ_D` of sec-seb (after Dfn-SEB): a node of depth `< dD` has its count `#(u)` in the count table `t`
(CountTables' `mass`, Dfn-Relabel's `#_c(u)`), a deeper node `-1` (F's `SEB.psiD`). An integer, never a float. -/
def psiD (dD : ℕ) (t : CountTables.CountTable) (u : Numbers.HeapCode) : ℤ :=
  if Numbers.codeDepth u < dD then (CountTables.mass t u : ℤ) else -1

/-! ### The splitting queue of a priority (Prop-PQThreshold (i)) -/

/-- `maxLeaf`'s fold: the code of the largest priority seen so far, ties to the smaller heap code; replaced by `l` only
when `l`'s priority is larger, or equal with a smaller code. -/
def maxLeafFrom (ψ : Numbers.HeapCode → ℤ) : Numbers.HeapCode → List Numbers.HeapCode → Numbers.HeapCode
  | best, [] => best
  | best, l :: rest =>
      maxLeafFrom ψ (if ψ best < ψ l ∨ (ψ best = ψ l ∧ l.val < best.val) then l else best) rest

/-- The leaf the queue splits among the leaves `ls`: the one of largest `ψ`, ties to the smallest heap code (the
shallowest, then the leftmost: the breadth-first order of the code's rounds), whatever the order of `ls`; `none` on no
leaf, which a paving never has. -/
def maxLeaf (ψ : Numbers.HeapCode → ℤ) : List Numbers.HeapCode → Option Numbers.HeapCode
  | [] => none
  | l :: rest => some (maxLeafFrom ψ l rest)

/-- The split of the leaf `u` of the paving `s`: `u` joins the internal nodes (`S.insert`, Pavings' `codeSetInsert`),
and its two children become leaves. -/
def splitLeaf (s : Pavings.Paving) (u : Numbers.HeapCode) : Pavings.Paving :=
  Pavings.Paving.mk (Pavings.codeSetInsert u s.splits)

/-- The splitting queue of `ψ` from the paving `s`, with fuel: at each state the leaf `u` of largest `ψ` (`maxLeaf` on
Pavings' `pavingLeaves`) is split when the loop test `go s u` holds, else the queue stops; it stops too when the fuel
runs out. Returns the last state and the split nodes, in the order split. -/
def splitQueueGo (ψ : Numbers.HeapCode → ℤ) (go : Pavings.Paving → Numbers.HeapCode → Bool) :
    ℕ → Pavings.Paving → Pavings.Paving × List Numbers.HeapCode
  | 0, s => (s, [])
  | fuel + 1, s =>
      match maxLeaf ψ (Pavings.pavingLeaves s) with
      | some u =>
          if go s u then
            let r := splitQueueGo ψ go fuel (splitLeaf s u); (r.1, u :: r.2)
          else (s, [])
      | none => (s, [])

/-- The splitting queue of `ψ` run from the root alone for `k` splits, each of a leaf of largest `ψ`, ties to the
smallest heap code (Prop-PQThreshold (i)): its state and its split nodes. The fuel `k` is the number of splits, never
cut short: a paving always has a leaf. -/
def pqRun (ψ : Numbers.HeapCode → ℤ) (k : ℕ) : Pavings.Paving × List Numbers.HeapCode :=
  splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k Pavings.rootPaving

/-- The split nodes `x₀, ..., x_{k-1}` of `pqRun`, in the order split (the priorities `p₁, ..., p_k` are theirs). -/
def pqSplits (ψ : Numbers.HeapCode → ℤ) (k : ℕ) : List Numbers.HeapCode := (pqRun ψ k).2

/-- The state `s_k` of `pqRun`, by its internal nodes `I(s_k)`. -/
def pqState (ψ : Numbers.HeapCode → ℤ) (k : ℕ) : Pavings.Paving := (pqRun ψ k).1

/-- Prop-PQThreshold (i)'s threshold for `k = n + 1` splits: `t = p_k`, the priority of the last split node. -/
def pqThreshold (ψ : Numbers.HeapCode → ℤ) (n : ℕ) : ℤ := ψ ((pqSplits ψ (n + 1)).getD n Numbers.rootCode)

/-! ### SEBTreeMC (Dfn-SEB) -/

/-- Dfn-SEB's count criterion at the paving `s`: every splittable leaf (depth `< dD`) holds at most `cap` points (F's
`SEB.CountCrit`; its `all` written with `any`). It holds when no leaf is splittable. -/
def countCrit (dD cap : ℕ) (t : CountTables.CountTable) (s : Pavings.Paving) : Bool :=
  !((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
    decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l))

/-- Algorithm 1's loop test at the state `s`, `u` its leaf of largest `ψ_D`: the paving has fewer than `mbar` leaves,
and `u`'s priority exceeds `cap`, so a splittable leaf exists and the largest count of one exceeds `cap` (Dfn-SEB's
three stops, read through `ψ_D`; the test fails exactly when the count criterion holds or there are `mbar` leaves). -/
def sebTest (dD cap mbar : ℕ) (t : CountTables.CountTable) (s : Pavings.Paving) (u : Numbers.HeapCode) : Bool :=
  decide ((Pavings.pavingLeaves s).length < mbar) && decide ((cap : ℤ) < psiD dD t u)

/-- SEBTreeMC (Dfn-SEB) with depth cap `dD`, count limit `cap` and leaf cap `mbar` on the count table `t`: the
splitting queue of `ψ_D` from the root, splitting while `sebTest` holds. The fuel `mbar` is provably enough: each split
is made with fewer than `mbar` leaves, and a paving with `j` internal nodes has `j + 1` leaves (Lem-Internal (ii)), so
a run makes at most `mbar - 1` splits and ends at its own test (the Statements' `sebTerminal_stop`). -/
def sebRun (dD cap mbar : ℕ) (t : CountTables.CountTable) : Pavings.Paving × List Numbers.HeapCode :=
  splitQueueGo (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving

/-- The split nodes of the SEBTreeMC path `S₀, S₁, ..., S_T`, in the order split; `S_j` is `pqState (psiD dD t) j`
(the Statements' `sebRun_eq_pqRun`). -/
def sebSplits (dD cap mbar : ℕ) (t : CountTables.CountTable) : List Numbers.HeapCode := (sebRun dD cap mbar t).2

/-- The terminal state `ṡ = S_T` of SEBTreeMC, by its internal nodes (Dfn-SEB); by Lem-SEB it is `s*_D` when the run
stops by its count criterion. -/
def sebTerminal (dD cap mbar : ℕ) (t : CountTables.CountTable) : Pavings.Paving := (sebRun dD cap mbar t).1

end ProveDog.DecisionTheory.L1MDE.SEBQueue
