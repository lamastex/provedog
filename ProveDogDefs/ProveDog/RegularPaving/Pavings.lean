/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init

/-!
# L1 of the L1MDE spines, regular pavings as heap-code antichains: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Pavings. Of the three layers (definitions, statements, proofs), this is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Pavings`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Pavings`).
It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines at L1
: the COMPUTABLE reference for regular pavings, written against the one-time oracle
`spark/l1mde-reference/L1mdeCore.hs` with its names and cases, over L0's heap codes (`Numbers.HeapCode`, the cross-spine
label, S5), `ℕ`, `ℚ` and `List` only, every definition total and computable (no `noncomputable`). It is the computable
twin of layer F's pavings (ThresholdPaving's `AncClosed`, `leavesOf`, `LeafOf`; Union's `Antichain`, `Refines`, `UpVal`,
`OpVal`; SparseUnion's `InCl`), bridged in the Statements layer through Labels' `enc`. The book: Dfn-Catalan and Lem-Internal (a paving is its ancestor-closed set
`I` of internal nodes), Dfn-Scheme and Dfn-RP, Dfn-LeftRight, Prop-Block and Lem-Order, Prop-Union, Dfn-Closure and
Prop-SparseUnion, Dfn-Sparse and Dfn-Operate.

- The left-right order: `lrKey` (a cell's lower end in `[0,1)`, an exact `ℚ`, never a float), `sortLR`; the preorder
  order `preLe` (the Haskell's `comparePre`, ancestors first); the code's `isStrictLeftOf` (`strictLeftOf`).
- `strictAncestors` and `internalOf` (the internal nodes of the paving whose leaves hold the given cells).
- `Antichain`: cells in left-right order, canonical (`Antichain.Canonical`), made by the smart constructor
  `sortAntichain`, which refuses the first nested pair (a repeated cell is nested in itself).
- `Paving`: a regular paving by its internal nodes, canonical (`Paving.Canonical`: a set, each node the root or a child
  of a node of the set), made by the smart constructor `mkPaving` (Lem-Internal (i)); `internalNodes`, `rootPaving`,
  `pavingOf`, `pavingLeaves` (in left-right order), `pavingUnion` (Prop-Union: the union of the internal-node sets).
- The sparse union `rpUnion` (Prop-SparseUnion, `U(A, B) = cl(A ∪ B)`) and `rpUnionNested`; `valueAt` and `mrpOperate`
  (Dfn-Operate, in the Haskell's form); `minimalCompletion`; `refines`.
- `subtreeAt` (Lem-Order (c)): the index interval of the cells at or below a node, by two binary searches
  (`searchWithin`), and `subtreeAtEvals`, the number of predicate evaluations they make.

How the twin reads the Haskell (each a mechanical change, named here once):
- The oracle's `Code` (an `Integer`) is L0's `HeapCode` (a natural number, valid when at least `1`); its header leaves
  the move onto `HeapCode` to L1. L1mdeT4's `depth` and `isAncOrSelf` are L0's `codeDepth` and `isAncestorOrSelf`,
  `turns` is L0's `codeTurns`, `2 * u` and `2 * u + 1` are L0's `childCode`, `1` is L0's `rootCode`; `codeOfHeap` and
  `heapOfCode` vanish (one heap-code type). A code below `1` names no cell; it is not refused where the Haskell does not
  refuse it, and the codes below `0` the `Integer` admits do not occur here (the vectors carry codes at least `1`).
- A `Data.Set Code` is a list of codes strictly ascending (`S.toList`'s order): `codeSetInsert` (`S.insert`), `codeSet`
  (`S.fromList`; `S.union a b` is `codeSet (a ++ b)`, the same set), `memCodes` (`S.member`); `S.null` is `isEmpty`.
  The Statements state that `mkPaving` and every operation return canonical pavings.
- `sortOn lrKey` and `sortBy comparePre` are Lean core's `List.mergeSort`, stable as the Haskell's sorts are, so equal
  keys keep their input order and the outputs are the Haskell's. `comparePre a b /= GT` is `preLe a b`, a `Bool`.
- `Either (Code, Code) Antichain` is `Except (HeapCode × HeapCode) Antichain`, `Maybe` is `Option`, `maybe base id` is
  `Option.getD base`. The `newtype`s `Antichain` and `Paving` hide their constructors; here the structures' are public,
  canonicity is a predicate, and the Statements state that the smart constructors and operations return canonical
  values.
- A list comprehension is `List.flatMap` and `List.filter`, or a named helper defined just before its user
  (`strictAncestorsGo`, `firstNested`, `internalOk`, `turnsLe`); `all p` is `!(any (!p))`.
- Not from the oracle (it has no `subtreeAt`): `strictLeftOf` (the Scala's `isStrictLeftOf`, NodeLabel.scala l.133-134
  at c0a1837, through CountTables' `truncateTo`, reused, not redefined), and `subtreeAt` (SubtreePartitioner.scala
  l.289-294) with `searchWithin` (`binarySearchWithin`, Truncation.scala l.46-60), the code's own, which Lem-Order (c)
  and its proof (the book's l.1062-1070) are about: the first search tests "not `ℓ_i ≺ u`" on `[0, N)`, the second
  "`ℓ_i` not at or below `u`" (the code's `x != at && !isDescendantOf(x, at)`) from the first's index, each probing as
  the code does (`sliceHigh` keeps `[lo, mid)`, `sliceLow` keeps `[mid, hi)`, down to one index, then one last test),
  and an empty interval comes back as `(0, 0)` (the code's `normalise`). Checked against the archived sources
   on 2026-12-11: the first draft probed `[mid + 1, hi)` and returned
  an empty interval as `(lo, lo)`, equal on sorted inputs, not probe for probe; both now follow the code.
- Dfn-Operate's MRPOperate takes one background per operand and drops the cells whose value is `e₁ ⋆ e₂`; the oracle's
  `mrpOperate` (the Scala's) takes one `base` for both operands and keeps every cell of `U(A, B)`. This module follows
  the oracle; its value at each cell is the book's (Union's `OpVal`).

Out of scope: the count tables (`CountTable`, `countOf`, `merge`, `relabel`, `truncateTo`, `coarsen`, `mass`), which
are CountTables'.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Pavings

/-! ### The left-right order -/

/-- The lower end of a node's cell in `[0,1)`, `(c - 2^k) / 2^k` at depth `k` (Haskell `lrKey`): an exact rational, the
left-right key of an antichain (Lem-Order (a): on disjoint cells it is the order of the cells). -/
def lrKey (c : Numbers.HeapCode) : ℚ :=
  (((c.val : ℤ) - 2 ^ Numbers.codeDepth c : ℤ) : ℚ) / ((2 ^ Numbers.codeDepth c : ℕ) : ℚ)

/-- An antichain in left-right order (Haskell `sortLR = sortOn lrKey`): the stable merge sort by `lrKey`. -/
def sortLR (cs : List Numbers.HeapCode) : List Numbers.HeapCode :=
  cs.mergeSort fun (a b : Numbers.HeapCode) => decide (lrKey a ≤ lrKey b)

/-- The lexicographic order `≤` of two turn lists, root first, a left turn (`false`) before a right one (Haskell's
`compare` on `[Bool]`, not `GT`): a prefix comes first; at the first difference, the right turn is the larger. -/
def turnsLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then turnsLe xs ys else y

/-- The preorder order (Haskell `comparePre a b /= GT`): lexicographic on the turns from the root, left before right.
Every ancestor comes before its descendants, and on an antichain it is the left-right order. -/
def preLe (a b : Numbers.HeapCode) : Bool := turnsLe (Numbers.codeTurns a) (Numbers.codeTurns b)

/-- The code's `isStrictLeftOf(a, b) = a.truncate(b.depth).lab < b.truncate(a.depth).lab` (Lem-Order (a): `a ≺ b`). -/
def strictLeftOf (a b : Numbers.HeapCode) : Bool :=
  decide ((CountTables.truncateTo (Numbers.codeDepth b) a).val < (CountTables.truncateTo (Numbers.codeDepth a) b).val)

/-! ### Strict ancestors and sets of codes -/

/-- `strictAncestors`' `takeWhile (>= 1) (tail (iterate (div 2) x))`: `x / 2`, `x / 4`, ..., down to the root `1`. -/
def strictAncestorsGo (x : ℕ) : List Numbers.HeapCode :=
  if h : x ≤ 1 then [] else Numbers.HeapCode.mk (x / 2) :: strictAncestorsGo (x / 2)
decreasing_by omega

/-- The strict ancestors of a node, its parent first and the root last (Haskell `strictAncestors`). -/
def strictAncestors (c : Numbers.HeapCode) : List Numbers.HeapCode := strictAncestorsGo c.val

/-- `S.insert` into a set kept as a list of codes strictly ascending. -/
def codeSetInsert (c : Numbers.HeapCode) : List Numbers.HeapCode → List Numbers.HeapCode
  | [] => [c]
  | d :: ds => if c.val < d.val then c :: d :: ds else if c.val = d.val then d :: ds else d :: codeSetInsert c ds

/-- `S.fromList`: the codes of the list, strictly ascending, each once. -/
def codeSet : List Numbers.HeapCode → List Numbers.HeapCode
  | [] => []
  | c :: cs => codeSetInsert c (codeSet cs)

/-- `S.member`. -/
def memCodes (c : Numbers.HeapCode) (s : List Numbers.HeapCode) : Bool :=
  s.any fun (d : Numbers.HeapCode) => d.val == c.val

/-- The internal nodes of the sparse paving with the given stored leaves: their strict ancestors, as a set (Haskell
`internalOf`; Lem-Internal (v)). -/
def internalOf (ls : List Numbers.HeapCode) : List Numbers.HeapCode := codeSet (ls.flatMap strictAncestors)

/-! ### Antichains -/

/-- An antichain of cells in left-right order (Haskell `newtype Antichain = Antichain [Code]`, built only by
`sortAntichain`). -/
structure Antichain where
  /-- the cells, in left-right order -/
  cells : List Numbers.HeapCode
  deriving DecidableEq, Repr

/-- The canonical form `sortAntichain` makes: valid codes, each before the next in the preorder order, no two nested
(so the cells are in left-right order, Prop-Block (iv)). -/
def Antichain.Canonical (a : Antichain) : Prop :=
  (∀ c ∈ a.cells, c.Valid) ∧
    a.cells.Pairwise fun (x y : Numbers.HeapCode) =>
      preLe x y = true ∧ Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false

/-- Haskell `antichainCells`. -/
def antichainCells (a : Antichain) : List Numbers.HeapCode := a.cells

/-- `sortAntichain`'s `[(a, b) | (a, b) <- zip s (drop 1 s), isAncOrSelf a b]`, its first entry. -/
def firstNested : List Numbers.HeapCode → Option (Numbers.HeapCode × Numbers.HeapCode)
  | [] => none
  | a :: rest =>
      match rest with
      | [] => none
      | b :: _ => if Numbers.isAncestorOrSelf a b then some (a, b) else firstNested rest

/-- The smart constructor (Haskell `sortAntichain`): sort by the preorder order and refuse the first nested adjacent
pair (a repeated cell is nested in itself). In the preorder a node's descendants follow it contiguously
(Labels' `subtree_contiguous`), so adjacent pairs suffice. -/
def sortAntichain (cs : List Numbers.HeapCode) : Except (Numbers.HeapCode × Numbers.HeapCode) Antichain :=
  match firstNested (cs.mergeSort preLe) with
  | some ab => Except.error ab
  | none => Except.ok (Antichain.mk (cs.mergeSort preLe))

/-! ### Regular pavings by their internal nodes -/

/-- A regular paving by its set of internal nodes, the root alone being the empty set (Haskell
`newtype Paving = Paving (S.Set Code)`; Lem-Internal (i): the set determines the paving). -/
structure Paving where
  /-- the internal nodes (the splits, Dfn-Catalan), strictly ascending -/
  splits : List Numbers.HeapCode
  deriving DecidableEq, Repr

/-- `mkPaving`'s `ok c = c == 1 || (c > 1 && S.member (c div 2) i)`: the root, or a child of a node of `s`. -/
def internalOk (s : List Numbers.HeapCode) (c : Numbers.HeapCode) : Bool :=
  c.val == 1 || (decide (1 < c.val) && memCodes (Numbers.HeapCode.mk (c.val / 2)) s)

/-- The canonical form `mkPaving` makes: a set (codes strictly ascending), each node the root or a child of a node of
the set (so the set is ancestor-closed and its codes valid). -/
def Paving.Canonical (p : Paving) : Prop :=
  p.splits.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) ∧
    ∀ c ∈ p.splits, internalOk p.splits c = true

/-- The smart constructor (Haskell `mkPaving`, whose argument is a set, here `codeSet i`): the paving with internal nodes
`i` when `i` is closed under taking parents, else `none`. -/
def mkPaving (i : List Numbers.HeapCode) : Option Paving :=
  let s := codeSet i
  if s.any (fun (c : Numbers.HeapCode) => !(internalOk s c)) then none else some (Paving.mk s)

/-- Haskell `internalNodes`. -/
def internalNodes (p : Paving) : List Numbers.HeapCode := p.splits

/-- `s₀`, the root alone: the identity of the union of pavings (Haskell `rootPaving`). -/
def rootPaving : Paving := Paving.mk []

/-- The paving whose internal nodes are the strict ancestors of the given cells (Haskell `pavingOf`). -/
def pavingOf (ls : List Numbers.HeapCode) : Paving := Paving.mk (internalOf ls)

/-- The leaves of a paving, in left-right order, a covering antichain (Haskell `pavingLeaves`): the root alone, or the
children of the internal nodes that are not internal. -/
def pavingLeaves (p : Paving) : List Numbers.HeapCode :=
  if p.splits.isEmpty then [Numbers.rootCode]
  else
    sortLR
      ((p.splits.flatMap fun (u : Numbers.HeapCode) => [Numbers.childCode u false, Numbers.childCode u true]).filter
        fun (c : Numbers.HeapCode) => !(memCodes c p.splits))

/-- The union of pavings (Haskell `pavingUnion`, `S.union`; Prop-Union): the union of the internal-node sets. -/
def pavingUnion (p q : Paving) : Paving := Paving.mk (codeSet (p.splits ++ q.splits))

/-! ### The sparse union, the pointwise operation, the completion -/

/-- The sparse union (Haskell `rpUnion`; Prop-SparseUnion, `U(A, B) = cl(A ∪ B)`): the leaves of the paving with internal
nodes `I(t1) ∪ I(t2)` that lie at or below a stored leaf of `t1` or `t2`, in left-right order. -/
def rpUnion (t1 t2 : List Numbers.HeapCode) : List Numbers.HeapCode :=
  (pavingLeaves (pavingUnion (pavingOf t1) (pavingOf t2))).filter fun (l : Numbers.HeapCode) =>
    (t1 ++ t2).any fun (a : Numbers.HeapCode) => Numbers.isAncestorOrSelf a l

/-- The nested union (Haskell `rpUnionNested`, the finer operand first): the sparse union, which is what the Scala
computes when its guess of the finer operand is right (the collation condition (X4)); the Scala's swap defect is not
reproduced. -/
def rpUnionNested (t1 t2 : List Numbers.HeapCode) : List Numbers.HeapCode := rpUnion t1 t2

/-- The value of an MRP (stored leaves with values) at a node: the value of its first stored leaf at or above the node,
if any (Haskell `valueAt`; Dfn-Operate's `f↑`, before the background). -/
def valueAt {α : Type} : List (Numbers.HeapCode × α) → Numbers.HeapCode → Option α
  | [], _ => none
  | sv :: rest, l => if Numbers.isAncestorOrSelf sv.1 l then some sv.2 else valueAt rest l

/-- The two MRPs combined leafwise on their sparse union, each read at `base` where it has no stored leaf at or above the
union's leaf (Haskell `mrpOperate`, the Scala's: one `base` for both operands, no cell dropped; Dfn-Operate). -/
def mrpOperate {α β : Type} (op : α → α → β) (base : α) (m1 m2 : List (Numbers.HeapCode × α)) :
    List (Numbers.HeapCode × β) :=
  (rpUnion (m1.map Prod.fst) (m2.map Prod.fst)).map fun (l : Numbers.HeapCode) =>
    (l, op ((valueAt m1 l).getD base) ((valueAt m2 l).getD base))

/-- A sparse truncation's covering antichain: its cells and the gap cells of the paving with the same internal nodes
(Haskell `minimalCompletion`). -/
def minimalCompletion (a : Antichain) : Antichain := Antichain.mk (pavingLeaves (pavingOf a.cells))

/-- The precondition of `rpUnionNested`: every cell of `finer` lies at or below a cell of `coarser` (Haskell `refines`,
`all (\f -> any (isAncOrSelf . f) coarser) finer`, its `all` written with `any`). -/
def refines (finer coarser : List Numbers.HeapCode) : Bool :=
  !(finer.any fun (f : Numbers.HeapCode) => !(coarser.any fun (c : Numbers.HeapCode) => Numbers.isAncestorOrSelf c f))

/-! ### Lem-Order (c): `subtreeAt` -/

/-- The code's `binarySearchWithin` (Truncation.scala l.46-60 at c0a1837), probe for probe: on `[lo, hi)` with at least
two indices it tests `p` at `mid = (lo + hi) / 2` and keeps `[lo, mid)` where `p` holds (`sliceHigh`) and `[mid, hi)`
where it fails (`sliceLow`, which keeps `mid`); on one index `k` it tests `p k` once more and returns `k` where it
holds, else `k + 1`; on an empty range it returns `hi` (`ss.upper`). For a predicate false and then true this is the
first index of `[lo, hi)` at which `p` holds, or `hi`; `evals` counts the evaluations of `p`. -/
def searchWithin (p : ℕ → Bool) (lo hi evals : ℕ) : ℕ × ℕ :=
  if h : lo + 1 < hi then
    if p ((lo + hi) / 2) then searchWithin p lo ((lo + hi) / 2) (evals + 1)
    else searchWithin p ((lo + hi) / 2) hi (evals + 1)
  else if lo < hi then (if p lo then (lo, evals + 1) else (hi, evals + 1))
  else (hi, evals)
termination_by hi - lo
decreasing_by all_goals omega

/-- `subtreeAt`'s first search, on `[0, N)`: the first index whose cell is not strictly left of `u`, with its count. -/
def subtreeAtLower (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) : ℕ × ℕ :=
  searchWithin (fun (i : ℕ) => !(strictLeftOf (ls.getD i Numbers.rootCode) u)) 0 ls.length 0

/-- `subtreeAt`'s second search, from the first's index: the first index whose cell is not at or below `u`, with its
count. -/
def subtreeAtUpper (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) : ℕ × ℕ :=
  searchWithin (fun (i : ℕ) => !(Numbers.isAncestorOrSelf u (ls.getD i Numbers.rootCode))) (subtreeAtLower ls u).1
    ls.length 0

/-- The code's `subtreeAt(u)` (SubtreePartitioner.scala l.289-294; Lem-Order (c)): the index interval `[lo, up)` of the
cells of `ls` at or below `u`, an empty one as `(0, 0)` (the code's `Subset(low, high).normalise`). -/
def subtreeAt (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) : ℕ × ℕ :=
  if (subtreeAtUpper ls u).1 = (subtreeAtLower ls u).1 then (0, 0)
  else ((subtreeAtLower ls u).1, (subtreeAtUpper ls u).1)

/-- The evaluations of label predicates `subtreeAt` makes, its two searches together (Lem-Order (c)'s count). -/
def subtreeAtEvals (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) : ℕ :=
  (subtreeAtLower ls u).2 + (subtreeAtUpper ls u).2

end ProveDog.RegularPaving.Pavings
