/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import Mathlib.Data.Nat.Notation

/-!
# L1 of the L1MDE spines, count tables: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.CountTables. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.CountTables`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.CountTables`). It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines at L1
: the COMPUTABLE reference for the count tables, written against the one-time oracle `spark/l1mde-reference/L1mdeCore.hs` (its `CountTable`,
`normalize`, `countTable`, `emptyCT`, `countOf`, `merge`, `relabel`, `truncateTo`, `coarsen`, `mass`) with the same
cases, over `ℕ` and `List` only, every definition total and computable (no `noncomputable`), so `#eval` can run it on
the shared vectors (`spark/l1mde-reference/vectors/L1/`). It is the computable twin of layer F's `CountMap`
(`Label →₀ ℕ`; `total`, `relabel`, `coarsen`, `countOf`, `collapse`, `mergeSubtree`, `mass`, `maxCnt`), and the
Statements layer bridges the two through Labels' `enc` and `dec` (S5: the heap code is the cross-spine label). The book: Dfn-Relabel (the pushforward `relabel_f`, `coarsen_j`, the
count `#_c(u)` of a node, `countOf_D`) and Prop-Relabel.

- `CountTable`: `(heap code, count)` pairs, canonical (`CountTable.Canonical`) when the codes ascend strictly and no
  count is zero, made by the smart constructor `normalize`; `CountTable.Valid` when every code is at least `1`.
- `countTable` (the listing), `emptyCT`, `countAt` (the count at a code), `countOf`, `merge`, `relabel`, `truncateTo`,
  `coarsen`, `total`, `mass` (`#_c(u)`), `maxCnt`, `collapse` and `mergeSubtree`.

How the twin reads the Haskell (each a mechanical change, named here once):
- The `Data.Map Code m` is a `List (HeapCode × ℕ)`, and its invariant the predicate `CountTable.Canonical`. The Haskell
  hides the constructor `CountTable`, so every table is normalized by construction; here the structure's constructor is
  public, and the Statements layer states that `normalize` and every operation return canonical tables.
- The Haskell's `normalize` filters a map already summed by `M.fromListWith (+)` or `M.unionWith (+)`; here `normalize`
  takes any list of pairs and does both: `sumByKey` sums the counts of equal codes into a list sorted by code (each
  pair inserted by `insertAdd`, which adds `old + new` where the Haskell adds `new + old`, equal in `ℕ`), and the zero
  counts are dropped (`M.filter (/= 0)`). It is quadratic in the number of pairs, as the vectors are small.
- The keys are L0's `HeapCode` (a natural number, valid when at least `1`), where the oracle's `Code` is an `Integer`
  (its header: moving Core onto `HeapCode` is L1-H's); L1mdeT4's `depth` and `isAncOrSelf` are L0's `codeDepth` and
  `isAncestorOrSelf`. A code below `1` names no cell. It is not refused, as the Haskell does not refuse it;
  `CountTable.Valid` is the predicate the bridges to F need.
- The counts are `ℕ`, where the Haskell's are any `Num m`: the oracle's tables are all made by `countOf` (counts at
  least `1`) and its sums, Spec.hs checks only those, and F's `CountMap` is `ℕ`-valued. No signed count is needed;
  values in any commutative monoid are layer F's (MRPLift).
- `truncateTo`'s depth is a `ℕ`, as F's `coarsen`'s is; the Haskell's is an `Int`, and at a negative depth it sends a
  code of depth `d` to `c div 2^(d - k)`, no cell (`truncateTo (-1) 1 = 0`).
- The Haskell's `mass` is the sum of all the counts: here `total` (F's `total`). Here `mass t u` is F's `mass`, the
  book's count `#_c(u)`: the count at `u` after coarsening to `u`'s depth.
- Beside the Haskell, each the twin of F's declaration of the same name: `countAt` (a count map's value at a code,
  `0` off the table), `total`, `mass`, `maxCnt`, `collapse`, `mergeSubtree`.
- No refusal: every operation here is total, and the Haskell has no `error` here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.CountTables

/-! ### The table, its canonical form and its validity -/

/-- A count table (Haskell `newtype CountTable m = CountTable (M.Map Code m)`, at `ℕ`): its `(heap code, count)` pairs.
Canonical when the codes ascend strictly and no count is zero (`CountTable.Canonical`); `normalize` makes the canonical
table of any list of pairs. -/
structure CountTable where
  /-- the `(heap code, count)` pairs (the Haskell's `M.toList`) -/
  entries : List (Numbers.HeapCode × ℕ)
  deriving DecidableEq, Repr

/-- The canonical form (the Haskell's normalized `Data.Map`): the codes ascend strictly, so no code occurs twice, and
no count is zero. -/
def CountTable.Canonical (t : CountTable) : Prop :=
  t.entries.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧ ∀ e ∈ t.entries, e.2 ≠ 0

instance (t : CountTable) : Decidable t.Canonical := by
  unfold CountTable.Canonical
  infer_instance

/-- Every code of the table is a valid heap code, at least `1` (L0's `HeapCode.Valid`): each names a cell. -/
def CountTable.Valid (t : CountTable) : Prop := ∀ e ∈ t.entries, e.1.Valid

instance (t : CountTable) : Decidable t.Valid := by
  unfold CountTable.Valid
  infer_instance

/-! ### The smart constructor -/

/-- `M.fromListWith (+)`'s step: `e` inserted into a list sorted by code, its count added to that of an equal code. -/
def insertAdd (e : Numbers.HeapCode × ℕ) : List (Numbers.HeapCode × ℕ) → List (Numbers.HeapCode × ℕ)
  | [] => [e]
  | x :: rest =>
      if e.1.val < x.1.val then e :: x :: rest
      else if e.1.val = x.1.val then (x.1, x.2 + e.2) :: rest
      else x :: insertAdd e rest

/-- `M.fromListWith (+)`: the pairs summed by code, in ascending code. -/
def sumByKey : List (Numbers.HeapCode × ℕ) → List (Numbers.HeapCode × ℕ)
  | [] => []
  | e :: rest => insertAdd e (sumByKey rest)

/-- The smart constructor (Haskell `normalize`, after `M.fromListWith (+)`): the pairs summed by code, in ascending
code, the zero counts dropped (`M.filter (/= 0)`). -/
def normalize (l : List (Numbers.HeapCode × ℕ)) : CountTable :=
  CountTable.mk ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0)

/-- The listing, in ascending code (Haskell `countTable`, `M.toList`). -/
def countTable (t : CountTable) : List (Numbers.HeapCode × ℕ) := t.entries

/-- The empty table (Haskell `emptyCT`). -/
def emptyCT : CountTable := CountTable.mk []

/-- `countAt`'s lookup: the count of the first pair at the code `v`, `0` if there is none. -/
def countAtGo (v : Numbers.HeapCode) : List (Numbers.HeapCode × ℕ) → ℕ
  | [] => 0
  | e :: rest => if e.1 = v then e.2 else countAtGo v rest

/-- The count at the code `v`, `0` off the table (the Haskell's `M.findWithDefault 0`; F's value `c u` of a count
map). -/
def countAt (t : CountTable) (v : Numbers.HeapCode) : ℕ := countAtGo v t.entries

/-! ### Counting, merging, relabelling -/

/-- The count table of a list of codes, one count per occurrence (Haskell `countOf`; F's `countOf`, Scala
`quickToLabeled`; Dfn-Relabel's `countOf_D` on the points' depth-`D` codes). -/
def countOf (ls : List Numbers.HeapCode) : CountTable := normalize (ls.map fun (l : Numbers.HeapCode) => (l, 1))

/-- The counts added code by code (Haskell `merge`, `M.unionWith (+)`; F's `+`). -/
def merge (a b : CountTable) : CountTable := normalize (a.entries ++ b.entries)

/-- The pushforward along `f`: each code mapped through `f`, then the counts summed by code (Haskell `relabel`;
F's `relabel`, Dfn-Relabel's `relabel_f`). -/
def relabel (f : Numbers.HeapCode → Numbers.HeapCode) (t : CountTable) : CountTable :=
  normalize (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (f e.1, e.2))

/-! ### Coarsening -/

/-- A code's ancestor-or-self at depth at most `k` (Haskell `truncateTo`; Labels' `truncate`): the code itself when it
is no deeper than `k`, else its ancestor at depth `k`. -/
def truncateTo (k : ℕ) (v : Numbers.HeapCode) : Numbers.HeapCode :=
  if Numbers.codeDepth v ≤ k then v else Numbers.HeapCode.mk (v.val / 2 ^ (Numbers.codeDepth v - k))

/-- The counts of the cells at depth at most `k` (Haskell `coarsen`; F's `coarsen`, Dfn-Relabel's `coarsen_j`). -/
def coarsen (k : ℕ) (t : CountTable) : CountTable := relabel (truncateTo k) t

/-! ### The total, the count of a node, the largest count -/

/-- The number of points, the sum of the counts (Haskell `mass`; F's `total`). -/
def total (t : CountTable) : ℕ := t.entries.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => acc + e.2) 0

/-- The count `#_c(u)` of the node `u` (Dfn-Relabel): the count at `u` after coarsening to `u`'s depth (F's `mass`). -/
def mass (t : CountTable) (u : Numbers.HeapCode) : ℕ := countAt (coarsen (Numbers.codeDepth u) t) u

/-- The largest count, `0` on the empty table (F's `maxCnt`). -/
def maxCnt (t : CountTable) : ℕ := t.entries.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) 0

/-! ### Merging a subtree: Scala `LeafMap.mergeSubtree(at, _ + _)` -/

/-- The code a leaf `v` moves to when the subtree at `a` is merged: `a` itself if `v` is at or below `a` (F's
`collapse`). -/
def collapse (a v : Numbers.HeapCode) : Numbers.HeapCode := if Numbers.isAncestorOrSelf a v then a else v

/-- The leaves at or below `a` become the single leaf `a`, carrying the sum of their counts (F's `mergeSubtree`). -/
def mergeSubtree (a : Numbers.HeapCode) (t : CountTable) : CountTable := relabel (collapse a) t

end ProveDog.RegularPaving.CountTables
