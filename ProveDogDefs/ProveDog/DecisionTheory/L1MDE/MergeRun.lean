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
# L1 of the L1MDE spines, the merge walk run: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeRun. Of the three layers (definitions, statements, proofs), this
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeRun`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.MergeRun`). It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines at L1
: the COMPUTABLE merge walk, written against the one-time oracle `spark/l1mde-reference/L1mdeMerge.hs` with its
names and cases, over L0's heap codes (`Numbers.HeapCode`), `ℕ`, `ℚ` (the left-right key), `List`, `Option` and
`Except String`, every definition total and computable (no `noncomputable`). It is the computable twin of layer F's
merge walk (MergeWalk's `walkD`, `raiseD`, `emittedD`; ThresholdPaving's `IsLeaf`), bridged in the Statements layer
through Labels' `enc`. The book, sec-exact: Dfn-Walk (the
merge walk `W(δ)` and its raising), Lem-CountWalk, Dfn-Safe, Lem-Merge (i) and (ii), and Lem-Threshold (ii).

- `Atom` (a stored label with its count), `meet` (`u ∧ v`), `byLeftEnd` (the driver's sort), `isAntichainSorted`.
- `WalkResult` and `walk`: Dfn-Walk's `W(δ)` literally, the count `#_W` by a scan of all atoms (`countW`), the
  extensions and refusals (`walkGo`), the raising by its definition (`raiseAt`, `raiseAll`); refused on a count below
  `1`, an atom above the depth limit, or atoms that are not an antichain in left-right order (`inOrder`).
- `driver`: `W(0)` on the collected outputs, sorted, always (Lem-Merge (ii)); refused when they are not an antichain
  (an unsafe depth limit, the sharp example after Cor-Safe). `localThenDriver`: the local walks, then the driver.
- `thresholdLeaves`: the leaves of `s*` that hold points, read off the counts (Lem-Threshold (ii); the answer that
  Lem-Merge (i) names): each atom's shallowest ancestor-or-self holding at most `cap` points.

How the twin reads the Haskell (each a mechanical change, named here once):
- The oracle's `Code` (an `Integer`) is L0's `HeapCode`; L1mdeT4's `depth` and `isAncOrSelf` are L0's `codeDepth` and
  `isAncestorOrSelf`; L1mdeCore's `lrKey` and `truncateTo` are Pavings' `lrKey` and CountTables' `truncateTo`. All
  reused, never redefined. A code below `1` names no cell; it is not refused, as the oracle does not refuse it.
- `meet`'s `go` is L0's `commonAncestorGo` (the same halving loop on naturals), reused. `isAntichainSorted`'s
  `not (or (zipWith isAncOrSelf cs (drop 1 cs)))` is Pavings' `firstNested` finding no pair, reused (the same
  comprehension, its first entry).
- `Either String a` is `Except String a`, the oracle's refusal strings verbatim (`show e` of a code is its decimal,
  `e.val`); `Maybe` is `Option`; `find` is `List.find?`; `maybe b id` is `Option.getD b`; `maybe False f` is
  `Option.map f`, then `getD false`; `and` is written with `any` (`!(any (!·))`, as in Pavings).
- The counts and the count limit are `ℕ`, as F's and CountTables' are; the oracle's are `Integer`. The depth limit is
  `ℕ`, as F's `walkD`'s is; the oracle's is an `Int`. So the oracle's first guard, `delta < 0` ("a depth limit below
  0"), has no case here, and its second, "an atom with count below 1", refuses the count `0`.
- `sortOn (\(c, _) -> (lrKey c, depth c))` is Lean core's `List.mergeSort` with `byLeftEndLe` (the pair compared
  lexicographically, `≤`), stable as the Haskell's sort is, so the outputs are the Haskell's.
- A `where` clause or a list comprehension is a named helper, defined just before its user (`byLeftEndLe`, `inOrder`,
  `countW`, `walkGo`, `othersAt`, `raiseAt`, `raiseAll`, `localOutputs`, `ancestorsOrSelf`, `thresholdCounts`,
  `leafOf`, `nubCodesGo`, `nubCodes`). `go` keeps its accumulator (the emitted subtrees, last first); `mapM` over
  `zip [0 ..] es` is a recursion carrying the index (`raiseAll`); `[o | (i, o) <- zip [0 ..] es, i /= j]` is
  `othersAt`; `[delta .. depth e]` is `List.range' delta (depth e + 1 - delta)`; `sum` is a `foldl`, as CountTables'
  `total` is; `concat <$> mapM (fmap wOutputs. walk cap delta)` is `localOutputs`, the concatenation fused into the
  recursion.
- `thresholdLeaves`' `cnt`, a `Data.Map Code Integer` made by `M.fromListWith (+)`, is a CountTables `CountTable` made
  by `normalize` (which also drops a zero sum, where `countAt` reads `0`, the map's value), and `M.!` is `countAt`:
  every code read is a key. `nub` keeps first occurrences (`nubCodes`, through Pavings' `memCodes`).

Out of scope: the streaming walk of Lem-Merge (iii) (the Scala's, F's Stream and StreamCounts), the walk without (G)
(F's MergeNoG), and `RegularPaving.Thresholds` (not imported: `thresholdLeaves` is the oracle's own, read off the
counts).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.MergeRun

open ProveDog.RegularPaving

/-! ### Atoms, the meet, the driver's order -/

/-- A stored label with its count (Haskell `type Atom = (Code, Integer)`, the count in `ℕ`). -/
abbrev Atom := Numbers.HeapCode × ℕ

/-- The deepest common ancestor (Haskell `meet`; the Scala's and the F layer's `join`): both codes truncated to the
smaller depth, then halved together until they agree (L0's `commonAncestorGo`). -/
def meet (a b : Numbers.HeapCode) : Numbers.HeapCode :=
  Numbers.HeapCode.mk
    (Numbers.commonAncestorGo
      (CountTables.truncateTo (min (Numbers.codeDepth a) (Numbers.codeDepth b)) a).val
      (CountTables.truncateTo (min (Numbers.codeDepth a) (Numbers.codeDepth b)) b).val)

/-- `byLeftEnd`'s key order: `(lrKey c, depth c)` compared lexicographically, `≤` (the Haskell's `comparing` on the
pair, not `GT`). -/
def byLeftEndLe (a b : Atom) : Bool :=
  decide (Pavings.lrKey a.1 < Pavings.lrKey b.1) ||
    (decide (Pavings.lrKey a.1 = Pavings.lrKey b.1) && decide (Numbers.codeDepth a.1 ≤ Numbers.codeDepth b.1))

/-- Sort by the cell's left end, then by depth: a total order on all labels, the left-right order on an antichain
(Haskell `byLeftEnd`, the stable merge sort). -/
def byLeftEnd (atoms : List Atom) : List Atom := atoms.mergeSort byLeftEndLe

/-- A list sorted by `byLeftEnd` is an antichain exactly when no element contains the next one (Haskell
`isAntichainSorted`): Pavings' `firstNested`, the first adjacent nested pair, finds none. -/
def isAntichainSorted (cs : List Numbers.HeapCode) : Bool :=
  match Pavings.firstNested cs with
  | some _ => false
  | none => true

/-! ### The merge walk `W(δ)` (Dfn-Walk) -/

/-- The outputs (the raised subtrees with their counts) and the emitted subtrees (with theirs) (Haskell
`data WalkResult`). -/
structure WalkResult where
  /-- the outputs: the raised subtrees, each with its count `#_W` -/
  wOutputs : List Atom
  /-- the emitted subtrees, in the order emitted, each with its count `#_W` -/
  wEmitted : List Atom
  deriving DecidableEq, Repr

/-- `walk`'s `inOrder`: each code before the next is disjoint from it (neither at or below the other) and left of it
(a smaller left end): `and (zipWith ...)` over adjacent pairs, its `and` written with `any`. -/
def inOrder (cs : List Numbers.HeapCode) : Bool :=
  !((List.zipWith (fun (p x : Numbers.HeapCode) =>
      !(Numbers.isAncestorOrSelf p x) && !(Numbers.isAncestorOrSelf x p) && decide (Pavings.lrKey p < Pavings.lrKey x))
    cs (cs.drop 1)).any fun (b : Bool) => !b)

/-- `walk`'s `countW u = sum [k | (a, k) <- atoms, isAncOrSelf u a]`: Dfn-Walk's `#_W(u)`, the counts of the atoms at
or below `u`. -/
def countW (atoms : List Atom) (u : Numbers.HeapCode) : ℕ :=
  (atoms.filter fun (a : Atom) => Numbers.isAncestorOrSelf u a.1).foldl (fun (acc : ℕ) (a : Atom) => acc + a.2) 0

/-- `walk`'s `go`: the current subtree `t`, the last emitted subtree `eo`, the remaining atoms, and the subtrees emitted
so far, last first. At the next atom `a` it extends `t` to `A = meet t a` when `|A| ≥ δ`, `#_W(A) ≤ cap` and `A` does
not contain `eo` (an extension); otherwise it emits `t` and starts again at `a` (a refusal). At the end it emits `t`. -/
def walkGo (cap δ : ℕ) (atoms : List Atom) :
    Numbers.HeapCode → Option Numbers.HeapCode → List Numbers.HeapCode → List Numbers.HeapCode →
      List Numbers.HeapCode
  | t, _, [], acc => (t :: acc).reverse
  | t, eo, a :: rest, acc =>
      let big := meet t a
      if decide (δ ≤ Numbers.codeDepth big) && decide (countW atoms big ≤ cap) &&
          !((eo.map fun (e : Numbers.HeapCode) => Numbers.isAncestorOrSelf big e).getD false) then
        walkGo cap δ atoms big eo rest acc
      else walkGo cap δ atoms a (some t) rest (t :: acc)

/-- `raiseAt`'s `others = [o | (i, o) <- zip [0 ..] es, i /= j]`, the index carried from `i`: the emitted subtrees but
the `j`-th. -/
def othersAt (j : ℕ) : ℕ → List Numbers.HeapCode → List Numbers.HeapCode
  | _, [] => []
  | i, o :: rest => if i = j then othersAt j (i + 1) rest else o :: othersAt j (i + 1) rest

/-- `walk`'s `raiseAt (j, e)`: Dfn-Walk's raising, `e` truncated to the least `k` in `[δ, depth e]` at which it
contains no other emitted subtree; refused when there is none (the emitted subtrees are then not disjoint). -/
def raiseAt (δ : ℕ) (es : List Numbers.HeapCode) (j : ℕ) (e : Numbers.HeapCode) : Except String Numbers.HeapCode :=
  match (List.range' δ (Numbers.codeDepth e + 1 - δ)).find? (fun (k : ℕ) =>
      !((othersAt j 0 es).any fun (o : Numbers.HeapCode) =>
        Numbers.isAncestorOrSelf (CountTables.truncateTo k e) o)) with
  | some k => Except.ok (CountTables.truncateTo k e)
  | none => Except.error s!"no raising for {e.val} (the emitted subtrees are not disjoint)"

/-- `mapM raiseAt (zip [0 ..] es)`, the index carried from `j`. -/
def raiseAll (δ : ℕ) (es : List Numbers.HeapCode) : ℕ → List Numbers.HeapCode → Except String (List Numbers.HeapCode)
  | _, [] => Except.ok []
  | j, e :: rest => do
      let r ← raiseAt δ es j e
      let rs ← raiseAll δ es (j + 1) rest
      pure (r :: rs)

/-- Dfn-Walk's `W(δ)`, literally (Haskell `walk cap delta atoms`): refused, in order, on an atom with count below `1`,
an atom above the depth limit, and atoms that are not an antichain in left-right order; no atom gives no output;
otherwise the emitted subtrees of `walkGo` and their raisings, each with its count `#_W`. -/
def walk (cap δ : ℕ) (atoms : List Atom) : Except String WalkResult :=
  if atoms.any (fun (a : Atom) => decide (a.2 < 1)) then Except.error "an atom with count below 1"
  else if atoms.any (fun (a : Atom) => decide (Numbers.codeDepth a.1 < δ)) then
    Except.error "an atom above the depth limit"
  else if !(inOrder (atoms.map Prod.fst)) then Except.error "the atoms are not an antichain in left-right order"
  else
    match atoms with
    | [] => Except.ok (WalkResult.mk [] [])
    | a0 :: rest => do
        let es := walkGo cap δ atoms a0.1 none (rest.map Prod.fst) []
        let outs ← raiseAll δ es 0 es
        pure (WalkResult.mk (outs.map fun (r : Numbers.HeapCode) => (r, countW atoms r))
          (es.map fun (e : Numbers.HeapCode) => (e, countW atoms e)))

/-! ### The driver and the distributed merge (Lem-Merge (ii)) -/

/-- The driver walk `W(0)` on the collected outputs, sorted, always (Haskell `driver`); refused when they are not an
antichain (an unsafe depth limit). -/
def driver (cap : ℕ) (collected : List Atom) : Except String (List Atom) :=
  let sorted := byLeftEnd collected
  if !(isAntichainSorted (sorted.map Prod.fst)) then
    Except.error "the collected outputs are not an antichain (an unsafe depth limit)"
  else WalkResult.wOutputs <$> walk cap 0 sorted

/-- `localThenDriver`'s `concat <$> mapM (fmap wOutputs . walk cap delta) parts`: each partition's local walk `W(δ)`,
its outputs, all partitions' outputs in order; refused at the first partition whose walk refuses. -/
def localOutputs (cap δ : ℕ) : List (List Atom) → Except String (List Atom)
  | [] => Except.ok []
  | p :: ps => do
      let r ← walk cap δ p
      let rs ← localOutputs cap δ ps
      pure (r.wOutputs ++ rs)

/-- The local walks `W(δ)` on each partition, then the driver walk on all their outputs (Haskell
`localThenDriver`). -/
def localThenDriver (cap δ : ℕ) (parts : List (List Atom)) : Except String (List Atom) := do
  let outs ← localOutputs cap δ parts
  driver cap outs

/-! ### The leaves of `s*` read off the counts (Lem-Threshold (ii)) -/

/-- `[truncateTo h a | h <- [0 .. depth a]]`: the ancestors-or-self of `a`, the root first. -/
def ancestorsOrSelf (a : Numbers.HeapCode) : List Numbers.HeapCode :=
  (List.range (Numbers.codeDepth a + 1)).map fun (h : ℕ) => CountTables.truncateTo h a

/-- `thresholdLeaves`' `cnt = M.fromListWith (+) [(truncateTo h a, k) | (a, k) <- atoms, h <- [0 .. depth a]]`: every
ancestor-or-self of an atom, with the counts of the atoms at or below it, as a count table. -/
def thresholdCounts (atoms : List Atom) : CountTables.CountTable :=
  CountTables.normalize (atoms.flatMap fun (a : Atom) =>
    (ancestorsOrSelf a.1).map fun (u : Numbers.HeapCode) => (u, a.2))

/-- `thresholdLeaves`' `leafOf`: the shallowest ancestor-or-self of the atom holding at most `cap` points, the atom
itself if there is none. -/
def leafOf (cap : ℕ) (cnt : CountTables.CountTable) (a : Atom) : Numbers.HeapCode :=
  ((ancestorsOrSelf a.1).find? fun (u : Numbers.HeapCode) => decide (CountTables.countAt cnt u ≤ cap)).getD a.1

/-- `nub`'s loop: the codes seen so far, each later repeat dropped. -/
def nubCodesGo : List Numbers.HeapCode → List Numbers.HeapCode → List Numbers.HeapCode
  | _, [] => []
  | seen, c :: cs => if Pavings.memCodes c seen then nubCodesGo seen cs else c :: nubCodesGo (c :: seen) cs

/-- `nub` on codes: each code once, at its first occurrence. -/
def nubCodes (cs : List Numbers.HeapCode) : List Numbers.HeapCode := nubCodesGo [] cs

/-- The leaves of `s*` that hold points, with their counts (Haskell `thresholdLeaves`): the leaf holding an atom is its
shallowest ancestor-or-self holding at most `cap` points. Under (G) every atom qualifies; an over-full atom is
returned as its own leaf. -/
def thresholdLeaves (cap : ℕ) (atoms : List Atom) : List Atom :=
  let cnt := thresholdCounts atoms
  byLeftEnd ((nubCodes (atoms.map (leafOf cap cnt))).map fun (u : Numbers.HeapCode) => (u, CountTables.countAt cnt u))

end ProveDog.DecisionTheory.L1MDE.MergeRun
