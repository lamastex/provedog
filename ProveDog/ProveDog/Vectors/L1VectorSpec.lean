/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.Vectors.Harness
import ProveDogDefs.ProveDog.RegularPaving.CountTables
import ProveDogDefs.ProveDog.RegularPaving.Pavings
import ProveDogDefs.ProveDog.RegularPaving.Thresholds
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeRun
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBQueue

/-!
# L1 of the L1MDE spines: its vectors' table (the level's adapter, no `#eval`)

Map home: ProveDog.ProveDog.Vectors.L1VectorSpec. L1's layer C spans two homes
(RegularPaving's CountTables, Pavings and Thresholds; DecisionTheory.L1MDE's MergeRun and SEBQueue), so its table sits
beside the harness under Vectors, not under one of them. What is L1's own and nothing else: the five files of
`spark/l1mde-reference/vectors/L1/` as ONE table, `l1Level`, which the writer exe (`lake exe vectorwriter`) reads, and
L1's CHECK module will read once the files land. Every reader, encoder, the rendering, the teeth, the header check, the
golden, the guard and the modes are the harness's (ProveDog.ProveDog.Vectors.Harness). It holds no `#eval`, so the exe
that imports it builds with no committed file: L1's first files are written in `first` mode.

From L1 up the inputs are generated in Lean (sec. 4.2): per file, the hand-picked cases first (empty inputs, the root
alone, one point, a full depth, every refusal at least once), then the seeded ones, drawn by the harness's SplitMix64
(`SplitMix64.below`) from the file's seed (`provenance.seeds`). A case is one call of one C function. Its input names
the function in `kind`, as L0's root-box.json names its rule (L0 has no `op` field), and its id is
`<kind>-<tag>-<index>`, the index counting the file's cases from 0, the tag one of
- `edge`: hand-picked, in the function's setting;
- `seed`: drawn, in the function's setting (the setting the book and the Statements need: sorted antichains for
  subtreeAt and the walk, a sample's depth-D table for the thresholds, (G) and a safe grouping for localThenDriver);
- `off`: outside that setting, where the C function is still total: its answer is pinned, not endorsed.
Heap codes are decimal strings at least `1` (S5); counts and values are decimal strings; a count table, an atom list or
a valued support is `[[code, count], ...]`; depths, count limits and depth limits are JSON numbers (as L0's depths).

Per file, the pieces of sec. 4.1: the input `XIn` with its reader, encoder and generator (`xInOf`, `xInEnc`,
`xInputs`, which tags each input), the output `XOut` with its reader and encoder (`xOutOf`, `xEnc`), the C call
(`xRun`) and the mutants (`xBump`, one exact field each).
- `count-tables.json` (CountTables): `normalize`, `countOf`, `merge`, `coarsen` and `mergeSubtree` (`relabel` along
  `truncateTo k` and along `collapse a`), `truncateTo`, `mass`, `total`, `maxCnt`, `countAt`; outputs `{table}`,
  `{code}`, `{count}`. No refusal.
- `pavings.json` (Pavings): `lrKey` (written as a dyadic through L0's `rationalToDyadic`: its denominator is a power
  of two), `sortLR`, `sortAntichain` (refusal `NestedPair`), `mkPaving` (refusal `NotClosed`), `pavingLeaves`,
  `pavingUnion`, `rpUnion`, `mrpOperate` with `ℕ` addition and one background, `minimalCompletion`, `refines`,
  `subtreeAt`; outputs `{key}`, `{sorted}`, `{cells}`, `{splits}`, `{leaves}`, `{union}`, `{values}`, `{refines}`,
  `{lo, up}`.
- `thresholds.json` (Thresholds): `nodeCounts`, `thresholdInternal`, `condG`, `thresholdPaving`, `sStar` on a sample's
  depth-D count table (`thresholdInternal` also on any canonical table, its generic count function); outputs
  `{table}`, `{internal}`, `{condG}`, `{splits}`, `{leaves}`. No refusal. Its off-setting tables hold codes at depth D
  or deeper only: a code shallower than D is halved past the root to the code `0` (the Defs' setting paragraph),
  which S5 cannot carry.
- `merge.json` (MergeRun): `walk` (refusals `CountBelowOne`, `AboveDepthLimit`, `NotInOrder`), `driver` (refusal
  `NotAntichain`), `localThenDriver` over subtree and range groupings, safe (Cor-Safe (a), (b)) or unsafe (`off`), the
  sharp example after Cor-Safe among the edges, `thresholdLeaves`; outputs `{emitted, outputs}`, `{outputs}`,
  `{leaves}`.
- `seb.json` (SEBQueue): `psiD`, `maxLeaf`, `pqRun` (its split nodes `pqSplits` and state `pqState`), `pqThreshold`,
  each queue at the priority `ψ_D` of its depth cap and count table (`psiD dD t`, SEBTreeMC's), `countCrit`, and
  `sebRun` (its path `sebSplits` and terminal state `sebTerminal`), the three examples of the Defs' FINDINGS among the
  edges; outputs `{priority}`, `{leaf}` (`null` on no leaf), `{path, splits}` (a run: the split nodes in the order
  split, the state's internal nodes), `{threshold}`, `{countCrit}`. No refusal. Its off-setting cases: `sebRun` at the
  leaf cap `0` (Dfn-SEB's `mbar ≥ 1`) or on a table at mixed depths (no sample's depth-D table: Lem-SEB's setting),
  `countCrit` at a set not closed under parents or on a table that is not canonical (`countCrit_enc`'s).

L1's refusals are one type, `L1Refusal`, with its `VectorRefusal` instance: sortAntichain's nested pair, mkPaving's
`none`, and MergeRun's strings, each to its own constructor, the detail its text. MergeRun's one other string, raiseAt's
"no raising for ...", which the Statements' `walk_error_cases` says never occurs on valid codes, is `NoRaising`.

A non-module file: a plain `import` gives the exe the C modules' code. The declarations name the C's through their
namespaces (`CountTables.normalize`, `Pavings.sortLR`, `Thresholds.sStar`, `MergeRun.walk`, `SEBQueue.sebRun`) and L0's
numbers as `Numbers.*`, never opened (its `Dyadic` beside the core's, the Defs module's name note).
-/

namespace ProveDog.Vectors.L1VectorSpec

open Lean (Json)
open ProveDog.Vectors.Harness
open ProveDog.RegularPaving
open ProveDog.DecisionTheory.L1MDE

/-- The seed of L1's vectors (the level's `provenance.seed`); each file draws from its own seed beside it. -/
def l1Seed : ℕ := 20261211

/-- `count-tables.json`'s seed. -/
def ctSeed : ℕ := l1Seed

/-- `pavings.json`'s seed. -/
def pvSeed : ℕ := l1Seed + 1

/-- `thresholds.json`'s seed. -/
def thSeed : ℕ := l1Seed + 2

/-- `merge.json`'s seed. -/
def mgSeed : ℕ := l1Seed + 3

/-- `seb.json`'s seed. -/
def sbSeed : ℕ := l1Seed + 4

/-! ### L1's refusals -/

/-- L1's refusals, one constructor per refusal of its C: `sortAntichain`'s first nested pair (outer, inner),
`mkPaving`'s `none`, and MergeRun's refusal strings. -/
inductive L1Refusal where
  | NestedPair (outer inner : Numbers.HeapCode)
  | NotClosed
  | CountBelowOne
  | AboveDepthLimit
  | NotInOrder
  | NotAntichain
  | NoRaising (msg : String)
  deriving DecidableEq, Repr

/-- L1's refusal kind: its constructor's name. -/
def l1RefusalKind : L1Refusal → String
  | .NestedPair _ _ => "NestedPair"
  | .NotClosed => "NotClosed"
  | .CountBelowOne => "CountBelowOne"
  | .AboveDepthLimit => "AboveDepthLimit"
  | .NotInOrder => "NotInOrder"
  | .NotAntichain => "NotAntichain"
  | .NoRaising _ => "NoRaising"

/-- L1's refusal detail: MergeRun's own strings verbatim, the two smart constructors' in words. -/
def l1RefusalDetail : L1Refusal → String
  | .NestedPair a b =>
      s!"sortAntichain: the cell {a.val} is at or above the cell {b.val} (a repeated cell is nested in itself)"
  | .NotClosed => "mkPaving: the nodes are not closed under taking parents, so no paving has them as its internal nodes"
  | .CountBelowOne => "an atom with count below 1"
  | .AboveDepthLimit => "an atom above the depth limit"
  | .NotInOrder => "the atoms are not an antichain in left-right order"
  | .NotAntichain => "the collected outputs are not an antichain (an unsafe depth limit)"
  | .NoRaising m => m

/-- L1's refusals, as the vectors write them. -/
instance : VectorRefusal L1Refusal := ⟨l1RefusalKind, l1RefusalDetail⟩

/-- MergeRun's refusal string as its constructor: each of its four tests by its text, any other string (raiseAt's
"no raising for ...") as `NoRaising`. -/
def ofMergeRefusal (msg : String) : L1Refusal :=
  match msg with
  | "an atom with count below 1" => .CountBelowOne
  | "an atom above the depth limit" => .AboveDepthLimit
  | "the atoms are not an antichain in left-right order" => .NotInOrder
  | "the collected outputs are not an antichain (an unsafe depth limit)" => .NotAntichain
  | m => .NoRaising m

/-- A MergeRun result, its refusal string read as L1's refusal. -/
def mergeRefused {α : Type} : Except String α → Except L1Refusal α
  | .ok a => .ok a
  | .error m => .error (ofMergeRefusal m)

/-- A `sortAntichain` result, its nested pair read as L1's refusal. -/
def nestedRefused {α : Type} : Except (Numbers.HeapCode × Numbers.HeapCode) α → Except L1Refusal α
  | .ok a => .ok a
  | .error ab => .error (.NestedPair ab.1 ab.2)

/-- A `mkPaving` result, its `none` read as L1's refusal. -/
def closedRefused : Option Pavings.Paving → Except L1Refusal Pavings.Paving
  | some p => .ok p
  | none => .error .NotClosed

/-! ### The cases of a file -/

/-- `caseJ` at L1's refusal type, so a case whose outcome is built from `.ok` alone still names it. -/
def caseL1 (cid : String) (input : Except String JValue) (result : Except L1Refusal (Except String JValue)) :
    Except String JValue :=
  caseJ cid input result

/-- Each element with its index, from `i`. -/
def numberFrom {α : Type} : ℕ → List α → List (ℕ × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: numberFrom (i + 1) xs

/-- A file's cases (sec. 4.1, `caseJ id (xInEnc i) (xEnc <$> xRun i)`): each tagged input, numbered across the file
from `0`, with the id `<kind>-<tag>-<index>` and the C function's outcome. -/
def l1Cases {α β : Type} (kind : α → String) (inEnc : α → Except String JValue) (run : α → Except L1Refusal β)
    (enc : β → Except String JValue) (inputs : List (String × α)) : List (Except String JValue) :=
  (numberFrom 0 inputs).map fun (ix : ℕ × String × α) =>
    caseL1 s!"{kind ix.2.2}-{ix.2.1}-{ix.1}" (inEnc ix.2.2) (enc <$> run ix.2.2)

/-- The input field naming the function. -/
def kindKV (k : String) : String × Except String JValue := ("kind", .ok (.str k))

/-- The first of `keys` the object `o` holds, with its value: the shape of an output. -/
def firstKey (o : Json) : List String → Except String (String × Json)
  | [] => throw "an output of no known shape"
  | k :: ks =>
      match o.getObjVal? k with
      | .ok v => pure (k, v)
      | .error _ => firstKey o ks

/-! ### L1's values, encoded and read (heap codes at least `1`, counts natural) -/

/-- A list of heap codes, each a decimal string. -/
def codesJ (cs : List Numbers.HeapCode) : JValue := .arr (cs.map heapCodeJ)

/-- A list of heap codes, each at least `1`. -/
def codesOf (j : Json) : Except String (List Numbers.HeapCode) := do
  (← arrOf j).mapM heapCodeOf

/-- A `(heap code, count)` pair as `[code, count]`, both decimal strings. -/
def pairJ (e : Numbers.HeapCode × ℕ) : JValue := .arr [heapCodeJ e.1, integerJ (e.2 : ℤ)]

/-- A list of pairs: a count table's entries, an atom list, a valued support. -/
def pairsJ (l : List (Numbers.HeapCode × ℕ)) : JValue := .arr (l.map pairJ)

/-- A pair `[code, count]`: a heap code at least `1`, a natural number. -/
def pairOf (j : Json) : Except String (Numbers.HeapCode × ℕ) := do
  match ← arrOf j with
  | [c, n] => pure (← heapCodeOf c, ← natStrOf n)
  | _ => throw "a pair is [code, count]"

/-- A list of pairs, in its order. -/
def pairsOf (j : Json) : Except String (List (Numbers.HeapCode × ℕ)) := do
  (← arrOf j).mapM pairOf

/-- A count table, its entries in their order. -/
def tableJ (t : CountTables.CountTable) : JValue := pairsJ t.entries

/-- A count table from its entries, as listed: canonical or not, its codes at least `1`. -/
def tableOf (j : Json) : Except String CountTables.CountTable := do
  pure (CountTables.CountTable.mk (← pairsOf j))

/-- A grouping of atoms into partitions, each an atom list. -/
def partsJ (ps : List (List MergeRun.Atom)) : JValue := .arr (ps.map pairsJ)

/-- A grouping of atoms into partitions. -/
def partsOf (j : Json) : Except String (List (List MergeRun.Atom)) := do
  (← arrOf j).mapM pairsOf

/-- A list of codes changed: its first code raised by one (still a heap code), or the root added to an empty list. -/
def codesAlt (v : Json) : Except String (List Json) := do
  match ← bumpFirst v with
  | some v' => pure [v']
  | none => pure [Json.arr #[Json.str "1"]]

/-- A pair `[code, count]` with its count raised by one. -/
def pairBump (p : Json) : Except String Json := do
  match ← arrOf p with
  | [c, n] => pure (Json.arr #[c, ← plusOne n])
  | _ => throw "a pair is [code, count]"

/-- A list of pairs changed: its first pair's count raised by one, or the pair `[1, 1]` added to an empty list. -/
def pairsAlt (v : Json) : Except String (List Json) := do
  match ← arrOf v with
  | p :: ps => pure [Json.arr ((← pairBump p) :: ps).toArray]
  | [] => pure [Json.arr #[Json.arr #[Json.str "1", Json.str "1"]]]

/-! ### The edge cases' literals -/

/-- A heap code from its natural number (each literal at least `1`). -/
def hc (n : ℕ) : Numbers.HeapCode := Numbers.HeapCode.mk n

/-- Heap codes from their natural numbers. -/
def hcs (ns : List ℕ) : List Numbers.HeapCode := ns.map hc

/-- `(heap code, count)` pairs from natural numbers, in their order. -/
def prs (ps : List (ℕ × ℕ)) : List (Numbers.HeapCode × ℕ) := ps.map fun (p : ℕ × ℕ) => (hc p.1, p.2)

/-- A count table with the given entries, as listed (canonical only if they are). -/
def tbl (ps : List (ℕ × ℕ)) : CountTables.CountTable := CountTables.CountTable.mk (prs ps)

/-- A paving with the given internal nodes, as listed. -/
def pav (ns : List ℕ) : Pavings.Paving := Pavings.Paving.mk (hcs ns)

/-- An antichain with the given cells, as listed. -/
def ach (ns : List ℕ) : Pavings.Antichain := Pavings.Antichain.mk (hcs ns)

/-! ### The seeded draws (the harness's SplitMix64, each draw returning the next state) -/

/-- A code of depth `d`, uniform: `2^d + below (2^d)`. -/
def drawCodeAt (g : SplitMix64) (d : ℕ) : Numbers.HeapCode × SplitMix64 :=
  let (j, g1) := g.below (2 ^ d)
  (Numbers.HeapCode.mk (2 ^ d + j), g1)

/-- `n` codes of depth `d` below the node `r` (of depth at most `d`), each uniform among its depth-`d` descendants. -/
def drawBelow (g : SplitMix64) (r : Numbers.HeapCode) (d : ℕ) : ℕ → List Numbers.HeapCode × SplitMix64
  | 0 => ([], g)
  | n + 1 =>
      let (j, g1) := g.below (2 ^ (d - Numbers.codeDepth r))
      let rest := drawBelow g1 r d n
      (Numbers.HeapCode.mk (r.val * 2 ^ (d - Numbers.codeDepth r) + j) :: rest.1, rest.2)

/-- `n` codes, each at a uniform depth at most `dmax`. -/
def drawCodesUpTo (g : SplitMix64) (dmax : ℕ) : ℕ → List Numbers.HeapCode × SplitMix64
  | 0 => ([], g)
  | n + 1 =>
      let (d, g1) := g.below (dmax + 1)
      let (c, g2) := drawCodeAt g1 d
      let rest := drawCodesUpTo g2 dmax n
      (c :: rest.1, rest.2)

/-- A sample's depth-`d` labels, repeats kept: `n` points in one cluster (below a node drawn at a uniform depth at most
`d`), then `m` points uniform at depth `d`. -/
def drawSample (g : SplitMix64) (d n m : ℕ) : List Numbers.HeapCode × SplitMix64 :=
  let (h, g1) := g.below (d + 1)
  let (r, g2) := drawCodeAt g1 h
  let (xs, g3) := drawBelow g2 r d n
  let (ys, g4) := drawBelow g3 Numbers.rootCode d m
  (xs ++ ys, g4)

/-- Each code kept with probability 2/3, in order. -/
def keepSome (g : SplitMix64) : List Numbers.HeapCode → List Numbers.HeapCode × SplitMix64
  | [] => ([], g)
  | c :: cs =>
      let (b, g1) := g.below 3
      let rest := keepSome g1 cs
      ((if b == 0 then rest.1 else c :: rest.1), rest.2)

/-- An antichain in left-right order: some of the leaves of the paving whose internal nodes are the strict ancestors of
`k` codes of depth at most `dmax` (Pavings' `pavingLeaves` of `pavingOf`, a covering antichain in left-right order). -/
def drawAntichain (g : SplitMix64) (dmax k : ℕ) : List Numbers.HeapCode × SplitMix64 :=
  let (cs, g1) := drawCodesUpTo g dmax k
  keepSome g1 (Pavings.pavingLeaves (Pavings.pavingOf cs))

/-- Each code with a count `lo + below span`. -/
def drawCounts (g : SplitMix64) (lo span : ℕ) :
    List Numbers.HeapCode → List (Numbers.HeapCode × ℕ) × SplitMix64
  | [] => ([], g)
  | c :: cs =>
      let (k, g1) := g.below span
      let rest := drawCounts g1 lo span cs
      ((c, lo + k) :: rest.1, rest.2)

/-- A canonical table of up to nine codes at mixed depths at most `6`, each count `1` to `4` before summing. -/
def drawMixedTable (g : SplitMix64) : CountTables.CountTable × SplitMix64 :=
  let (k, g1) := g.below 10
  let (cs, g2) := drawCodesUpTo g1 6 k
  let (ps, g3) := drawCounts g2 1 4 cs
  (CountTables.normalize ps, g3)

/-- A list rotated left by `k` (unchanged when `k` is at least its length). -/
def rotateBy {α : Type} (k : ℕ) (l : List α) : List α := l.drop k ++ l.take k

/-- The least depth of a list of codes, `0` when empty. -/
def minDepth : List Numbers.HeapCode → ℕ
  | [] => 0
  | c :: cs => cs.foldl (fun (m : ℕ) (x : Numbers.HeapCode) => min m (Numbers.codeDepth x)) (Numbers.codeDepth c)

/-- The largest count of a list of atoms, `0` when empty. -/
def maxCount (atoms : List MergeRun.Atom) : ℕ :=
  atoms.foldl (fun (acc : ℕ) (a : MergeRun.Atom) => max acc a.2) 0

/-! ### count-tables.json -/

/-- `count-tables.json`'s inputs, one constructor per C function (CountTables). -/
inductive CtIn where
  | normalize (pairs : List (Numbers.HeapCode × ℕ))
  | countOf (codes : List Numbers.HeapCode)
  | merge (a b : CountTables.CountTable)
  | coarsen (k : ℕ) (t : CountTables.CountTable)
  | mergeSubtree (a : Numbers.HeapCode) (t : CountTables.CountTable)
  | truncateTo (k : ℕ) (v : Numbers.HeapCode)
  | mass (t : CountTables.CountTable) (u : Numbers.HeapCode)
  | total (t : CountTables.CountTable)
  | maxCnt (t : CountTables.CountTable)
  | countAt (t : CountTables.CountTable) (v : Numbers.HeapCode)
  deriving DecidableEq, Repr

/-- The function a `count-tables.json` input calls. -/
def ctKind : CtIn → String
  | .normalize _ => "normalize"
  | .countOf _ => "countOf"
  | .merge _ _ => "merge"
  | .coarsen _ _ => "coarsen"
  | .mergeSubtree _ _ => "mergeSubtree"
  | .truncateTo _ _ => "truncateTo"
  | .mass _ _ => "mass"
  | .total _ => "total"
  | .maxCnt _ => "maxCnt"
  | .countAt _ _ => "countAt"

/-- A `count-tables.json` input's canonical encoding. -/
def ctInEnc (x : CtIn) : Except String JValue :=
  match x with
  | .normalize ps => objJ [kindKV (ctKind x), ("pairs", .ok (pairsJ ps))]
  | .countOf cs => objJ [kindKV (ctKind x), ("codes", .ok (codesJ cs))]
  | .merge a b => objJ [kindKV (ctKind x), ("a", .ok (tableJ a)), ("b", .ok (tableJ b))]
  | .coarsen k t => objJ [kindKV (ctKind x), ("depth", numJ (k : ℤ)), ("table", .ok (tableJ t))]
  | .mergeSubtree a t => objJ [kindKV (ctKind x), ("at", .ok (heapCodeJ a)), ("table", .ok (tableJ t))]
  | .truncateTo k v => objJ [kindKV (ctKind x), ("code", .ok (heapCodeJ v)), ("depth", numJ (k : ℤ))]
  | .mass t u => objJ [kindKV (ctKind x), ("node", .ok (heapCodeJ u)), ("table", .ok (tableJ t))]
  | .total t => objJ [kindKV (ctKind x), ("table", .ok (tableJ t))]
  | .maxCnt t => objJ [kindKV (ctKind x), ("table", .ok (tableJ t))]
  | .countAt t v => objJ [kindKV (ctKind x), ("code", .ok (heapCodeJ v)), ("table", .ok (tableJ t))]

/-- A `count-tables.json` input, by its `kind`. -/
def ctInOf (i : Json) : Except String CtIn := do
  match ← strOf (← field i "kind") with
  | "normalize" => do pure (CtIn.normalize (← pairsOf (← field i "pairs")))
  | "countOf" => do pure (CtIn.countOf (← codesOf (← field i "codes")))
  | "merge" => do pure (CtIn.merge (← tableOf (← field i "a")) (← tableOf (← field i "b")))
  | "coarsen" => do pure (CtIn.coarsen (← natOf (← field i "depth")) (← tableOf (← field i "table")))
  | "mergeSubtree" => do pure (CtIn.mergeSubtree (← heapCodeOf (← field i "at")) (← tableOf (← field i "table")))
  | "truncateTo" => do pure (CtIn.truncateTo (← natOf (← field i "depth")) (← heapCodeOf (← field i "code")))
  | "mass" => do pure (CtIn.mass (← tableOf (← field i "table")) (← heapCodeOf (← field i "node")))
  | "total" => do pure (CtIn.total (← tableOf (← field i "table")))
  | "maxCnt" => do pure (CtIn.maxCnt (← tableOf (← field i "table")))
  | "countAt" => do pure (CtIn.countAt (← tableOf (← field i "table")) (← heapCodeOf (← field i "code")))
  | k => throw s!"no count-tables function {k}"

/-- `count-tables.json`'s outputs: a table, a code (`truncateTo`), or a count (`mass`, `total`, `maxCnt`,
`countAt`). -/
inductive CtOut where
  | table (t : CountTables.CountTable)
  | code (v : Numbers.HeapCode)
  | count (n : ℕ)
  deriving DecidableEq, Repr

/-- The output keys of `count-tables.json`, one per shape. -/
def ctOutKeys : List String := ["table", "code", "count"]

/-- A `count-tables.json` output, by its key. -/
def ctOutOf (o : Json) : Except String CtOut := do
  let (k, v) ← firstKey o ctOutKeys
  match k with
  | "table" => do pure (CtOut.table (← tableOf v))
  | "code" => do pure (CtOut.code (← heapCodeOf v))
  | "count" => do pure (CtOut.count (← natStrOf v))
  | _ => throw s!"a count-tables output of no known shape: {k}"

/-- A `count-tables.json` output's canonical encoding. -/
def ctEnc : CtOut → Except String JValue
  | .table t => objJ [("table", .ok (tableJ t))]
  | .code v => objJ [("code", .ok (heapCodeJ v))]
  | .count n => objJ [("count", .ok (integerJ (n : ℤ)))]

/-- A `count-tables.json` input run through its C function. -/
def ctRun : CtIn → Except L1Refusal CtOut
  | .normalize ps => .ok (.table (CountTables.normalize ps))
  | .countOf cs => .ok (.table (CountTables.countOf cs))
  | .merge a b => .ok (.table (CountTables.merge a b))
  | .coarsen k t => .ok (.table (CountTables.coarsen k t))
  | .mergeSubtree a t => .ok (.table (CountTables.mergeSubtree a t))
  | .truncateTo k v => .ok (.code (CountTables.truncateTo k v))
  | .mass t u => .ok (.count (CountTables.mass t u))
  | .total t => .ok (.count (CountTables.total t))
  | .maxCnt t => .ok (.count (CountTables.maxCnt t))
  | .countAt t v => .ok (.count (CountTables.countAt t v))

/-- A `count-tables.json` output changed: a table's first count raised (a pair added to the empty table), the code or
the count raised. -/
def ctBump (o : Json) : Except String (List Json) := do
  let (k, _) ← firstKey o ctOutKeys
  match k with
  | "table" => mutations o ["table"] (fun _ v => pairsAlt v)
  | _ => mutations o [k] (fun _ v => do pure [← plusOne v])

/-- `count-tables.json`'s hand-picked cases in the setting (Dfn-Relabel: any list of pairs; `total`, `merge`,
`coarsen`, `mergeSubtree` and `mass` on any table, canonical or not, as their Statements read them). -/
def ctEdges : List CtIn :=
  [ CtIn.normalize [],
    CtIn.normalize (prs [(1, 0)]),
    CtIn.normalize (prs [(5, 2), (3, 1), (5, 3), (4, 0)]),
    CtIn.normalize (prs [(1, 1), (1, 2)]),
    CtIn.normalize (prs [(9, 1), (2, 4), (9, 0), (7, 2), (2, 1)]),
    CtIn.countOf [],
    CtIn.countOf (hcs [1]),
    CtIn.countOf (hcs [8, 9, 8, 15]),
    CtIn.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15]),
    CtIn.countOf (hcs [4, 2, 4, 1]),
    CtIn.merge (tbl []) (tbl []),
    CtIn.merge (tbl [(4, 2)]) (tbl []),
    CtIn.merge (tbl [(4, 2), (6, 1)]) (tbl [(4, 1), (7, 3)]),
    CtIn.merge (tbl [(1, 1)]) (tbl [(2, 1), (3, 1)]),
    CtIn.coarsen 0 (tbl [(8, 2), (9, 1), (15, 1)]),
    CtIn.coarsen 3 (tbl [(8, 2), (9, 1)]),
    CtIn.coarsen 1 (tbl [(3, 1), (8, 2), (9, 1), (15, 1)]),
    CtIn.coarsen 2 (tbl []),
    CtIn.coarsen 2 (tbl [(1, 3)]),
    CtIn.mergeSubtree (hc 1) (tbl [(8, 2), (9, 1), (15, 1)]),
    CtIn.mergeSubtree (hc 4) (tbl [(8, 2), (9, 1), (15, 1)]),
    CtIn.mergeSubtree (hc 16) (tbl [(8, 2)]),
    CtIn.mergeSubtree (hc 2) (tbl []),
    CtIn.truncateTo 0 (hc 13),
    CtIn.truncateTo 2 (hc 13),
    CtIn.truncateTo 5 (hc 13),
    CtIn.truncateTo 0 (hc 1),
    CtIn.truncateTo 3 (hc 13),
    CtIn.mass (tbl [(8, 2), (9, 1), (15, 1)]) (hc 1),
    CtIn.mass (tbl [(8, 2), (9, 1), (15, 1)]) (hc 4),
    CtIn.mass (tbl [(8, 2), (9, 1), (15, 1)]) (hc 16),
    CtIn.mass (tbl []) (hc 1),
    CtIn.mass (tbl [(2, 3), (12, 1)]) (hc 3),
    CtIn.total (tbl []),
    CtIn.total (tbl [(8, 2), (9, 1), (15, 1)]),
    CtIn.maxCnt (tbl []),
    CtIn.maxCnt (tbl [(8, 2), (9, 1), (15, 1)]),
    CtIn.countAt (tbl [(8, 2), (9, 1)]) (hc 9),
    CtIn.countAt (tbl [(8, 2), (9, 1)]) (hc 10),
    CtIn.countAt (tbl []) (hc 1),
    CtIn.total (tbl [(5, 1), (3, 0), (5, 2)]),
    CtIn.merge (tbl [(5, 1), (3, 2), (5, 1)]) (tbl [(3, 0)]),
    CtIn.mass (tbl [(8, 1), (8, 1)]) (hc 4),
    CtIn.coarsen 1 (tbl [(9, 1), (8, 0), (8, 2)]),
    CtIn.mergeSubtree (hc 2) (tbl [(5, 1), (4, 2), (5, 0)]) ]

/-- `count-tables.json`'s off-setting cases: `countAt` and `maxCnt` on tables that are not canonical, where their
Statements (`countAt_enc`, `maxCnt_enc`) need canonicity; C reads the first pair at a code, not the sum. -/
def ctOffs : List CtIn :=
  [ CtIn.countAt (tbl [(5, 1), (5, 2)]) (hc 5),
    CtIn.maxCnt (tbl [(5, 1), (5, 2)]),
    CtIn.countAt (tbl [(7, 2), (3, 1), (7, 4)]) (hc 7) ]

/-- One seeded `count-tables.json` case, its function by `j` modulo 10: tables of a sample at one depth (`countOf`)
and canonical tables at mixed depths, raw pairs with repeats and zero counts for `normalize`. -/
def ctDraw (g : SplitMix64) (j : ℕ) : (String × CtIn) × SplitMix64 :=
  let (d, g1) := g.below 7
  let (n, g2) := g1.below 13
  let (m, g3) := g2.below 5
  let (xs, g4) := drawSample g3 d n m
  let (mt, g5) := drawMixedTable g4
  let (mt2, g6) := drawMixedTable g5
  let (k, g7) := g6.below 7
  let (dc, g8) := g7.below 9
  let (c, g9) := drawCodeAt g8 dc
  let (rs, g10) := drawCodesUpTo g9 4 8
  let (ps, g11) := drawCounts g10 0 4 rs
  let (i, g12) := g11.below (mt.entries.length + 1)
  let v := if i < mt.entries.length then (mt.entries.getD i (Numbers.rootCode, 0)).1 else c
  let x : CtIn :=
    (match j % 10 with
    | 0 => CtIn.normalize ps
    | 1 => CtIn.countOf xs
    | 2 => CtIn.merge (CountTables.countOf xs) mt
    | 3 => CtIn.coarsen k mt
    | 4 => CtIn.mergeSubtree (CountTables.truncateTo (k % 4) v) mt
    | 5 => CtIn.truncateTo k c
    | 6 => CtIn.mass mt (CountTables.truncateTo k v)
    | 7 => CtIn.total (CountTables.countOf xs)
    | 8 => CtIn.maxCnt mt2
    | _ => CtIn.countAt mt v)
  (("seed", x), g12)

/-- `n` seeded `count-tables.json` cases from `j` on. -/
def ctSeeded (g : SplitMix64) (j : ℕ) : ℕ → List (String × CtIn)
  | 0 => []
  | n + 1 =>
      let (x, g1) := ctDraw g j
      x :: ctSeeded g1 (j + 1) n

/-- `count-tables.json`'s inputs: the edges, the off-setting cases, then 60 seeded ones. -/
def ctInputs (seed : ℕ) : List (String × CtIn) :=
  ctEdges.map (fun (x : CtIn) => ("edge", x)) ++ ctOffs.map (fun (x : CtIn) => ("off", x)) ++
    ctSeeded (SplitMix64.ofSeed seed) 0 60

/-! ### pavings.json -/

/-- `pavings.json`'s inputs, one constructor per C function (Pavings); `mrpOperate`'s operation is `ℕ` addition. -/
inductive PvIn where
  | lrKey (c : Numbers.HeapCode)
  | sortLR (cs : List Numbers.HeapCode)
  | sortAntichain (cs : List Numbers.HeapCode)
  | mkPaving (nodes : List Numbers.HeapCode)
  | pavingLeaves (p : Pavings.Paving)
  | pavingUnion (p q : Pavings.Paving)
  | rpUnion (a b : List Numbers.HeapCode)
  | mrpOperate (base : ℕ) (m1 m2 : List (Numbers.HeapCode × ℕ))
  | minimalCompletion (a : Pavings.Antichain)
  | refines (finer coarser : List Numbers.HeapCode)
  | subtreeAt (cells : List Numbers.HeapCode) (u : Numbers.HeapCode)
  deriving DecidableEq, Repr

/-- The function a `pavings.json` input calls. -/
def pvKind : PvIn → String
  | .lrKey _ => "lrKey"
  | .sortLR _ => "sortLR"
  | .sortAntichain _ => "sortAntichain"
  | .mkPaving _ => "mkPaving"
  | .pavingLeaves _ => "pavingLeaves"
  | .pavingUnion _ _ => "pavingUnion"
  | .rpUnion _ _ => "rpUnion"
  | .mrpOperate _ _ _ => "mrpOperate"
  | .minimalCompletion _ => "minimalCompletion"
  | .refines _ _ => "refines"
  | .subtreeAt _ _ => "subtreeAt"

/-- A `pavings.json` input's canonical encoding. -/
def pvInEnc (x : PvIn) : Except String JValue :=
  match x with
  | .lrKey c => objJ [kindKV (pvKind x), ("code", .ok (heapCodeJ c))]
  | .sortLR cs => objJ [kindKV (pvKind x), ("codes", .ok (codesJ cs))]
  | .sortAntichain cs => objJ [kindKV (pvKind x), ("codes", .ok (codesJ cs))]
  | .mkPaving ns => objJ [kindKV (pvKind x), ("nodes", .ok (codesJ ns))]
  | .pavingLeaves p => objJ [kindKV (pvKind x), ("splits", .ok (codesJ p.splits))]
  | .pavingUnion p q => objJ [kindKV (pvKind x), ("p", .ok (codesJ p.splits)), ("q", .ok (codesJ q.splits))]
  | .rpUnion a b => objJ [kindKV (pvKind x), ("a", .ok (codesJ a)), ("b", .ok (codesJ b))]
  | .mrpOperate base m1 m2 =>
      objJ [kindKV (pvKind x), ("base", .ok (integerJ (base : ℤ))), ("m1", .ok (pairsJ m1)), ("m2", .ok (pairsJ m2))]
  | .minimalCompletion a => objJ [kindKV (pvKind x), ("cells", .ok (codesJ a.cells))]
  | .refines f c => objJ [kindKV (pvKind x), ("coarser", .ok (codesJ c)), ("finer", .ok (codesJ f))]
  | .subtreeAt cells u => objJ [kindKV (pvKind x), ("cells", .ok (codesJ cells)), ("node", .ok (heapCodeJ u))]

/-- A `pavings.json` input, by its `kind`. -/
def pvInOf (i : Json) : Except String PvIn := do
  match ← strOf (← field i "kind") with
  | "lrKey" => do pure (PvIn.lrKey (← heapCodeOf (← field i "code")))
  | "sortLR" => do pure (PvIn.sortLR (← codesOf (← field i "codes")))
  | "sortAntichain" => do pure (PvIn.sortAntichain (← codesOf (← field i "codes")))
  | "mkPaving" => do pure (PvIn.mkPaving (← codesOf (← field i "nodes")))
  | "pavingLeaves" => do pure (PvIn.pavingLeaves (Pavings.Paving.mk (← codesOf (← field i "splits"))))
  | "pavingUnion" => do
      pure (PvIn.pavingUnion (Pavings.Paving.mk (← codesOf (← field i "p")))
        (Pavings.Paving.mk (← codesOf (← field i "q"))))
  | "rpUnion" => do pure (PvIn.rpUnion (← codesOf (← field i "a")) (← codesOf (← field i "b")))
  | "mrpOperate" => do
      pure (PvIn.mrpOperate (← natStrOf (← field i "base")) (← pairsOf (← field i "m1")) (← pairsOf (← field i "m2")))
  | "minimalCompletion" => do pure (PvIn.minimalCompletion (Pavings.Antichain.mk (← codesOf (← field i "cells"))))
  | "refines" => do pure (PvIn.refines (← codesOf (← field i "finer")) (← codesOf (← field i "coarser")))
  | "subtreeAt" => do pure (PvIn.subtreeAt (← codesOf (← field i "cells")) (← heapCodeOf (← field i "node")))
  | k => throw s!"no pavings function {k}"

/-- `pavings.json`'s outputs: `lrKey`'s key as a dyadic (`none` were it no dyadic), `sortLR`'s list, an antichain
(`sortAntichain`, `minimalCompletion`), a paving (`mkPaving`, `pavingUnion`), `pavingLeaves`' leaves, `rpUnion`'s
cells, `mrpOperate`'s valued cells, `refines`' answer, `subtreeAt`'s interval. -/
inductive PvOut where
  | key (d : Option Numbers.Dyadic)
  | sorted (cs : List Numbers.HeapCode)
  | cells (a : Pavings.Antichain)
  | splits (p : Pavings.Paving)
  | leaves (cs : List Numbers.HeapCode)
  | union (cs : List Numbers.HeapCode)
  | values (vs : List (Numbers.HeapCode × ℕ))
  | refines (b : Bool)
  | interval (lo up : ℕ)
  deriving DecidableEq, Repr

/-- A dyadic, or `null` for none (L0's `numbers.json` reads its `dyadic` so). -/
def optDyadicOf (v : Json) : Except String (Option Numbers.Dyadic) :=
  match v with
  | Json.null => pure none
  | _ => do pure (some (← dyadicOf v))

/-- The output keys of `pavings.json`, one per shape (`lo` with `up` for the interval). -/
def pvOutKeys : List String := ["key", "sorted", "cells", "splits", "leaves", "union", "values", "refines", "lo"]

/-- A `pavings.json` output, by its key. -/
def pvOutOf (o : Json) : Except String PvOut := do
  let (k, v) ← firstKey o pvOutKeys
  match k with
  | "key" => do pure (PvOut.key (← optDyadicOf v))
  | "sorted" => do pure (PvOut.sorted (← codesOf v))
  | "cells" => do pure (PvOut.cells (Pavings.Antichain.mk (← codesOf v)))
  | "splits" => do pure (PvOut.splits (Pavings.Paving.mk (← codesOf v)))
  | "leaves" => do pure (PvOut.leaves (← codesOf v))
  | "union" => do pure (PvOut.union (← codesOf v))
  | "values" => do pure (PvOut.values (← pairsOf v))
  | "refines" => do pure (PvOut.refines (← boolOf v))
  | "lo" => do pure (PvOut.interval (← natStrOf v) (← natStrOf (← field o "up")))
  | _ => throw s!"a pavings output of no known shape: {k}"

/-- A `pavings.json` output's canonical encoding. -/
def pvEnc : PvOut → Except String JValue
  | .key (some d) => objJ [("key", dyadicJ d)]
  | .key none => objJ [("key", .ok .null)]
  | .sorted cs => objJ [("sorted", .ok (codesJ cs))]
  | .cells a => objJ [("cells", .ok (codesJ a.cells))]
  | .splits p => objJ [("splits", .ok (codesJ p.splits))]
  | .leaves cs => objJ [("leaves", .ok (codesJ cs))]
  | .union cs => objJ [("union", .ok (codesJ cs))]
  | .values vs => objJ [("values", .ok (pairsJ vs))]
  | .refines b => objJ [("refines", .ok (.bool b))]
  | .interval lo up => objJ [("lo", .ok (integerJ (lo : ℤ))), ("up", .ok (integerJ (up : ℤ)))]

/-- A `pavings.json` input run through its C function. -/
def pvRun : PvIn → Except L1Refusal PvOut
  | .lrKey c => .ok (.key (Numbers.rationalToDyadic (Pavings.lrKey c)))
  | .sortLR cs => .ok (.sorted (Pavings.sortLR cs))
  | .sortAntichain cs => PvOut.cells <$> nestedRefused (Pavings.sortAntichain cs)
  | .mkPaving ns => PvOut.splits <$> closedRefused (Pavings.mkPaving ns)
  | .pavingLeaves p => .ok (.leaves (Pavings.pavingLeaves p))
  | .pavingUnion p q => .ok (.splits (Pavings.pavingUnion p q))
  | .rpUnion a b => .ok (.union (Pavings.rpUnion a b))
  | .mrpOperate base m1 m2 => .ok (.values (Pavings.mrpOperate (fun (x y : ℕ) => x + y) base m1 m2))
  | .minimalCompletion a => .ok (.cells (Pavings.minimalCompletion a))
  | .refines f c => .ok (.refines (Pavings.refines f c))
  | .subtreeAt cells u => .ok (.interval (Pavings.subtreeAt cells u).1 (Pavings.subtreeAt cells u).2)

/-- A `pavings.json` output changed, one field at a time: the key plus one (a null key made 0), a list's first code
raised (the root added to an empty list), the first value raised, the answer negated, an end of the interval raised. -/
def pvBump (o : Json) : Except String (List Json) := do
  let (k, _) ← firstKey o pvOutKeys
  match k with
  | "key" =>
      mutations o ["key"] (fun _ v =>
        match v with
        | Json.null => pure [Json.mkObj [("k", Json.str "0"), ("m", Json.str "0")]]
        | _ => do pure [← plusOneD v])
  | "values" => mutations o ["values"] (fun _ v => pairsAlt v)
  | "refines" => mutations o ["refines"] (fun _ v => do pure [← negB v])
  | "lo" => mutations o ["lo", "up"] (fun _ v => do pure [← plusOne v])
  | _ => mutations o [k] (fun _ v => codesAlt v)

/-- `pavings.json`'s hand-picked cases in the setting: antichains for `sortLR`, the smart constructors on any codes
(their refusals included), canonical pavings, antichain supports for `mrpOperate`, any lists for `rpUnion` and
`refines` (their Statements need no antichain), sorted antichains for `subtreeAt` (equal entries adjacent allowed). -/
def pvEdges : List PvIn :=
  [ PvIn.lrKey (hc 1),
    PvIn.lrKey (hc 2),
    PvIn.lrKey (hc 3),
    PvIn.lrKey (hc 13),
    PvIn.lrKey (hc 255),
    PvIn.sortLR [],
    PvIn.sortLR (hcs [1]),
    PvIn.sortLR (hcs [3, 4, 5]),
    PvIn.sortLR (hcs [7, 13, 8, 5]),
    PvIn.sortAntichain [],
    PvIn.sortAntichain (hcs [1]),
    PvIn.sortAntichain (hcs [3, 5, 4]),
    PvIn.sortAntichain (hcs [7, 13, 8, 5]),
    PvIn.sortAntichain (hcs [2, 5]),
    PvIn.sortAntichain (hcs [3, 3]),
    PvIn.sortAntichain (hcs [6, 13, 2]),
    PvIn.sortAntichain (hcs [1, 9]),
    PvIn.mkPaving [],
    PvIn.mkPaving (hcs [1]),
    PvIn.mkPaving (hcs [2, 1, 4]),
    PvIn.mkPaving (hcs [1, 1, 3]),
    PvIn.mkPaving (hcs [2]),
    PvIn.mkPaving (hcs [1, 4]),
    PvIn.pavingLeaves (pav []),
    PvIn.pavingLeaves (pav [1]),
    PvIn.pavingLeaves (pav [1, 2, 4]),
    PvIn.pavingLeaves (pav [1, 2, 3, 4, 5, 6, 7]),
    PvIn.pavingUnion (pav []) (pav []),
    PvIn.pavingUnion (pav [1]) (pav []),
    PvIn.pavingUnion (pav [1, 2]) (pav [1, 3, 6]),
    PvIn.rpUnion [] [],
    PvIn.rpUnion (hcs [1]) [],
    PvIn.rpUnion (hcs [4]) (hcs [3]),
    PvIn.rpUnion (hcs [2]) (hcs [4]),
    PvIn.rpUnion (hcs [8, 13]) (hcs [5]),
    PvIn.rpUnion (hcs [4, 5]) (hcs [4, 5]),
    PvIn.mrpOperate 0 [] [],
    PvIn.mrpOperate 0 (prs [(2, 3)]) (prs [(3, 4)]),
    PvIn.mrpOperate 7 (prs [(2, 1)]) (prs [(4, 5)]),
    PvIn.mrpOperate 0 (prs [(1, 2)]) (prs [(4, 1), (5, 3)]),
    PvIn.minimalCompletion (ach []),
    PvIn.minimalCompletion (ach [1]),
    PvIn.minimalCompletion (ach [4]),
    PvIn.minimalCompletion (ach [8, 13]),
    PvIn.refines [] [],
    PvIn.refines (hcs [4, 5]) (hcs [2]),
    PvIn.refines (hcs [4, 3]) (hcs [2]),
    PvIn.refines [] (hcs [1]),
    PvIn.refines (hcs [1]) [],
    PvIn.refines (hcs [2]) (hcs [4]),
    PvIn.subtreeAt [] (hc 1),
    PvIn.subtreeAt (hcs [4, 5, 3]) (hc 2),
    PvIn.subtreeAt (hcs [4, 5, 3]) (hc 3),
    PvIn.subtreeAt (hcs [4, 5, 3]) (hc 1),
    PvIn.subtreeAt (hcs [4, 5]) (hc 3),
    PvIn.subtreeAt (hcs [4, 4, 5]) (hc 2),
    PvIn.subtreeAt (hcs [8, 9, 5, 12, 13, 7]) (hc 6) ]

/-- `pavings.json`'s off-setting cases: `sortLR` on nested codes (equal keys keep their order: Lem-Order (b) is about
antichains), `pavingLeaves` of a set not closed under parents, `minimalCompletion` of a nested list, `subtreeAt` on an
unsorted list and at a node strictly below a cell (Lem-Order (c)'s hypotheses fail), `mrpOperate` on a nested support
(Dfn-Sparse fails: `valueAt` takes the first listed leaf). -/
def pvOffs : List PvIn :=
  [ PvIn.sortLR (hcs [4, 2]),
    PvIn.sortLR (hcs [9, 2, 3]),
    PvIn.pavingLeaves (pav [2]),
    PvIn.minimalCompletion (ach [4, 2]),
    PvIn.subtreeAt (hcs [3, 4, 5]) (hc 2),
    PvIn.subtreeAt (hcs [4, 5, 3]) (hc 8),
    PvIn.mrpOperate 0 (prs [(2, 1), (4, 2)]) [] ]

/-- `seed` when the codes are an antichain (`sortAntichain` accepts them), else `off`. -/
def antichainTag (cs : List Numbers.HeapCode) : String :=
  match Pavings.sortAntichain cs with
  | .ok _ => "seed"
  | .error _ => "off"

/-- `off` when some cell is a strict ancestor of `u` (Lem-Order (c)'s hypothesis fails), else `seed`. -/
def strictlyAboveTag (cells : List Numbers.HeapCode) (u : Numbers.HeapCode) : String :=
  if cells.any (fun (l : Numbers.HeapCode) => Numbers.isAncestorOrSelf l u && l.val != u.val) then "off" else "seed"

/-- One seeded `pavings.json` case, its function by `j` modulo 11 and its variant by `j / 11` modulo 2: antichains in
left-right order (some rotated), raw codes of depth at most 4 (which may nest), canonical pavings (`pavingOf`), values
`0` to `9`. -/
def pvDraw (g : SplitMix64) (j : ℕ) : (String × PvIn) × SplitMix64 :=
  let (k1, g1) := g.below 6
  let (a1, g2) := drawAntichain g1 6 k1
  let (k2, g3) := g2.below 6
  let (a2, g4) := drawAntichain g3 6 k2
  let (r, g5) := g4.below (a1.length + 1)
  let (dc, g6) := g5.below 9
  let (c, g7) := drawCodeAt g6 dc
  let (kc, g8) := g7.below 6
  let (cs, g9) := drawCodesUpTo g8 4 kc
  let (m1, g10) := drawCounts g9 0 10 a1
  let (m2, g11) := drawCounts g10 0 10 a2
  let (base, g12) := g11.below 4
  let (h, g13) := g12.below 7
  let alt := j / 11 % 2 == 1
  let x : String × PvIn :=
    (match j % 11 with
    | 0 => ("seed", PvIn.lrKey c)
    | 1 => if alt then (antichainTag cs, PvIn.sortLR cs) else ("seed", PvIn.sortLR (rotateBy r a1))
    | 2 => if alt then ("seed", PvIn.sortAntichain cs) else ("seed", PvIn.sortAntichain (rotateBy r a1))
    | 3 =>
        if alt then ("seed", PvIn.mkPaving (Numbers.rootCode :: cs))
        else ("seed", PvIn.mkPaving (rotateBy r (Pavings.internalOf cs ++ Pavings.internalOf a2)))
    | 4 => ("seed", PvIn.pavingLeaves (Pavings.pavingOf cs))
    | 5 => ("seed", PvIn.pavingUnion (Pavings.pavingOf cs) (Pavings.pavingOf a2))
    | 6 => ("seed", PvIn.rpUnion a1 a2)
    | 7 => ("seed", PvIn.mrpOperate base m1 m2)
    | 8 => ("seed", PvIn.minimalCompletion (Pavings.Antichain.mk a1))
    | 9 =>
        if alt then ("seed", PvIn.refines a1 a2)
        else ("seed", PvIn.refines a1 (a1.map (CountTables.truncateTo h)))
    | _ =>
        if alt then (strictlyAboveTag a1 c, PvIn.subtreeAt a1 c)
        else ("seed", PvIn.subtreeAt a1 (CountTables.truncateTo h (a1.getD r Numbers.rootCode))))
  (x, g13)

/-- `n` seeded `pavings.json` cases from `j` on. -/
def pvSeeded (g : SplitMix64) (j : ℕ) : ℕ → List (String × PvIn)
  | 0 => []
  | n + 1 =>
      let (x, g1) := pvDraw g j
      x :: pvSeeded g1 (j + 1) n

/-- `pavings.json`'s inputs: the edges, the off-setting cases, then 88 seeded ones. -/
def pvInputs (seed : ℕ) : List (String × PvIn) :=
  pvEdges.map (fun (x : PvIn) => ("edge", x)) ++ pvOffs.map (fun (x : PvIn) => ("off", x)) ++
    pvSeeded (SplitMix64.ofSeed seed) 0 88

/-! ### thresholds.json -/

/-- `thresholds.json`'s inputs, one constructor per C function (Thresholds); `thresholdInternal` takes a table of node
counts. -/
inductive ThIn where
  | nodeCounts (dD : ℕ) (t : CountTables.CountTable)
  | thresholdInternal (dD cap : ℕ) (cs : CountTables.CountTable)
  | condG (cap : ℕ) (t : CountTables.CountTable)
  | thresholdPaving (dD cap : ℕ) (t : CountTables.CountTable)
  | sStar (dD cap : ℕ) (t : CountTables.CountTable)
  deriving DecidableEq, Repr

/-- The function a `thresholds.json` input calls. -/
def thKind : ThIn → String
  | .nodeCounts _ _ => "nodeCounts"
  | .thresholdInternal _ _ _ => "thresholdInternal"
  | .condG _ _ => "condG"
  | .thresholdPaving _ _ _ => "thresholdPaving"
  | .sStar _ _ _ => "sStar"

/-- A `thresholds.json` input's canonical encoding. -/
def thInEnc (x : ThIn) : Except String JValue :=
  match x with
  | .nodeCounts dD t => objJ [kindKV (thKind x), ("depth", numJ (dD : ℤ)), ("table", .ok (tableJ t))]
  | .thresholdInternal dD cap cs =>
      objJ [kindKV (thKind x), ("cap", numJ (cap : ℤ)), ("depth", numJ (dD : ℤ)), ("table", .ok (tableJ cs))]
  | .condG cap t => objJ [kindKV (thKind x), ("cap", numJ (cap : ℤ)), ("table", .ok (tableJ t))]
  | .thresholdPaving dD cap t =>
      objJ [kindKV (thKind x), ("cap", numJ (cap : ℤ)), ("depth", numJ (dD : ℤ)), ("table", .ok (tableJ t))]
  | .sStar dD cap t =>
      objJ [kindKV (thKind x), ("cap", numJ (cap : ℤ)), ("depth", numJ (dD : ℤ)), ("table", .ok (tableJ t))]

/-- A `thresholds.json` input, by its `kind`. -/
def thInOf (i : Json) : Except String ThIn := do
  match ← strOf (← field i "kind") with
  | "nodeCounts" => do pure (ThIn.nodeCounts (← natOf (← field i "depth")) (← tableOf (← field i "table")))
  | "thresholdInternal" => do
      pure (ThIn.thresholdInternal (← natOf (← field i "depth")) (← natOf (← field i "cap"))
        (← tableOf (← field i "table")))
  | "condG" => do pure (ThIn.condG (← natOf (← field i "cap")) (← tableOf (← field i "table")))
  | "thresholdPaving" => do
      pure (ThIn.thresholdPaving (← natOf (← field i "depth")) (← natOf (← field i "cap"))
        (← tableOf (← field i "table")))
  | "sStar" => do
      pure (ThIn.sStar (← natOf (← field i "depth")) (← natOf (← field i "cap")) (← tableOf (← field i "table")))
  | k => throw s!"no thresholds function {k}"

/-- `thresholds.json`'s outputs: `nodeCounts`' table, `thresholdInternal`'s set, condition (G), `thresholdPaving`'s
paving, `sStar`'s leaves. -/
inductive ThOut where
  | table (t : CountTables.CountTable)
  | internal (cs : List Numbers.HeapCode)
  | condG (b : Bool)
  | splits (p : Pavings.Paving)
  | leaves (cs : List Numbers.HeapCode)
  deriving DecidableEq, Repr

/-- The output keys of `thresholds.json`, one per shape. -/
def thOutKeys : List String := ["table", "internal", "condG", "splits", "leaves"]

/-- A `thresholds.json` output, by its key. -/
def thOutOf (o : Json) : Except String ThOut := do
  let (k, v) ← firstKey o thOutKeys
  match k with
  | "table" => do pure (ThOut.table (← tableOf v))
  | "internal" => do pure (ThOut.internal (← codesOf v))
  | "condG" => do pure (ThOut.condG (← boolOf v))
  | "splits" => do pure (ThOut.splits (Pavings.Paving.mk (← codesOf v)))
  | "leaves" => do pure (ThOut.leaves (← codesOf v))
  | _ => throw s!"a thresholds output of no known shape: {k}"

/-- A `thresholds.json` output's canonical encoding. -/
def thEnc : ThOut → Except String JValue
  | .table t => objJ [("table", .ok (tableJ t))]
  | .internal cs => objJ [("internal", .ok (codesJ cs))]
  | .condG b => objJ [("condG", .ok (.bool b))]
  | .splits p => objJ [("splits", .ok (codesJ p.splits))]
  | .leaves cs => objJ [("leaves", .ok (codesJ cs))]

/-- A `thresholds.json` input run through its C function. -/
def thRun : ThIn → Except L1Refusal ThOut
  | .nodeCounts dD t => .ok (.table (Thresholds.nodeCounts dD t))
  | .thresholdInternal dD cap cs => .ok (.internal (Thresholds.thresholdInternal dD cap cs))
  | .condG cap t => .ok (.condG (Thresholds.condG cap t))
  | .thresholdPaving dD cap t => .ok (.splits (Thresholds.thresholdPaving dD cap t))
  | .sStar dD cap t => .ok (.leaves (Thresholds.sStar dD cap t))

/-- A `thresholds.json` output changed: a table's first count raised (a pair added to the empty table), (G) negated,
a list's first code raised (the root added to an empty list). -/
def thBump (o : Json) : Except String (List Json) := do
  let (k, _) ← firstKey o thOutKeys
  match k with
  | "table" => mutations o ["table"] (fun _ v => pairsAlt v)
  | "condG" => mutations o ["condG"] (fun _ v => do pure [← negB v])
  | _ => mutations o [k] (fun _ v => codesAlt v)

/-- `thresholds.json`'s hand-picked cases in the setting: a sample's depth-D count table (`countOf` of depth-D codes),
and for `thresholdInternal` a table of node counts (`nodeCounts`, or a canonical table of a monotone count function). -/
def thEdges : List ThIn :=
  [ ThIn.nodeCounts 0 (tbl []),
    ThIn.nodeCounts 2 (tbl []),
    ThIn.nodeCounts 0 (tbl [(1, 5)]),
    ThIn.nodeCounts 2 (CountTables.countOf (hcs [4, 5, 6])),
    ThIn.nodeCounts 3 (CountTables.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15])),
    ThIn.nodeCounts 3 (CountTables.countOf (hcs [8, 8, 8, 9, 15])),
    ThIn.thresholdInternal 2 1 (Thresholds.nodeCounts 2 (CountTables.countOf (hcs [4, 5, 6]))),
    ThIn.thresholdInternal 0 0 (tbl [(1, 5)]),
    ThIn.thresholdInternal 2 10 (Thresholds.nodeCounts 2 (CountTables.countOf (hcs [4, 5, 6]))),
    ThIn.thresholdInternal 3 0 (Thresholds.nodeCounts 3 (CountTables.countOf (hcs [8, 9, 15]))),
    ThIn.thresholdInternal 2 1 (tbl [(1, 3), (3, 2), (6, 2)]),
    ThIn.condG 1 (tbl []),
    ThIn.condG 1 (CountTables.countOf (hcs [4, 5, 5])),
    ThIn.condG 2 (CountTables.countOf (hcs [4, 5, 5])),
    ThIn.condG 0 (CountTables.countOf (hcs [4])),
    ThIn.condG 0 (tbl []),
    ThIn.thresholdPaving 2 1 (CountTables.countOf (hcs [4, 5, 6])),
    ThIn.thresholdPaving 0 0 (CountTables.countOf (hcs [1, 1, 1])),
    ThIn.thresholdPaving 3 0 (CountTables.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15])),
    ThIn.thresholdPaving 3 5 (CountTables.countOf (hcs [8, 9, 15])),
    ThIn.sStar 2 1 (CountTables.countOf (hcs [4, 5, 6])),
    ThIn.sStar 0 0 (CountTables.countOf (hcs [1, 1, 1])),
    ThIn.sStar 2 5 (tbl []),
    ThIn.sStar 3 0 (CountTables.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15])),
    ThIn.sStar 3 0 (CountTables.countOf (hcs [8])),
    ThIn.sStar 3 2 (CountTables.countOf (hcs [8, 8, 8, 9, 15])) ]

/-- `thresholds.json`'s off-setting cases: tables with codes deeper than D (never shallower, whose halving past the root
gives the code `0`), where `nodeCounts` is not the book's `#` (the Defs' setting paragraph: a deeper code coarsened
only D levels, the left-biased union keeping one level's count), and `condG` read entry by entry off depth D. -/
def thOffs : List ThIn :=
  [ ThIn.nodeCounts 1 (CountTables.countOf (hcs [8, 8, 12])),
    ThIn.nodeCounts 1 (CountTables.countOf (hcs [2, 8])),
    ThIn.nodeCounts 2 (CountTables.countOf (hcs [4, 16, 16, 16])),
    ThIn.sStar 1 0 (CountTables.countOf (hcs [2, 8])),
    ThIn.thresholdPaving 2 1 (CountTables.countOf (hcs [4, 16, 16, 16])),
    ThIn.condG 1 (CountTables.countOf (hcs [2, 8])) ]

/-- One seeded `thresholds.json` case, its function by `j` modulo 5: a sample of up to 32 points at a depth D at most
6 (a cluster and a uniform part), a count limit at most 5; `thresholdInternal` on the sample's node counts, or (one in
three) on a canonical table at mixed depths; `condG` at a count limit beside the table's largest count. -/
def thDraw (g : SplitMix64) (j : ℕ) : (String × ThIn) × SplitMix64 :=
  let (d, g1) := g.below 7
  let (n, g2) := g1.below 25
  let (m, g3) := g2.below 9
  let (xs, g4) := drawSample g3 d n m
  let t := CountTables.countOf xs
  let (cap, g5) := g4.below 6
  let (mt, g6) := drawMixedTable g5
  let x : ThIn :=
    (match j % 5 with
    | 0 => ThIn.nodeCounts d t
    | 1 =>
        if j / 5 % 3 == 2 then ThIn.thresholdInternal d cap mt
        else ThIn.thresholdInternal d cap (Thresholds.nodeCounts d t)
    | 2 => ThIn.condG (CountTables.maxCnt t + cap % 3 - 1) t
    | 3 => ThIn.thresholdPaving d cap t
    | _ => ThIn.sStar d cap t)
  (("seed", x), g6)

/-- `n` seeded `thresholds.json` cases from `j` on. -/
def thSeeded (g : SplitMix64) (j : ℕ) : ℕ → List (String × ThIn)
  | 0 => []
  | n + 1 =>
      let (x, g1) := thDraw g j
      x :: thSeeded g1 (j + 1) n

/-- `thresholds.json`'s inputs: the edges, the off-setting cases, then 60 seeded ones. -/
def thInputs (seed : ℕ) : List (String × ThIn) :=
  thEdges.map (fun (x : ThIn) => ("edge", x)) ++ thOffs.map (fun (x : ThIn) => ("off", x)) ++
    thSeeded (SplitMix64.ofSeed seed) 0 60

/-! ### merge.json -/

/-- `merge.json`'s inputs, one constructor per C function (MergeRun). -/
inductive MgIn where
  | walk (cap δ : ℕ) (atoms : List MergeRun.Atom)
  | driver (cap : ℕ) (atoms : List MergeRun.Atom)
  | localThenDriver (cap δ : ℕ) (parts : List (List MergeRun.Atom))
  | thresholdLeaves (cap : ℕ) (atoms : List MergeRun.Atom)
  deriving DecidableEq, Repr

/-- The function a `merge.json` input calls. -/
def mgKind : MgIn → String
  | .walk _ _ _ => "walk"
  | .driver _ _ => "driver"
  | .localThenDriver _ _ _ => "localThenDriver"
  | .thresholdLeaves _ _ => "thresholdLeaves"

/-- A `merge.json` input's canonical encoding. -/
def mgInEnc (x : MgIn) : Except String JValue :=
  match x with
  | .walk cap δ atoms =>
      objJ [kindKV (mgKind x), ("atoms", .ok (pairsJ atoms)), ("cap", numJ (cap : ℤ)), ("delta", numJ (δ : ℤ))]
  | .driver cap atoms => objJ [kindKV (mgKind x), ("atoms", .ok (pairsJ atoms)), ("cap", numJ (cap : ℤ))]
  | .localThenDriver cap δ parts =>
      objJ [kindKV (mgKind x), ("cap", numJ (cap : ℤ)), ("delta", numJ (δ : ℤ)), ("parts", .ok (partsJ parts))]
  | .thresholdLeaves cap atoms => objJ [kindKV (mgKind x), ("atoms", .ok (pairsJ atoms)), ("cap", numJ (cap : ℤ))]

/-- A `merge.json` input, by its `kind`. -/
def mgInOf (i : Json) : Except String MgIn := do
  match ← strOf (← field i "kind") with
  | "walk" => do
      pure (MgIn.walk (← natOf (← field i "cap")) (← natOf (← field i "delta")) (← pairsOf (← field i "atoms")))
  | "driver" => do pure (MgIn.driver (← natOf (← field i "cap")) (← pairsOf (← field i "atoms")))
  | "localThenDriver" => do
      pure (MgIn.localThenDriver (← natOf (← field i "cap")) (← natOf (← field i "delta"))
        (← partsOf (← field i "parts")))
  | "thresholdLeaves" => do pure (MgIn.thresholdLeaves (← natOf (← field i "cap")) (← pairsOf (← field i "atoms")))
  | k => throw s!"no merge function {k}"

/-- `merge.json`'s outputs: a walk's outputs and emitted subtrees, the driver's (or the distributed merge's) outputs,
`thresholdLeaves`' leaves; each with its counts. -/
inductive MgOut where
  | walked (r : MergeRun.WalkResult)
  | outputs (os : List MergeRun.Atom)
  | leaves (ls : List MergeRun.Atom)
  deriving DecidableEq, Repr

/-- The output keys of `merge.json`, one per shape (`emitted` with `outputs` for a walk). -/
def mgOutKeys : List String := ["emitted", "outputs", "leaves"]

/-- A `merge.json` output, by its key. -/
def mgOutOf (o : Json) : Except String MgOut := do
  let (k, v) ← firstKey o mgOutKeys
  match k with
  | "emitted" => do pure (MgOut.walked (MergeRun.WalkResult.mk (← pairsOf (← field o "outputs")) (← pairsOf v)))
  | "outputs" => do pure (MgOut.outputs (← pairsOf v))
  | "leaves" => do pure (MgOut.leaves (← pairsOf v))
  | _ => throw s!"a merge output of no known shape: {k}"

/-- A `merge.json` output's canonical encoding. -/
def mgEnc : MgOut → Except String JValue
  | .walked r => objJ [("emitted", .ok (pairsJ r.wEmitted)), ("outputs", .ok (pairsJ r.wOutputs))]
  | .outputs os => objJ [("outputs", .ok (pairsJ os))]
  | .leaves ls => objJ [("leaves", .ok (pairsJ ls))]

/-- A `merge.json` input run through its C function, MergeRun's refusal strings read as L1's refusals. -/
def mgRun : MgIn → Except L1Refusal MgOut
  | .walk cap δ atoms => MgOut.walked <$> mergeRefused (MergeRun.walk cap δ atoms)
  | .driver cap atoms => MgOut.outputs <$> mergeRefused (MergeRun.driver cap atoms)
  | .localThenDriver cap δ parts => MgOut.outputs <$> mergeRefused (MergeRun.localThenDriver cap δ parts)
  | .thresholdLeaves cap atoms => .ok (.leaves (MergeRun.thresholdLeaves cap atoms))

/-- A `merge.json` output changed, one field at a time: a list's first count raised (the pair `[1, 1]` added to an
empty list). -/
def mgBump (o : Json) : Except String (List Json) := do
  let (k, _) ← firstKey o mgOutKeys
  match k with
  | "emitted" => mutations o ["emitted", "outputs"] (fun _ v => pairsAlt v)
  | _ => mutations o [k] (fun _ v => pairsAlt v)

/-- `merge.json`'s hand-picked cases in the setting: the walk on antichains in left-right order and each of its three
refusals (the first failing test wins), the driver on any collection and its refusals, the distributed merge with
safe groupings (empty partitions included) and the sharp example after Cor-Safe (8 to 15, count limit 1, the runs
8-10 and 11-15: depth limit 2 refused, 3 safe), and `thresholdLeaves` on antichains within the count limit. -/
def mgEdges : List MgIn :=
  [ MgIn.walk 3 0 [],
    MgIn.walk 3 0 (prs [(1, 2)]),
    MgIn.walk 5 2 (prs [(4, 1)]),
    MgIn.walk 5 1 (prs [(4, 1)]),
    MgIn.walk 2 0 (prs [(4, 1), (5, 1), (3, 1)]),
    MgIn.walk 0 0 (prs [(4, 1), (5, 1)]),
    MgIn.walk 1 2 (prs [(8, 1), (9, 1), (10, 1)]),
    MgIn.walk 1 2 (prs [(11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]),
    MgIn.walk 10 0 (prs [(8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]),
    MgIn.walk 3 0 (prs [(4, 1), (5, 0)]),
    MgIn.walk 3 2 (prs [(2, 1)]),
    MgIn.walk 3 0 (prs [(5, 1), (4, 1)]),
    MgIn.walk 3 0 (prs [(2, 1), (4, 1)]),
    MgIn.walk 3 0 (prs [(4, 1), (4, 1)]),
    MgIn.walk 3 2 (prs [(2, 0)]),
    MgIn.walk 3 3 (prs [(5, 1), (4, 1)]),
    MgIn.driver 3 [],
    MgIn.driver 2 (prs [(3, 1), (4, 1), (5, 1)]),
    MgIn.driver 3 (prs [(5, 1), (10, 1)]),
    MgIn.driver 3 (prs [(5, 1), (5, 1)]),
    MgIn.driver 3 (prs [(4, 0)]),
    MgIn.localThenDriver 1 2 [prs [(8, 1), (9, 1), (10, 1)], prs [(11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]],
    MgIn.localThenDriver 1 3 [prs [(8, 1), (9, 1), (10, 1)], prs [(11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]],
    MgIn.localThenDriver 3 0 [[], prs [(4, 1), (5, 1), (3, 1)], []],
    MgIn.localThenDriver 3 0 [],
    MgIn.localThenDriver 3 0 [prs [(5, 1), (4, 1)]],
    MgIn.localThenDriver 3 2 [prs [(2, 1)]],
    MgIn.thresholdLeaves 3 [],
    MgIn.thresholdLeaves 3 (prs [(1, 2)]),
    MgIn.thresholdLeaves 2 (prs [(4, 1), (5, 1), (3, 1)]),
    MgIn.thresholdLeaves 1 (prs [(8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]),
    MgIn.thresholdLeaves 4 (prs [(8, 1), (9, 2), (10, 1), (11, 1), (12, 3)]) ]

/-- `merge.json`'s off-setting cases: `thresholdLeaves` on an over-full atom, on nested atoms and on a count `0`
(`thresholdLeaves_enc` needs an antichain of counts between `1` and the limit), and the distributed merge at an unsafe
depth limit that happens to agree (the runs 8-9 and 10-15 at depth limit 1, below 1 + |9 meet 10| = 2). -/
def mgOffs : List MgIn :=
  [ MgIn.thresholdLeaves 1 (prs [(4, 3)]),
    MgIn.thresholdLeaves 1 (prs [(2, 1), (4, 1)]),
    MgIn.thresholdLeaves 1 (prs [(4, 0)]),
    MgIn.localThenDriver 1 1 [prs [(8, 1), (9, 1)], prs [(10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]] ]

/-- Subtree partitioning at depth `d0` into `q` partitions (`q` at least `1`): a label goes to the partition
`(x|d0 (2s + 1) + s) mod q`, a function of its depth-`d0` ancestor, so `d0` is safe (Cor-Safe (a)); each partition
keeps the left-right order (Safe-2); some may be empty. -/
def subtreeParts (d0 q s : ℕ) (atoms : List MergeRun.Atom) : List (List MergeRun.Atom) :=
  (List.range q).map fun (p : ℕ) =>
    atoms.filter fun (a : MergeRun.Atom) => ((CountTables.truncateTo d0 a.1).val * (2 * s + 1) + s) % q == p

/-- Range partitioning's runs (Cor-Safe (b)): the atoms cut into consecutive runs, a cut before an atom with
probability 1/3; with the depth `|c_i|` of the meet across each boundary, and the next state. `cur` is the current run,
last atom first. -/
def cutRunsGo (g : SplitMix64) (cur : List MergeRun.Atom) :
    List MergeRun.Atom → List (List MergeRun.Atom) × List ℕ × SplitMix64
  | [] => ([cur.reverse], [], g)
  | a :: rest =>
      let (b, g1) := g.below 3
      match cur with
      | p :: _ =>
          if b == 0 then
            let r := cutRunsGo g1 [a] rest
            (cur.reverse :: r.1, Numbers.codeDepth (MergeRun.meet p.1 a.1) :: r.2.1, r.2.2)
          else cutRunsGo g1 (a :: cur) rest
      | [] => cutRunsGo g1 [a] rest

/-- Range partitioning's runs of the atoms, the depths of the meets across their boundaries, and the next state. -/
def cutRuns (g : SplitMix64) (atoms : List MergeRun.Atom) : List (List MergeRun.Atom) × List ℕ × SplitMix64 :=
  cutRunsGo g [] atoms

/-- The atoms with the parent of the first one added (two nested cells when there is none): a collection that is no
antichain. -/
def withParent (atoms : List MergeRun.Atom) : List MergeRun.Atom :=
  match atoms with
  | a :: _ => (CountTables.truncateTo (Numbers.codeDepth a.1 - 1) a.1, 1) :: atoms
  | [] => [(Numbers.HeapCode.mk 2, 1), (Numbers.HeapCode.mk 4, 1)]

/-- One seeded `merge.json` case, its function by `j` modulo 4 and its variant by `j / 4` modulo 3: antichains in
left-right order with counts `1` to `5` (some rotated for the driver, one with a parent added: `off`); a sample of up to
34 points at a depth D from 2 to 6, its stored labels with a count limit at or above their largest count ((G)); the
distributed merge under subtree partitioning (safe at its depth) or range runs (safe at `1 + max |c_i|`, some with an
empty partition; or unsafe at `max |c_i|`: `off`); `thresholdLeaves` on the stored labels, on an antichain within its
limit, or at a small limit (`off` when an atom is over full). -/
def mgDraw (g : SplitMix64) (j : ℕ) : (String × MgIn) × SplitMix64 :=
  let (k, g1) := g.below 6
  let (ac, g2) := drawAntichain g1 6 k
  let (atoms, g3) := drawCounts g2 1 5 ac
  let (cap, g4) := g3.below 13
  let (dl, g5) := g4.below (minDepth ac + 1)
  let (r, g6) := g5.below (atoms.length + 1)
  let (dd, g7) := g6.below 5
  let (n, g8) := g7.below 28
  let (m, g9) := g8.below 8
  let (xs, g10) := drawSample g9 (dd + 2) n m
  let sto := (CountTables.countOf xs).entries
  let (extra, g11) := g10.below 5
  let (d0, g12) := g11.below (dd + 3)
  let (q, g13) := g12.below 4
  let (s, g14) := g13.below 1000
  let cut := cutRuns g14 sto
  let capG := maxCount sto + extra
  let maxCut := cut.2.1.foldl max 0
  let v := j / 4 % 3
  let x : String × MgIn :=
    (match j % 4 with
    | 0 =>
        if v == 0 then ("seed", MgIn.walk cap dl atoms)
        else if v == 1 then ("seed", MgIn.walk capG d0 sto)
        else ("seed", MgIn.walk (cap % 3) dl atoms)
    | 1 =>
        if v == 0 then ("seed", MgIn.driver cap (rotateBy r atoms))
        else if v == 1 then ("seed", MgIn.driver capG (rotateBy r sto))
        else ("off", MgIn.driver cap (rotateBy r (withParent atoms)))
    | 2 =>
        if v == 0 then ("seed", MgIn.localThenDriver capG d0 (subtreeParts d0 (q + 1) s sto))
        else if v == 1 || cut.2.1.isEmpty then
          ("seed", MgIn.localThenDriver capG (if cut.2.1.isEmpty then d0 else maxCut + 1)
            (if r % 2 == 0 then [] :: cut.1 else cut.1))
        else ("off", MgIn.localThenDriver capG maxCut cut.1)
    | _ =>
        if v == 0 then ("seed", MgIn.thresholdLeaves capG sto)
        else if v == 1 then ("seed", MgIn.thresholdLeaves (maxCount atoms + cap % 3) atoms)
        else ((if maxCount atoms ≤ cap % 3 then "seed" else "off"), MgIn.thresholdLeaves (cap % 3) atoms))
  (x, cut.2.2)

/-- `n` seeded `merge.json` cases from `j` on. -/
def mgSeeded (g : SplitMix64) (j : ℕ) : ℕ → List (String × MgIn)
  | 0 => []
  | n + 1 =>
      let (x, g1) := mgDraw g j
      x :: mgSeeded g1 (j + 1) n

/-- `merge.json`'s inputs: the edges, the off-setting cases, then 80 seeded ones. -/
def mgInputs (seed : ℕ) : List (String × MgIn) :=
  mgEdges.map (fun (x : MgIn) => ("edge", x)) ++ mgOffs.map (fun (x : MgIn) => ("off", x)) ++
    mgSeeded (SplitMix64.ofSeed seed) 0 80

/-! ### seb.json -/

/-- `seb.json`'s inputs, one constructor per C function (SEBQueue). The priority of `maxLeaf`, `pqRun` and
`pqThreshold` is `ψ_D` of a depth cap and a count table (`psiD dD t`), the priority of SEBTreeMC's queue: a function
is no vector field, its two parameters are. -/
inductive SbIn where
  | psiD (dD : ℕ) (t : CountTables.CountTable) (u : Numbers.HeapCode)
  | maxLeaf (dD : ℕ) (t : CountTables.CountTable) (leaves : List Numbers.HeapCode)
  | pqRun (dD : ℕ) (t : CountTables.CountTable) (k : ℕ)
  | pqThreshold (dD : ℕ) (t : CountTables.CountTable) (n : ℕ)
  | countCrit (dD cap : ℕ) (t : CountTables.CountTable) (s : Pavings.Paving)
  | sebRun (dD cap mbar : ℕ) (t : CountTables.CountTable)
  deriving DecidableEq, Repr

/-- The function a `seb.json` input calls. -/
def sbKind : SbIn → String
  | .psiD _ _ _ => "psiD"
  | .maxLeaf _ _ _ => "maxLeaf"
  | .pqRun _ _ _ => "pqRun"
  | .pqThreshold _ _ _ => "pqThreshold"
  | .countCrit _ _ _ _ => "countCrit"
  | .sebRun _ _ _ _ => "sebRun"

/-- A `seb.json` input's canonical encoding: `steps` is `pqRun`'s number of splits `k`, `index` is `pqThreshold`'s `n`
(the threshold of `n + 1` splits), `leafCap` is `sebRun`'s `mbar`, `splits` a paving's internal nodes. -/
def sbInEnc (x : SbIn) : Except String JValue :=
  match x with
  | .psiD dD t u =>
      objJ [kindKV (sbKind x), ("depth", numJ (dD : ℤ)), ("node", .ok (heapCodeJ u)), ("table", .ok (tableJ t))]
  | .maxLeaf dD t ls =>
      objJ [kindKV (sbKind x), ("depth", numJ (dD : ℤ)), ("leaves", .ok (codesJ ls)), ("table", .ok (tableJ t))]
  | .pqRun dD t k =>
      objJ [kindKV (sbKind x), ("depth", numJ (dD : ℤ)), ("steps", numJ (k : ℤ)), ("table", .ok (tableJ t))]
  | .pqThreshold dD t n =>
      objJ [kindKV (sbKind x), ("depth", numJ (dD : ℤ)), ("index", numJ (n : ℤ)), ("table", .ok (tableJ t))]
  | .countCrit dD cap t s =>
      objJ [kindKV (sbKind x), ("cap", numJ (cap : ℤ)), ("depth", numJ (dD : ℤ)), ("splits", .ok (codesJ s.splits)),
        ("table", .ok (tableJ t))]
  | .sebRun dD cap mbar t =>
      objJ [kindKV (sbKind x), ("cap", numJ (cap : ℤ)), ("depth", numJ (dD : ℤ)), ("leafCap", numJ (mbar : ℤ)),
        ("table", .ok (tableJ t))]

/-- A `seb.json` input, by its `kind`. -/
def sbInOf (i : Json) : Except String SbIn := do
  match ← strOf (← field i "kind") with
  | "psiD" => do
      pure (SbIn.psiD (← natOf (← field i "depth")) (← tableOf (← field i "table")) (← heapCodeOf (← field i "node")))
  | "maxLeaf" => do
      pure (SbIn.maxLeaf (← natOf (← field i "depth")) (← tableOf (← field i "table")) (← codesOf (← field i "leaves")))
  | "pqRun" => do
      pure (SbIn.pqRun (← natOf (← field i "depth")) (← tableOf (← field i "table")) (← natOf (← field i "steps")))
  | "pqThreshold" => do
      pure (SbIn.pqThreshold (← natOf (← field i "depth")) (← tableOf (← field i "table"))
        (← natOf (← field i "index")))
  | "countCrit" => do
      pure (SbIn.countCrit (← natOf (← field i "depth")) (← natOf (← field i "cap")) (← tableOf (← field i "table"))
        (Pavings.Paving.mk (← codesOf (← field i "splits"))))
  | "sebRun" => do
      pure (SbIn.sebRun (← natOf (← field i "depth")) (← natOf (← field i "cap")) (← natOf (← field i "leafCap"))
        (← tableOf (← field i "table")))
  | k => throw s!"no seb function {k}"

/-- `seb.json`'s outputs: `psiD`'s priority, `maxLeaf`'s leaf (`none` on no leaf), a run of the queue (`pqRun`,
`sebRun`: its split nodes in the order split and its last state), `pqThreshold`'s threshold, `countCrit`'s answer. -/
inductive SbOut where
  | priority (p : ℤ)
  | leaf (u : Option Numbers.HeapCode)
  | run (path : List Numbers.HeapCode) (s : Pavings.Paving)
  | threshold (p : ℤ)
  | countCrit (b : Bool)
  deriving DecidableEq, Repr

/-- A heap code, or `null` for none. -/
def optCodeOf (v : Json) : Except String (Option Numbers.HeapCode) :=
  match v with
  | Json.null => pure none
  | _ => do pure (some (← heapCodeOf v))

/-- The output keys of `seb.json`, one per shape (`path` with `splits` for a run). -/
def sbOutKeys : List String := ["priority", "leaf", "path", "threshold", "countCrit"]

/-- A `seb.json` output, by its key. -/
def sbOutOf (o : Json) : Except String SbOut := do
  let (k, v) ← firstKey o sbOutKeys
  match k with
  | "priority" => do pure (SbOut.priority (← intOf v))
  | "leaf" => do pure (SbOut.leaf (← optCodeOf v))
  | "path" => do pure (SbOut.run (← codesOf v) (Pavings.Paving.mk (← codesOf (← field o "splits"))))
  | "threshold" => do pure (SbOut.threshold (← intOf v))
  | "countCrit" => do pure (SbOut.countCrit (← boolOf v))
  | _ => throw s!"a seb output of no known shape: {k}"

/-- A `seb.json` output's canonical encoding: priorities and thresholds as decimal strings (`-1` included). -/
def sbEnc : SbOut → Except String JValue
  | .priority p => objJ [("priority", .ok (integerJ p))]
  | .leaf (some u) => objJ [("leaf", .ok (heapCodeJ u))]
  | .leaf none => objJ [("leaf", .ok .null)]
  | .run path s => objJ [("path", .ok (codesJ path)), ("splits", .ok (codesJ s.splits))]
  | .threshold p => objJ [("threshold", .ok (integerJ p))]
  | .countCrit b => objJ [("countCrit", .ok (.bool b))]

/-- A `seb.json` input run through its C function. -/
def sbRun : SbIn → Except L1Refusal SbOut
  | .psiD dD t u => .ok (.priority (SEBQueue.psiD dD t u))
  | .maxLeaf dD t ls => .ok (.leaf (SEBQueue.maxLeaf (SEBQueue.psiD dD t) ls))
  | .pqRun dD t k => .ok (.run (SEBQueue.pqSplits (SEBQueue.psiD dD t) k) (SEBQueue.pqState (SEBQueue.psiD dD t) k))
  | .pqThreshold dD t n => .ok (.threshold (SEBQueue.pqThreshold (SEBQueue.psiD dD t) n))
  | .countCrit dD cap t s => .ok (.countCrit (SEBQueue.countCrit dD cap t s))
  | .sebRun dD cap mbar t => .ok (.run (SEBQueue.sebSplits dD cap mbar t) (SEBQueue.sebTerminal dD cap mbar t))

/-- A `seb.json` output changed, one field at a time: the priority or the threshold plus one, the leaf's code raised
(a `null` leaf made the root), a run's first split node or first internal node raised (the root added to an empty list),
the answer negated. -/
def sbBump (o : Json) : Except String (List Json) := do
  let (k, _) ← firstKey o sbOutKeys
  match k with
  | "leaf" =>
      mutations o ["leaf"] (fun _ v =>
        match v with
        | Json.null => pure [Json.str "1"]
        | _ => do pure [← plusOne v])
  | "path" => mutations o ["path", "splits"] (fun _ v => codesAlt v)
  | "countCrit" => mutations o ["countCrit"] (fun _ v => do pure [← negB v])
  | _ => mutations o [k] (fun _ v => do pure [← plusOne v])

/-- The Defs' first FINDING's sample: the depth-2 cells `LL, LR, RL, RR` (codes 4 to 7) hold `3, 3, 4, 0` points; at
count limit 3 the queue splits the root (10), then `L` (6), then `R` (4), where the code's rounds split `L` and `R`
together. -/
def sbRounds : CountTables.CountTable := CountTables.countOf (hcs [4, 4, 4, 5, 5, 5, 6, 6, 6, 6])

/-- The Defs' leaf-cap FINDING's sample, at depth 3: `L = 6` (`LL = 3`, `LR = 3`), `R = 4` (`RL = 4`, `RR = 0`); at
count limit 3, Dfn-SEB with `mbar = 1` stops at the root, with `mbar = 2` after one split. -/
def sbLeafCap : CountTables.CountTable := CountTables.countOf (hcs [8, 8, 9, 10, 10, 11, 12, 12, 13, 13])

/-- The Defs' last FINDING's sample (Exact's `SEBStep` blocked without (G)): the depth-2 cells `LL = 4`, `RL = RR = 1`;
at count limit 1 the queue splits the root, `L`, then `R` (`ψ_D(LL) = -1`). -/
def sbBlocked : CountTables.CountTable := CountTables.countOf (hcs [4, 4, 4, 4, 6, 7])

/-- `seb.json`'s hand-picked cases in the setting: `psiD`, `maxLeaf` (any list, the empty one included: `maxLeaf_spec`),
`pqRun` and `pqThreshold` on any table, `countCrit` at canonical pavings on count tables of codes, and `sebRun` on a
sample's depth-D count table with leaf cap at least 1 (Lem-SEB's setting): the three FINDINGS' samples, ties broken to
the smallest heap code, the leaf cap binding and not, the empty table, depth cap 0, a full depth. -/
def sbEdges : List SbIn :=
  [ SbIn.psiD 2 sbRounds (hc 1),
    SbIn.psiD 2 sbRounds (hc 2),
    SbIn.psiD 2 sbRounds (hc 7),
    SbIn.psiD 3 sbRounds (hc 7),
    SbIn.psiD 0 (tbl []) (hc 1),
    SbIn.psiD 3 (tbl []) (hc 1),
    SbIn.maxLeaf 2 sbRounds [],
    SbIn.maxLeaf 2 sbRounds (hcs [1]),
    SbIn.maxLeaf 2 sbRounds (hcs [3, 2]),
    SbIn.maxLeaf 2 (CountTables.countOf (hcs [4, 6])) (hcs [3, 2]),
    SbIn.maxLeaf 2 sbRounds (hcs [4, 5, 3]),
    SbIn.maxLeaf 1 sbRounds (hcs [7, 6, 5, 4]),
    SbIn.pqRun 2 sbRounds 0,
    SbIn.pqRun 2 sbRounds 3,
    SbIn.pqRun 1 (CountTables.countOf (hcs [4, 4, 5, 6])) 4,
    SbIn.pqRun 3 (tbl []) 3,
    SbIn.pqThreshold 2 sbRounds 0,
    SbIn.pqThreshold 2 sbRounds 2,
    SbIn.pqThreshold 2 sbRounds 3,
    SbIn.countCrit 2 3 sbRounds (pav []),
    SbIn.countCrit 2 3 sbRounds (pav [1, 2]),
    SbIn.countCrit 2 3 sbRounds (pav [1, 2, 3]),
    SbIn.countCrit 0 0 (CountTables.countOf (hcs [1, 1])) (pav []),
    SbIn.countCrit 2 0 (tbl []) (pav []),
    SbIn.sebRun 2 3 10 sbRounds,
    SbIn.sebRun 3 3 1 sbLeafCap,
    SbIn.sebRun 3 3 2 sbLeafCap,
    SbIn.sebRun 3 3 10 sbLeafCap,
    SbIn.sebRun 2 1 10 sbBlocked,
    SbIn.sebRun 3 0 10 (tbl []),
    SbIn.sebRun 0 0 10 (CountTables.countOf (hcs [1, 1, 1])),
    SbIn.sebRun 3 0 16 (CountTables.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15])),
    SbIn.sebRun 3 0 4 (CountTables.countOf (hcs [8, 9, 10, 11, 12, 13, 14, 15])),
    SbIn.sebRun 2 0 10 (CountTables.countOf (hcs [4, 7])) ]

/-- `seb.json`'s off-setting cases: `sebRun` at leaf cap `0` (outside Dfn-SEB's `mbar ≥ 1`: the fuel `0` leaves the
root alone) and on a table at mixed depths (a code above depth D and one below it: no sample's depth-D table, so
Lem-SEB says nothing), `countCrit` at a set not closed under parents and on a table that is not canonical
(`countCrit_enc` needs a canonical paving and a table of `countOf`). -/
def sbOffs : List SbIn :=
  [ SbIn.sebRun 2 3 0 sbRounds,
    SbIn.sebRun 2 1 10 (tbl [(2, 3), (12, 1)]),
    SbIn.countCrit 2 3 sbRounds (pav [2]),
    SbIn.countCrit 2 1 (tbl [(3, 1), (3, 1)]) (pav []) ]

/-- One seeded `seb.json` case, its function by `j` modulo 6 and its variant by `j / 6` modulo 3: a sample of up to 32
points at a depth D at most 5 (a cluster and a uniform part) and its depth-D count table, or (variant 2) a canonical
table at mixed depths, which is in the setting of every function but `sebRun`; a node at depth at most D + 1; `maxLeaf`
on a paving's leaves, rotated (any order); `pqRun` for at most 11 splits, `pqThreshold` at an index at most 7;
`countCrit` at a paving of drawn codes or (variant 1) at a state of the queue; `sebRun` at a leaf cap from 1 to 12, at
Lem-SEB's bound `D ⌊n / (cap + 1)⌋ + 1` (variant 1: no binding leaf cap), or on the mixed table (variant 2, `off`). -/
def sbDraw (g : SplitMix64) (j : ℕ) : (String × SbIn) × SplitMix64 :=
  let (d, g1) := g.below 6
  let (n, g2) := g1.below 25
  let (m, g3) := g2.below 9
  let (xs, g4) := drawSample g3 d n m
  let t := CountTables.countOf xs
  let (cap, g5) := g4.below 6
  let (mt, g6) := drawMixedTable g5
  let (dc, g7) := g6.below (d + 2)
  let (u, g8) := drawCodeAt g7 dc
  let (kc, g9) := g8.below 6
  let (cs, g10) := drawCodesUpTo g9 4 kc
  let (r, g11) := g10.below 8
  let (k, g12) := g11.below 12
  let (mb, g13) := g12.below 12
  let v := j / 6 % 3
  let tv := if v == 2 then mt else t
  let x : String × SbIn :=
    (match j % 6 with
    | 0 => ("seed", SbIn.psiD d tv u)
    | 1 => ("seed", SbIn.maxLeaf d tv (rotateBy r (Pavings.pavingLeaves (Pavings.pavingOf cs))))
    | 2 => ("seed", SbIn.pqRun d tv k)
    | 3 => ("seed", SbIn.pqThreshold d tv (k % 8))
    | 4 =>
        if v == 1 then ("seed", SbIn.countCrit d cap t (SEBQueue.pqState (SEBQueue.psiD d t) k))
        else ("seed", SbIn.countCrit d cap tv (Pavings.pavingOf cs))
    | _ =>
        if v == 0 then ("seed", SbIn.sebRun d cap (mb + 1) t)
        else if v == 1 then ("seed", SbIn.sebRun d cap (d * (CountTables.total t / (cap + 1)) + 1) t)
        else ("off", SbIn.sebRun d cap (mb + 1) mt))
  (x, g13)

/-- `n` seeded `seb.json` cases from `j` on. -/
def sbSeeded (g : SplitMix64) (j : ℕ) : ℕ → List (String × SbIn)
  | 0 => []
  | n + 1 =>
      let (x, g1) := sbDraw g j
      x :: sbSeeded g1 (j + 1) n

/-- `seb.json`'s inputs: the edges, the off-setting cases, then 60 seeded ones. -/
def sbInputs (seed : ℕ) : List (String × SbIn) :=
  sbEdges.map (fun (x : SbIn) => ("edge", x)) ++ sbOffs.map (fun (x : SbIn) => ("off", x)) ++
    sbSeeded (SplitMix64.ofSeed seed) 0 60

/-! ### The table: the five files -/

/-- L1's five files: each one's header (the maths, the Lean C that specifies it, the Scala that binds it, the seed its
cases were drawn from, the exact fields), its case count (the edges, the off-setting cases and the seeded ones), the
writer's cases (generated) and the CHECK's. The ONE table the writer exe reads, and L1's CHECK module will. -/
def l1Level : LevelSpec :=
  { level := "L1",
    generator := "ProveDog.Vectors.Harness.SplitMix64.next through SplitMix64.below, in ProveDog.Vectors.L1VectorSpec's ctInputs, pvInputs, thInputs, mgInputs and sbInputs: the hand-picked cases (tags edge and off), then the seeded ones (seed and off), one seed per file",
    seed := (l1Seed : ℤ),
    files :=
      [ { name := "count-tables",
          maths := "Dfn-Relabel: countOf_D, the pushforward relabel_f (coarsen_j, mergeSubtree), the count #_c(u) of a node (mass); Prop-Relabel's merge (+), total and largest count; the canonical table (normalize)",
          reference := [("lean", "ProveDog.RegularPaving.CountTables.normalize, countOf, merge, coarsen, mergeSubtree, truncateTo, mass, total, maxCnt, countAt"),
                        ("scala", "Backtrack.scala: Backtrack.counts (the count of every node at or above a stored leaf, mass); E1Compat.scala: BacktrackL64.nodeCounts (the same on Label64); LabelOps.scala: LabelOps.truncate (truncateTo; Label64.truncate); countOf: co.wiklund.disthist.MergeEstimatorFunctions.quickToLabeled, imported by EBHarness.scala; normalize, merge, coarsen, mergeSubtree, total, maxCnt, countAt: none yet in spark/sdt-refined")],
          seeds := [("tables", (ctSeed : ℤ))],
          exact := ["output.code", "output.count", "output.table"],
          count := 108,
          source := .generate (fun _ => l1Cases ctKind ctInEnc ctRun ctEnc (ctInputs ctSeed)),
          check := checkCase ctOutOf (fun (i : Json) => ctRun <$> ctInOf i),
          bump := ctBump },
        { name := "pavings",
          maths := "Lem-Order (a)-(c) (lrKey, sortLR, subtreeAt), Prop-Block (iv) (sortAntichain), Lem-Internal (i) (mkPaving, pavingLeaves), Prop-Union (pavingUnion), Dfn-Closure and Prop-SparseUnion (rpUnion), Dfn-Operate in the one-background form (mrpOperate), the minimal completion, refinement",
          reference := [("lean", "ProveDog.RegularPaving.Pavings.lrKey, sortLR, sortAntichain, mkPaving, pavingLeaves, pavingUnion, rpUnion, mrpOperate, minimalCompletion, refines, subtreeAt"),
                        ("scala", "Label64.scala: Label64.isStrictLeftOf (Lem-Order (a)); LabelOps.scala: LabelOps.order (byLeftEnd, the left-right order of lrKey and sortLR); MergeWalk.scala: MergeWalk.isAntichainSorted (sortAntichain's test); Backtrack.scala: Backtrack.internalNodes (pavingOf's internal nodes); Selection.scala: Selection.completionOf (minimalCompletion; [] on no stored leaf, where minimalCompletion gives the root); mkPaving, pavingLeaves, pavingUnion, rpUnion, mrpOperate, refines, subtreeAt: none yet in spark/sdt-refined (subtreeAt is the published SubtreePartitioner.subtreeAt at c0a1837; Partitioners.SubtreeLabelPartitioner looks up a truncation instead)")],
          seeds := [("pavings", (pvSeed : ℤ))],
          exact := ["output.cells", "output.key", "output.leaves", "output.lo", "output.refines", "output.sorted",
                    "output.splits", "output.union", "output.up", "output.values", "refusal.kind"],
          count := 152,
          source := .generate (fun _ => l1Cases pvKind pvInEnc pvRun pvEnc (pvInputs pvSeed)),
          check := checkCase pvOutOf (fun (i : Json) => pvRun <$> pvInOf i),
          bump := pvBump },
        { name := "thresholds",
          maths := "Dfn-Threshold (S_{cap,D}, condition (G), the threshold paving s*_D) and Lem-Threshold (i)-(ii) on a sample's depth-D count table; Dfn-Relabel's #(u) (nodeCounts)",
          reference := [("lean", "ProveDog.RegularPaving.Thresholds.nodeCounts, thresholdInternal, condG, thresholdPaving, sStar"),
                        ("scala", "T4PathStudy.scala, inline in its run loop (levels: nodeCounts on a depth-D grid; condG; internal: S_{cap,D}; leavesAll: sStar's leaves); Backtrack.scala: Backtrack.counts and E1Compat.scala: BacktrackL64.nodeCounts (the counts of the nodes at or above the stored leaves); MergeWalk.scala: MergeWalk.thresholdLeaves (the leaves of s* that hold points); thresholdPaving as a function: none yet in spark/sdt-refined")],
          seeds := [("samples", (thSeed : ℤ))],
          exact := ["output.condG", "output.internal", "output.leaves", "output.splits", "output.table"],
          count := 92,
          source := .generate (fun _ => l1Cases thKind thInEnc thRun thEnc (thInputs thSeed)),
          check := checkCase thOutOf (fun (i : Json) => thRun <$> thInOf i),
          bump := thBump },
        { name := "merge",
          maths := "Dfn-Walk (W(delta) and its raising), Lem-CountWalk, Lem-Merge (i)-(ii) (the driver's W(0); the local walks then the driver under a safe delta, Dfn-Safe, Cor-Safe (a)-(b)), the sharp example after Cor-Safe (the driver's refusal), Lem-Threshold (ii) (thresholdLeaves)",
          reference := [("lean", "ProveDog.DecisionTheory.L1MDE.MergeRun.walk, driver, localThenDriver, thresholdLeaves"),
                        ("scala", "MergeWalk.scala: MergeWalk.walkChecked (the streaming walk of Lem-Merge (iii), its emitted subtrees with keepEmitted; refusals as MergeRefusal values), MergeWalk.driverChecked, MergeWalk.localThenDriver, MergeWalk.thresholdLeaves (walk and driver are walkChecked's and driverChecked's require and String forms); MergeWalkSpec.scala: walkMaterialised (Dfn-Walk literally); Partitioners.scala: Partitioners.rangeRuns, cutDepth, subtree, isSafe (the groupings and their safe depth limits)")],
          seeds := [("atoms", (mgSeed : ℤ))],
          exact := ["output.emitted", "output.leaves", "output.outputs", "refusal.kind"],
          count := 116,
          source := .generate (fun _ => l1Cases mgKind mgInEnc mgRun mgEnc (mgInputs mgSeed)),
          check := checkCase mgOutOf (fun (i : Json) => mgRun <$> mgInOf i),
          bump := mgBump },
        { name := "seb",
          maths := "the priority psi_D of sec-seb (psiD); the splitting queue of a priority from the root, a leaf of largest priority split at each step, ties to the smallest heap code (maxLeaf), its split nodes and states (pqRun) and its threshold t = p_k (pqThreshold; Prop-PQThreshold (i)), each at psi_D; Dfn-SEB's count criterion (countCrit); SEBTreeMC with depth cap D, count limit cap and leaf cap mbar, its path and its terminal state (sebRun), Lem-SEB on a sample's depth-D table",
          reference := [("lean", "ProveDog.DecisionTheory.L1MDE.SEBQueue.psiD, maxLeaf, pqRun (pqSplits, pqState), pqThreshold, countCrit, sebRun (sebSplits, sebTerminal)"),
                        ("scala", "none yet in spark/sdt-refined (no splitting queue; Backtrack.scala's counts are the node counts psiD reads); the published SplitEstimator.scala at c0a1837 (splitAndCountFrom, @deprecated) splits in rounds, not one leaf at a time, and returns the nonempty leaves with their counts, not the tree (the SEBQueue Defs' FINDINGS)")],
          seeds := [("samples", (sbSeed : ℤ))],
          exact := ["output.countCrit", "output.leaf", "output.path", "output.priority", "output.splits",
                    "output.threshold"],
          count := 98,
          source := .generate (fun _ => l1Cases sbKind sbInEnc sbRun sbEnc (sbInputs sbSeed)),
          check := checkCase sbOutOf (fun (i : Json) => sbRun <$> sbInOf i),
          bump := sbBump } ] }

end ProveDog.Vectors.L1VectorSpec
