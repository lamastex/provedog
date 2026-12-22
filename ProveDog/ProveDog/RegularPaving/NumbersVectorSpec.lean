/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.Vectors.Harness

/-!
# L0 of the L1MDE spines: its vectors' table (the level's adapter, no `#eval`)

Map home: ProveDog.ProveDog.RegularPaving.Numbers. What is L0's own and nothing else: the
seven files of `spark/l1mde-reference/vectors/L0/` (written by the Haskell reference) as ONE table, `l0Level`, which
the CHECK (NumbersVectors), the writer's golden (VectorWriter) and the exe (`lake exe vectorwriter`) all read. Every
reader, encoder, the rendering, the teeth, the header check, the golden and the modes are the harness's
(ProveDog.ProveDog.Vectors.Harness). It holds no `#eval`, so the exe that imports it builds without a committed file.

Per file, two halves:
- THE WRITER'S CASE (Spec.hs `rootBoxCases`, ...): each committed case's input decoded into the twin's values (layer C,
  `ProveDogDefs.ProveDog.RegularPaving.Numbers`) and encoded again, its outcome computed by the twin (an output, or a
  refusal with its kind and its `renderNumRefusal` detail). L0's inputs are the file's own: the vectors carry the
  points themselves, and the seed and the generator are provenance only (the 1-1's S1).
- THE CHECK'S CASE: the output read into a typed value (`RootOut`, ...), the twin run on the input, and the output's
  mutants, ONE exact field changed each (an integer, a heap code, or a box's first corner or first exponent raised by
  one, a dyadic plus one, a boolean negated, an order rotated, a null dyadic made 0).
- `root-box.json`: `rootBoxR`, `rootBoxRPlus` (`{box}`) and `rootCentred` (`{A, K, box, cube}`) on a hull.
- `cell-index.json`: `cellIndex` then `cellIndexMod`, the first refusal winning (`{display, index}`); `cellIndex` alone
  where the input says `only: index` (`{index}`).
- `label.json`: `labelAt` on a root box, a depth and a point (`{label}`).
- `numbers.json`: `ulpExp`; `addD`, the order, `floorD`, `mulD`, `mulPow2` by 3, `subD` on a pair; `rationalToDyadic`
  (null when the rational is no dyadic); `commonAncestor`.
- `neighbour.json`: `axisCounts`, `labelCoords`, `neighbourLabels` of a label; `coordsLabel` of grid coordinates.
- `double.json`: `doubleFromBits` of a bit pattern (refusals `BadBits`, `NotFinite`).
- `cell.json`: `cellBox`, `codeDepth`, `codeTurns` of a label; `inRoot` of a point (half-open); `isAncestorOrSelf`.

A non-module file: a plain `import` gives `#eval` the twin's code. The declarations sit in a namespace below the twin's,
so a bare name such as `Dyadic` resolves to the twin's (the Defs module's name note).
-/

namespace ProveDog.RegularPaving.Numbers.VectorSpec

open Lean (Json)
open ProveDog.Vectors.Harness

/-- `caseJ` at L0's refusal type, so a case whose outcome is built from `.ok` alone still names it. -/
def caseN (cid : String) (input : Except String JValue) (result : Except NumRefusal (Except String JValue)) :
    Except String JValue :=
  caseJ cid input result

/-- The seed of L0's vectors (Spec.hs `l0VecSeed`). -/
def l0Seed : ℤ := 20261208

/-! ### root-box.json -/

/-- The writer's case: R, R+ (`{box}`) and the centred root (`{A, K, box, cube}`) on a hull (Spec.hs `rootBoxCases`). -/
def rootBoxCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  let hull ← (← arrOf (← field i "hull")).mapM hullAxisOf
  let kind ← strOf (← field i "kind")
  let boxOut := fun (rb : RootBox) => objJ [("box", rootBoxJ rb)]
  let res : Except NumRefusal (Except String JValue) ← match kind with
    | "R" => pure (boxOut <$> rootBoxR hull)
    | "Rplus" => pure (boxOut <$> rootBoxRPlus hull)
    | "centred" => pure ((fun (r : ℤ × RootBox × HeapCode × RootBox) =>
        objJ [("A", .ok (heapCodeJ r.2.2.1)), ("K", .ok (integerJ r.1)), ("box", rootBoxJ r.2.2.2),
              ("cube", rootBoxJ r.2.1)]) <$> rootCentred hull)
    | k => throw s!"{cid}: no root rule {k}"
  caseN cid (objJ [("hull", hullJ hull), ("kind", .ok (.str kind))]) res

/-- `root-box.json`'s outputs: a box (R, R+), or the centred root's `K`, `C_K`, `A` and `A`'s box. -/
inductive RootOut where
  | box (b : RootBox)
  | centred (kK : ℤ) (cube : RootBox) (a : HeapCode) (box : RootBox)
  deriving DecidableEq, Repr

/-- A `root-box.json` output: `{A, K, box, cube}` for the centred root, else `{box}`. -/
def rootOutOf (o : Json) : Except String RootOut :=
  match o.getObjVal? "A" with
  | .ok a => do
      pure (.centred (← intOf (← field o "K")) (← rootBoxOf (← field o "cube")) (← heapCodeOf a)
        (← rootBoxOf (← field o "box")))
  | .error _ => do
      pure (.box (← rootBoxOf (← field o "box")))

/-- A `root-box.json` input `{hull, kind}`, run through the rule its kind names. -/
def rootRun (i : Json) : Except String (Except NumRefusal RootOut) := do
  let hull ← (← arrOf (← field i "hull")).mapM hullAxisOf
  match ← strOf (← field i "kind") with
  | "R" => pure (RootOut.box <$> rootBoxR hull)
  | "Rplus" => pure (RootOut.box <$> rootBoxRPlus hull)
  | "centred" => pure ((fun (r : ℤ × RootBox × HeapCode × RootBox) =>
      RootOut.centred r.1 r.2.1 r.2.2.1 r.2.2.2) <$> rootCentred hull)
  | k => throw s!"no root rule {k}"

/-- A `root-box.json` output changed, one field at a time: the centred root's `A` or `K` raised, or its box's or cube's
first corner or exponent; else the box's. -/
def rootBump (o : Json) : Except String (List Json) :=
  match o.getObjVal? "K" with
  | .ok _ =>
      mutations o ["A", "K", "box", "cube"] (fun key v =>
        match key with
        | "A" | "K" => do pure [← plusOne v]
        | _ => boxAlts v)
  | .error _ => mutations o ["box"] (fun _ v => boxAlts v)

/-! ### cell-index.json -/

/-- `cellIndex` then `cellIndexMod`, the first refusal winning: `(display, index)` (Spec.hs `cellIndexCases`' `out`). -/
def cellIndexBoth (a : Dyadic) (k : ℤ) (p : ℕ) (x : Dyadic) : Except NumRefusal (ℤ × ℤ) := do
  let i ← cellIndex a k p x
  let dsp ← cellIndexMod a k p x
  pure (dsp, i)

/-- The writer's case: `{display, index}`, or `cellIndex` alone where the input says `only: index` (`{index}`). -/
def cellIndexCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  let a ← dyadicOf (← field i "a")
  let k ← intOf (← field i "k")
  let p ← natOf (← field i "p")
  let x ← dyadicOf (← field i "x")
  match i.getObjVal? "only" with
  | .ok oj =>
      let s ← strOf oj
      if s != "index" then throw s!"{cid}: only {s}: this writer knows only index"
      caseN cid (objJ [("a", dyadicJ a), ("k", .ok (integerJ k)), ("only", .ok (.str s)), ("p", numJ (p : ℤ)),
                       ("x", dyadicJ x)])
        ((fun (n : ℤ) => objJ [("index", .ok (integerJ n))]) <$> cellIndex a k p x)
  | .error _ =>
      caseN cid (objJ [("a", dyadicJ a), ("k", .ok (integerJ k)), ("p", numJ (p : ℤ)), ("x", dyadicJ x)])
        ((fun (r : ℤ × ℤ) => objJ [("display", .ok (integerJ r.1)), ("index", .ok (integerJ r.2))])
          <$> cellIndexBoth a k p x)

/-- `cell-index.json`'s outputs: the combined `{display, index}`, or `cellIndex` alone, `{index}`. -/
inductive IndexOut where
  | both (display index : ℤ)
  | alone (index : ℤ)
  deriving DecidableEq, Repr

/-- A `cell-index.json` output: `{display, index}`, or `{index}` alone. -/
def indexOutOf (o : Json) : Except String IndexOut :=
  match o.getObjVal? "display" with
  | .ok d => do pure (.both (← intOf d) (← intOf (← field o "index")))
  | .error _ => do pure (.alone (← intOf (← field o "index")))

/-- A `cell-index.json` output changed, one field at a time: the display or the index raised. -/
def indexBump (o : Json) : Except String (List Json) :=
  match o.getObjVal? "display" with
  | .ok _ => mutations o ["display", "index"] (fun _ v => do pure [← plusOne v])
  | .error _ => mutations o ["index"] (fun _ v => do pure [← plusOne v])

/-- A `cell-index.json` input `{a, k, p, x}`, run through both; with `only: index`, through `cellIndex` alone. -/
def indexRun (i : Json) : Except String (Except NumRefusal IndexOut) := do
  let a ← dyadicOf (← field i "a")
  let k ← intOf (← field i "k")
  let p ← natOf (← field i "p")
  let x ← dyadicOf (← field i "x")
  match i.getObjVal? "only" with
  | .ok oj =>
      let s ← strOf oj
      if s != "index" then throw s!"only {s}: this check reads only index"
      pure (IndexOut.alone <$> cellIndex a k p x)
  | .error _ => pure ((fun (r : ℤ × ℤ) => IndexOut.both r.1 r.2) <$> cellIndexBoth a k p x)

/-! ### label.json -/

/-- The writer's case: `labelAt` on a root box, a depth and a point (`{label}`). -/
def labelCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  let rb ← rootBoxOf (← field i "box")
  let d ← natOf (← field i "depth")
  let pt ← pointOf (← field i "point")
  caseN cid (objJ [("box", rootBoxJ rb), ("depth", numJ (d : ℤ)), ("point", pointJ pt)])
    ((fun (v : HeapCode) => objJ [("label", .ok (heapCodeJ v))]) <$> labelAt rb d pt)

/-- A `label.json` output `{label}`. -/
def labelOutOf (o : Json) : Except String HeapCode := do
  heapCodeOf (← field o "label")

/-- A `label.json` output with its label raised (still a heap code). -/
def labelBump (o : Json) : Except String (List Json) :=
  mutations o ["label"] (fun _ v => do pure [← plusOne v])

/-- A `label.json` input `{box, depth, point}`. -/
def labelRun (i : Json) : Except String (Except NumRefusal HeapCode) := do
  pure (labelAt (← rootBoxOf (← field i "box")) (← natOf (← field i "depth")) (← pointOf (← field i "point")))

/-! ### numbers.json -/

/-- The writer's case, by the input's keys: `{den, num}` (rationalToDyadic, null when no dyadic), `{x, y}` (the
arithmetic), `{x}` (ulpExp), `{a, b}` (commonAncestor) (Spec.hs `numbersCases`). -/
def numbersCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  match i.getObjVal? "den", i.getObjVal? "y", i.getObjVal? "x", i.getObjVal? "a" with
  | .ok dj, _, _, _ =>
      let den ← intOf dj
      let num ← intOf (← field i "num")
      if den < 1 ∨ Nat.gcd num.natAbs den.toNat ≠ 1 then throw s!"{cid}: a rational not in lowest terms: {num}/{den}"
      let out : Except String JValue := match rationalToDyadic ((num : ℚ) / (den : ℚ)) with
        | some d => objJ [("dyadic", dyadicJ d)]
        | none => objJ [("dyadic", .ok .null)]
      caseN cid (objJ [("den", .ok (integerJ den)), ("num", .ok (integerJ num))]) (.ok out)
  | _, .ok yj, _, _ =>
      let x ← dyadicOf (← field i "x")
      let y ← dyadicOf yj
      caseN cid (objJ [("x", dyadicJ x), ("y", dyadicJ y)])
        (.ok (objJ [("add", dyadicJ (addD x y)), ("cmp", .ok (.str (cmpStr x y))), ("floorX", .ok (integerJ (floorD x))),
                    ("mul", dyadicJ (mulD x y)), ("mulPow2X3", dyadicJ (mulPow2 x 3)), ("sub", dyadicJ (subD x y))]))
  | _, _, .ok xj, _ =>
      let x ← dyadicOf xj
      caseN cid (objJ [("x", dyadicJ x)]) ((fun (e : ℤ) => objJ [("ulpExp", .ok (integerJ e))]) <$> ulpExp x)
  | _, _, _, .ok aj =>
      let a ← heapCodeOf aj
      let b ← heapCodeOf (← field i "b")
      caseN cid (objJ [("a", .ok (heapCodeJ a)), ("b", .ok (heapCodeJ b))])
        ((fun (v : HeapCode) => objJ [("ancestor", .ok (heapCodeJ v))]) <$> commonAncestor a b)
  | _, _, _, _ => throw s!"{cid}: a numbers input of no known shape"

/-- `numbers.json`'s outputs, one per input shape. -/
inductive NumOut where
  | ulp (e : ℤ)
  | arith (add : Dyadic) (cmp : String) (floorX : ℤ) (mul : Dyadic) (mulPow2X3 : Dyadic) (sub : Dyadic)
  | rat (d : Option Dyadic)
  | anc (a : HeapCode)
  deriving DecidableEq, Repr

/-- A `numbers.json` output, by its keys. -/
def numOutOf (o : Json) : Except String NumOut :=
  match o.getObjVal? "ulpExp", o.getObjVal? "add", o.getObjVal? "dyadic", o.getObjVal? "ancestor" with
  | .ok e, _, _, _ => do pure (.ulp (← intOf e))
  | _, .ok a, _, _ => do
      pure (.arith (← dyadicOf a) (← strOf (← field o "cmp")) (← intOf (← field o "floorX"))
        (← dyadicOf (← field o "mul")) (← dyadicOf (← field o "mulPow2X3")) (← dyadicOf (← field o "sub")))
  | _, _, .ok d, _ =>
      match d with
      | Json.null => pure (.rat none)
      | _ => do pure (.rat (some (← dyadicOf d)))
  | _, _, _, .ok v => do pure (.anc (← heapCodeOf v))
  | _, _, _, _ => throw "a numbers output of no known shape"

/-- A `numbers.json` input, by its keys: `{den, num}`, `{x, y}`, `{x}` or `{a, b}`. -/
def numRun (i : Json) : Except String (Except NumRefusal NumOut) :=
  match i.getObjVal? "den", i.getObjVal? "y", i.getObjVal? "x", i.getObjVal? "a" with
  | .ok dj, _, _, _ => do
      let den ← intOf dj
      let num ← intOf (← field i "num")
      if den < 1 ∨ Nat.gcd num.natAbs den.toNat ≠ 1 then throw s!"a rational not in lowest terms: {num}/{den}"
      pure (.ok (.rat (rationalToDyadic ((num : ℚ) / (den : ℚ)))))
  | _, .ok yj, _, _ => do
      let x ← dyadicOf (← field i "x")
      let y ← dyadicOf yj
      pure (.ok (.arith (addD x y) (cmpStr x y) (floorD x) (mulD x y) (mulPow2 x 3) (subD x y)))
  | _, _, .ok xj, _ => do
      pure (NumOut.ulp <$> ulpExp (← dyadicOf xj))
  | _, _, _, .ok aj => do
      let a ← heapCodeOf aj
      let b ← heapCodeOf (← field i "b")
      pure (NumOut.anc <$> commonAncestor a b)
  | _, _, _, _ => throw "a numbers input of no known shape"

/-- An order rotated: `LT` to `EQ` to `GT` to `LT`. -/
def cmpNext : String → String
  | "LT" => "EQ"
  | "EQ" => "GT"
  | _ => "LT"

/-- A `numbers.json` output changed, one field at a time: the ulp exponent, floorX or the ancestor raised, a dyadic
plus one, the order rotated, a null dyadic made 0. -/
def numBump (o : Json) : Except String (List Json) :=
  match o.getObjVal? "ulpExp", o.getObjVal? "add", o.getObjVal? "dyadic", o.getObjVal? "ancestor" with
  | .ok _, _, _, _ => mutations o ["ulpExp"] (fun _ v => do pure [← plusOne v])
  | _, .ok _, _, _ =>
      mutations o ["add", "cmp", "floorX", "mul", "mulPow2X3", "sub"] (fun key v =>
        match key with
        | "cmp" => do pure [Json.str (cmpNext (← strOf v))]
        | "floorX" => do pure [← plusOne v]
        | _ => do pure [← plusOneD v])
  | _, _, .ok _, _ =>
      mutations o ["dyadic"] (fun _ v =>
        match v with
        | Json.null => pure [Json.mkObj [("k", Json.str "0"), ("m", Json.str "0")]]
        | _ => do pure [← plusOneD v])
  | _, _, _, .ok _ => mutations o ["ancestor"] (fun _ v => do pure [← plusOne v])
  | _, _, _, _ => pure []

/-! ### neighbour.json -/

/-- The writer's case: `{box, label}` gives `{axisCounts, coords, neighbours}`; `{box, coords, depth}` gives
`coordsLabel`'s `{label}` (Spec.hs `neighbourCases`). -/
def neighbourCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  let rb ← rootBoxOf (← field i "box")
  match i.getObjVal? "label", i.getObjVal? "coords" with
  | .ok lj, _ =>
      let u ← heapCodeOf lj
      caseN cid (objJ [("box", rootBoxJ rb), ("label", .ok (heapCodeJ u))])
        (.ok (objJ [("axisCounts", .ok (.arr ((axisCounts rb (codeDepth u)).map fun (n : ℕ) => integerJ (n : ℤ)))),
                    ("coords", .ok (.arr ((labelCoords rb u).map integerJ))),
                    ("neighbours", .ok (.arr ((neighbourLabels rb u).map heapCodeJ)))]))
  | _, .ok cj =>
      let cs ← (← arrOf cj).mapM intOf
      let j ← natOf (← field i "depth")
      caseN cid (objJ [("box", rootBoxJ rb), ("coords", .ok (.arr (cs.map integerJ))), ("depth", numJ (j : ℤ))])
        ((fun (v : HeapCode) => objJ [("label", .ok (heapCodeJ v))]) <$> coordsLabel rb j cs)
  | _, _ => throw s!"{cid}: a neighbour input of no known shape"

/-- `neighbour.json`'s outputs, one per input shape. -/
inductive NbOut where
  | grid (axisCounts : List ℕ) (coords : List ℤ) (neighbours : List HeapCode)
  | label (v : HeapCode)
  deriving DecidableEq, Repr

/-- A `neighbour.json` output, by its keys. -/
def nbOutOf (o : Json) : Except String NbOut :=
  match o.getObjVal? "axisCounts", o.getObjVal? "label" with
  | .ok aj, _ => do
      pure (.grid (← (← arrOf aj).mapM natStrOf) (← (← arrOf (← field o "coords")).mapM intOf)
        (← (← arrOf (← field o "neighbours")).mapM heapCodeOf))
  | _, .ok lj => do pure (.label (← heapCodeOf lj))
  | _, _ => throw "a neighbour output of no known shape"

/-- A `neighbour.json` input, by its keys: `{box, label}` or `{box, coords, depth}`. -/
def nbRun (i : Json) : Except String (Except NumRefusal NbOut) :=
  match i.getObjVal? "label", i.getObjVal? "coords" with
  | .ok lj, _ => do
      let rb ← rootBoxOf (← field i "box")
      let u ← heapCodeOf lj
      pure (.ok (.grid (axisCounts rb (codeDepth u)) (labelCoords rb u) (neighbourLabels rb u)))
  | _, .ok cj => do
      let rb ← rootBoxOf (← field i "box")
      let cs ← (← arrOf cj).mapM intOf
      let j ← natOf (← field i "depth")
      pure (NbOut.label <$> coordsLabel rb j cs)
  | _, _ => throw "a neighbour input of no known shape"

/-- A `neighbour.json` output changed, one field at a time: the first axis count, coordinate or neighbour (none when
the list is empty), or the label, raised. -/
def nbBump (o : Json) : Except String (List Json) :=
  match o.getObjVal? "axisCounts", o.getObjVal? "label" with
  | .ok _, _ =>
      mutations o ["axisCounts", "coords", "neighbours"] (fun _ v => do
        match ← bumpFirst v with
        | some v' => pure [v']
        | none => pure [])
  | _, .ok _ => mutations o ["label"] (fun _ v => do pure [← plusOne v])
  | _, _ => pure []

/-! ### double.json -/

/-- The writer's case: `doubleFromBits` of a bit pattern (`{dyadic}`; refusals `BadBits`, `NotFinite`). -/
def doubleCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  let b ← natStrOf (← field i "bits")
  caseN cid (objJ [("bits", .ok (integerJ (b : ℤ)))])
    ((fun (d : Dyadic) => objJ [("dyadic", dyadicJ d)]) <$> doubleFromBits b)

/-- A `double.json` output `{dyadic}`. -/
def doubleOutOf (o : Json) : Except String Dyadic := do
  dyadicOf (← field o "dyadic")

/-- A `double.json` input `{bits}`, a natural number. -/
def doubleRun (i : Json) : Except String (Except NumRefusal Dyadic) := do
  pure (doubleFromBits (← natStrOf (← field i "bits")))

/-- A `double.json` output changed: the dyadic plus one. -/
def doubleBump (o : Json) : Except String (List Json) :=
  mutations o ["dyadic"] (fun _ v => do pure [← plusOneD v])

/-! ### cell.json -/

/-- The writer's case, by the input's keys: `{box, label}` gives `{cell, depth, turns}`; `{box, point}` gives
`{inRoot}`; `{a, b}` gives `{ancestorOrSelf}` (Spec.hs `cellCases`). -/
def cellCase (c : Json) : Except String JValue := do
  let cid ← strOf (← field c "id")
  let i ← field c "input"
  match i.getObjVal? "label", i.getObjVal? "point", i.getObjVal? "a" with
  | .ok lj, _, _ =>
      let rb ← rootBoxOf (← field i "box")
      let v ← heapCodeOf lj
      caseN cid (objJ [("box", rootBoxJ rb), ("label", .ok (heapCodeJ v))])
        (.ok (objJ [("cell", rootBoxJ (cellBox rb v)), ("depth", .ok (integerJ (codeDepth v : ℤ))),
                    ("turns", .ok (.arr ((codeTurns v).map JValue.bool)))]))
  | _, .ok pj, _ =>
      let rb ← rootBoxOf (← field i "box")
      let pt ← pointOf pj
      caseN cid (objJ [("box", rootBoxJ rb), ("point", pointJ pt)]) (.ok (objJ [("inRoot", .ok (.bool (inRoot rb pt)))]))
  | _, _, .ok aj =>
      let a ← heapCodeOf aj
      let b ← heapCodeOf (← field i "b")
      caseN cid (objJ [("a", .ok (heapCodeJ a)), ("b", .ok (heapCodeJ b))])
        (.ok (objJ [("ancestorOrSelf", .ok (.bool (isAncestorOrSelf a b)))]))
  | _, _, _ => throw s!"{cid}: a cell input of no known shape"

/-- `cell.json`'s outputs, one per input shape. -/
inductive CellOut where
  | box (cell : RootBox) (depth : ℕ) (turns : List Bool)
  | inside (b : Bool)
  | anc (b : Bool)
  deriving DecidableEq, Repr

/-- A `cell.json` output, by its keys. -/
def cellOutOf (o : Json) : Except String CellOut :=
  match o.getObjVal? "cell", o.getObjVal? "inRoot", o.getObjVal? "ancestorOrSelf" with
  | .ok cj, _, _ => do
      pure (.box (← rootBoxOf cj) (← natStrOf (← field o "depth")) (← (← arrOf (← field o "turns")).mapM boolOf))
  | _, .ok b, _ => do pure (.inside (← boolOf b))
  | _, _, .ok b => do pure (.anc (← boolOf b))
  | _, _, _ => throw "a cell output of no known shape"

/-- A `cell.json` input, by its keys: `{box, label}`, `{box, point}` or `{a, b}`. -/
def cellRun (i : Json) : Except String (Except NumRefusal CellOut) :=
  match i.getObjVal? "label", i.getObjVal? "point", i.getObjVal? "a" with
  | .ok lj, _, _ => do
      let rb ← rootBoxOf (← field i "box")
      let v ← heapCodeOf lj
      pure (.ok (.box (cellBox rb v) (codeDepth v) (codeTurns v)))
  | _, .ok pj, _ => do
      let rb ← rootBoxOf (← field i "box")
      let pt ← pointOf pj
      pure (.ok (.inside (inRoot rb pt)))
  | _, _, .ok aj => do
      let a ← heapCodeOf aj
      let b ← heapCodeOf (← field i "b")
      pure (.ok (.anc (isAncestorOrSelf a b)))
  | _, _, _ => throw "a cell input of no known shape"

/-- A cell's turns changed: the first turn negated, or a turn added to the root's none. -/
def turnAlt (v : Json) : Except String (List Json) := do
  match ← arrOf v with
  | t :: ts => pure [Json.arr ((← negB t) :: ts).toArray]
  | [] => pure [Json.arr #[Json.bool false]]

/-- A `cell.json` output changed, one field at a time: the cell's first corner or exponent, the depth raised, the first
turn negated (a turn added to the root's none), or the boolean negated. -/
def cellBump (o : Json) : Except String (List Json) :=
  match o.getObjVal? "cell", o.getObjVal? "inRoot", o.getObjVal? "ancestorOrSelf" with
  | .ok _, _, _ =>
      mutations o ["cell", "depth", "turns"] (fun key v =>
        match key with
        | "cell" => boxAlts v
        | "depth" => do pure [← plusOne v]
        | _ => turnAlt v)
  | _, .ok _, _ => mutations o ["inRoot"] (fun _ v => do pure [← negB v])
  | _, _, .ok _ => mutations o ["ancestorOrSelf"] (fun _ v => do pure [← negB v])
  | _, _, _ => pure []

/-! ### The table: the seven files, in Spec.hs `vectorFiles`' order -/

/-- L0's seven files: each one's header (Spec.hs `vectorFiles`: the maths, the Haskell that specifies it, the Scala it
binds, the seeds its cases were drawn from, the exact fields), the case count the committed set pins (vectors/README.md),
the writer's case and the CHECK's. The ONE table the CHECK, the golden and the exe read. -/
def l0Level : LevelSpec :=
  { level := "L0",
    generator := "SplitMix64 (L1mdeT4.mkSplitMix): Spec.hs randomDyadic, uniformBits 40",
    seed := l0Seed,
    files :=
      [ { name := "root-box",
          maths := "Dfn-RootBoxR with About R (a zero width), R+ of Rmk-Bursts, Dfn-RootBoxC with the encoding's A (Rmk-RootChoice)",
          reference := [("haskell", "L1mdeNumbers.rootBoxR, rootBoxRPlus, rootCentred"),
                        ("scala", "ExactRootBox.rootOf (R, Rplus, centred: subBox(A), K, |A|)")],
          seeds := [("hulls", l0Seed)],
          exact := ["output.A", "output.K", "output.box", "output.cube", "refusal.kind"],
          count := 84,
          source := .rebuild rootBoxCase,
          check := checkCase rootOutOf rootRun,
          bump := rootBump },
        { name := "cell-index",
          maths := "Lem-CellIndex: the index floor((x - a) 2^(p - k)) and its display",
          reference := [("haskell", "L1mdeNumbers.cellIndex, cellIndexMod"),
                        ("scala", "L0Exact: L0.cellIndex, L0.cellIndexMod, over ExactLabeller's Dyadic.floorScaled (L0VectorsSpec reads this file)")],
          seeds := [("hulls", l0Seed), ("fractions", l0Seed + 1), ("deep", l0Seed + 6)],
          exact := ["output.display", "output.index", "refusal.kind"],
          count := 413,
          source := .rebuild cellIndexCase,
          check := checkCase indexOutOf indexRun,
          bump := indexBump },
        { name := "label",
          maths := "Lem-RootBoxR (iii), Lem-RootBoxC (ii), Lem-CellIndex: the heap code of a point's depth-D cell",
          reference := [("haskell", "L1mdeNumbers.labelAt"),
                        ("scala", "ExactRootBox.label / labeller, through L0.labelAt, which takes doubles only: every point here is a double (vectors/README.md, the domains)")],
          seeds := [("hulls", l0Seed), ("fractions", l0Seed + 2), ("deep", l0Seed + 7)],
          exact := ["output.label", "refusal.kind"],
          count := 273,
          source := .rebuild labelCase,
          check := checkCase labelOutOf labelRun,
          bump := labelBump },
        { name := "numbers",
          maths := "the dyadics m 2^k (one canonical form), the ulp of a double (About R), heap codes' common ancestor",
          reference := [("haskell", "L1mdeNumbers.ulpExp, addD, subD, mulD, mulPow2, floorD, compare, rationalToDyadic, commonAncestor"),
                        ("scala", "Dyadic (exact arithmetic), java.lang.Math.ulp, ExactRootBox.commonAncestor")],
          seeds := [("dyadics", l0Seed + 4)],
          exact := ["output.add", "output.ancestor", "output.cmp", "output.dyadic", "output.floorX", "output.mul",
                    "output.mulPow2X3", "output.sub", "output.ulpExp", "refusal.kind"],
          count := 76,
          source := .rebuild numbersCase,
          check := checkCase numOutOf numRun,
          bump := numBump },
        { name := "neighbour",
          maths := "Prop-NeighbourLabels (ii), (iii): the grid coordinates of a label, their inverse, the neighbour labels",
          reference := [("haskell", "L1mdeNumbers.axisCounts, labelCoords, coordsLabel, neighbourLabels"),
                        ("scala", "L0Exact: L0.axisCounts, labelCoords, coordsLabel, neighbourLabels (L0VectorsSpec reads this file)")],
          seeds := [("hulls", l0Seed), ("labels", l0Seed + 5)],
          exact := ["output.axisCounts", "output.coords", "output.label", "output.neighbours", "refusal.kind"],
          count := 36,
          source := .rebuild neighbourCase,
          check := checkCase nbOutOf nbRun,
          bump := nbBump },
        { name := "double",
          maths := "IEEE 754 binary64: a double's bit pattern as its dyadic (every finite double is one); an infinity or a NaN refused",
          reference := [("haskell", "L1mdeNumbers.doubleFromBits"),
                        ("scala", "L0Exact: L0.doubleFromBits (refusals BadBits, NotFinite), over ExactLabel's Dyadic.of on java.lang.Double.longBitsToDouble (L0VectorsSpec reads this file)")],
          seeds := [("bits", l0Seed + 8)],
          exact := ["output.dyadic", "refusal.kind"],
          count := 34,
          source := .rebuild doubleCase,
          check := checkCase doubleOutOf doubleRun,
          bump := doubleBump },
        { name := "cell",
          maths := "the regular scheme on a root box: a cell's box, depth and turns; inRoot, half-open (an upper face outside); the ancestry of heap codes",
          reference := [("haskell", "L1mdeNumbers.cellBox, codeDepth, codeTurns, inRoot, isAncestorOrSelf"),
                        ("scala", "ExactRootBox.subBox (cellBox); L0Exact: Heap.depth (codeDepth), L0.codeTurns, L0.inRoot, L0.isAncestorOrSelf (L0VectorsSpec reads this file)")],
          seeds := [("hulls", l0Seed), ("labels", l0Seed + 9)],
          exact := ["output.ancestorOrSelf", "output.cell", "output.depth", "output.inRoot", "output.turns"],
          count := 128,
          source := .rebuild cellCase,
          check := checkCase cellOutOf cellRun,
          bump := cellBump } ] }

end ProveDog.RegularPaving.Numbers.VectorSpec
