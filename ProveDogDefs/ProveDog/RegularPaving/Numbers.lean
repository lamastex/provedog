/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init

/-!
# L0 of the L1MDE spines, numbers and addresses: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Numbers. Of the three layers (definitions, statements, proofs), this is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Numbers`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Numbers`).
It holds no theorem.

New in the release: it has no v4.32 source. It is layer C of the L1MDE spines: the COMPUTABLE twin of the Haskell reference `spark/l1mde-reference/L1mdeNumbers.hs`, with the same
names, constructors and cases, over `ℤ`, `ℕ`, `ℚ` and `List` only, every definition total and computable (no
`noncomputable`), so `#eval` can run it on the shared vectors (`spark/l1mde-reference/vectors/`). The book: Dfn-RootBoxR, Lem-RootBoxR, Dfn-RootBoxC, Lem-RootBoxC,
About R, Lem-CellIndex, Rmk-Bursts (`R⁺`) and Rmk-RootChoice (the encoding's cell `A`).

- `Dyadic`: `m 2^k`, in ONE canonical form (`Dyadic.Canonical`: `m` odd, or `(m, k) = (0, 0)`), made by the smart
  constructor `mkDyadic`; its value `dyadicToRat`; `addD`, `negD`, `subD`, `mulD`, `mulPow2`, `floorD`, `isIntegralD`;
  its order is the order of the values (the Haskell's `instance Ord Dyadic`, through `dyadicToRat`).
- `doubleFromBits`: a double's IEEE 754 binary64 bit pattern as its dyadic, the one place a float enters; refused
  outside `[0, 2^64)` (`BadBits`) and on an infinity or a NaN (`NotFinite`).
- `HeapCode`: a cell's label, root `1`, children `2v` and `2v + 1` (the cross-spine label, S5); `childCode`,
  `codeDepth`, `codeTurns`, `isAncestorOrSelf`, `commonAncestor`.
- `RootBox`: the half-open box `∏_j [a_j, a_j + 2^(k_j))` as (corners, exponents); `ulpExp`, `rootBoxR` (Dfn-RootBoxR),
  `rootBoxRPlus` (`R⁺`, Rmk-Bursts), `rootBoxC` (Dfn-RootBoxC), `rootCentred` (Rmk-RootChoice's encoding), `cellBox`,
  `inRoot`.
- `cellIndex` (Lem-CellIndex's definition), `cellIndexMod` (its display), `splitAxes` (the first widest side, ties to
  the lowest axis), `labelAt` (the heap code of a point's depth-`D` cell, from its integer cell indices).
- Prop-NeighbourLabels: `axisCounts` (`n_i(j)`), `labelCoords` (the grid coordinates `c(u)`), `interleaveCoords` and
  `coordsLabel` (their inverse, refused off the grid), `gridAround` and `neighbourLabels` (the cells whose closures
  meet `u`'s, from the label alone).
- `NumRefusal`: the refusals, with the Haskell's constructors (`OffGrid`, `BadBits` and `NotFinite` included).

Half-open: every box of the spines (a root `R`, `R⁺` or `C_K`, the encoding's cell `A`'s box, a cell's box) is
`∏_j [a_j, a_j + 2^(k_j))`, and `inRoot`, `cellIndex` and `labelAt` refuse a point on an upper face. A box closed on
its upper face (Locate's `bookCell`, closed at the root box's top face) never meets the data there: Dfn-RootBoxR and
`R⁺` give `M_j < a_j + 2^(k_j)` (Lem-RootBoxR (i), the doubling rule), Dfn-RootBoxC gives `x_j < 2^K`
(Lem-RootBoxC (i)), and `A`'s box holds the hull's corners, so the closed and the half-open readings agree on every
data point. A hull is the data's, so its ends are doubles: `rootBoxR` and `rootBoxRPlus` refuse, axis by axis and
at any width, an inverted axis (`HullInverted`), then a minimum, then a maximum that is no double (`NotADouble`).

How the twin reads the Haskell (each a mechanical change, named here once):
- `Either NumRefusal a` is `Except NumRefusal a`, `Maybe` is `Option`, `Integer` is `ℤ`, `Natural` is `ℕ`.
- The Haskell's `Dyadic` hides its constructor, so every value is canonical by construction. Here `Dyadic` is a
  structure whose constructor is public: canonicity is the predicate `Dyadic.Canonical`, and the Statements layer states
  that `mkDyadic` and every operation return canonical dyadics. `HeapCode` likewise: `HeapCode.Valid` is `1 ≤ v`.
- A `where` clause or a list comprehension becomes a named helper, defined just before its user (`mkDyadicGo`,
  `codeDepthGo`, `codeTurnsGo`, `commonAncestorGo`, `hullAxisExp`, `hullAxis`, `hullAxes`, `leastPowGo`, `widestFrom`,
  `widest`, `lowerAt`, `splitAxesGo`, `cellUpd`, `cellUpdFrom`, `cellStep`, `inAxes`, `bitAt`, `bitsAt`, `countAxis`,
  `runningCountsGo`, `firstInverted`, `axisCountsFrom`, `labelCoordsDigits`, `labelCoordsFrom`, `interleavePositions`,
  `interleaveSpread`, `interleaveSum`, `coordsLabelOffGrid`); `traverse` over `zip [0 ..] xs` is a recursion carrying the index; the
  `Data.Map` of `labelAt` and `runningCounts` is a lookup by index (`l[j]?`) and a count over the axes seen so far.
- Recursion is structural, or on `ℕ` with the measure `n / 2 < n` proved by `omega` (as Labels' `dec`). The two
  unbounded searches carry fuel that provably never runs out: `mkDyadicGo` (`|m|` halvings suffice) and `leastPowGo`
  (`2 ^ K ≥ t` holds by `K = t`).
- `bitLength` is computed on the natural number `n.toNat` (`bitLengthNat`); the Haskell's `bitLength n` is `0` for
  `n ≤ 0`, as `bitLengthNat 0` is.
- `doubleFromBits` follows `NumRefusal`, whose constructors it refuses with (the Haskell has it after `floorD`); its
  `where` values are `let`s, as `ulpExp`'s are, the pair `(m, k)` named `mk`.
- The order on `Dyadic` compares the values in `ℚ` (decided by core's `Rat` order), as the Haskell's `compare` does.

Out of scope: the Haskell's `ExactReal` stream and the JSON encoders (`objJ`, `dyadicJ`, `heapCodeJ`, `rootBoxJ`,
`integerJ`); no JSON in Lean.

Name note: Mathlib at the pin has the modules `Mathlib.Data.Dyadic` and `Mathlib.Data.Dyadic.Basic` (its module index,
archived), and Lean core is not read here. The `Dyadic` here is `ProveDog.RegularPaving.Numbers.Dyadic`, the Haskell's
`m 2^k` (the vectors' `{"k", "m"}` form, a two-field constructor `#eval` and the vectors rely on), and inside this
namespace the bare name resolves to it: the Statements build green. Never `open ProveDog.RegularPaving.Numbers` where a root-level `Dyadic` is in scope.
Rule 5: no alias; a later row bridges it to the upstream type by a map proved to agree with `dyadicToRat`, after a recorded search.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Numbers

/-! ### Dyadic numbers -/

/-- `m 2^k` (Haskell `data Dyadic = Dyadic Integer Integer`). Canonical when `m` is odd, or `m = 0` and `k = 0`
(`Dyadic.Canonical`); `mkDyadic` makes the canonical form of any `(m, k)`. -/
structure Dyadic where
  /-- the mantissa `m` -/
  m : ℤ
  /-- the exponent `k` -/
  k : ℤ
  deriving DecidableEq, Repr

/-- The canonical form (vectors/README.md): `m` odd, or `(m, k) = (0, 0)`. -/
def Dyadic.Canonical (d : Dyadic) : Prop := (d.m = 0 ∧ d.k = 0) ∨ d.m % 2 = 1

instance (d : Dyadic) : Decidable d.Canonical := by
  unfold Dyadic.Canonical
  infer_instance

/-- `mkDyadic`'s loop (Haskell: `mkDyadic m k | m == 0 = Dyadic 0 0 | even m = mkDyadic (m quot 2) (k + 1) |
otherwise = Dyadic m k`), with fuel: each step halves an even `m ≠ 0`, so `|m|` steps always suffice and the fuel-`0`
case is reached only with `m = 0`. -/
def mkDyadicGo : ℕ → ℤ → ℤ → Dyadic
  | 0, m, k => if m = 0 then ⟨0, 0⟩ else ⟨m, k⟩
  | fuel + 1, m, k =>
      if m = 0 then ⟨0, 0⟩ else if m % 2 = 0 then mkDyadicGo fuel (m / 2) (k + 1) else ⟨m, k⟩

/-- Any `(m, k)` to its canonical form (Haskell `mkDyadic`). -/
def mkDyadic (m k : ℤ) : Dyadic := mkDyadicGo m.natAbs m k

/-- Haskell `dyadicParts`: `(m, k)`. -/
def dyadicParts (d : Dyadic) : ℤ × ℤ := (d.m, d.k)

/-- The value `m 2^k` (Haskell `dyadicToRational`). -/
def dyadicToRat : Dyadic → ℚ
  | ⟨m, k⟩ => if 0 ≤ k then ((m * 2 ^ k.toNat : ℤ) : ℚ) else (m : ℚ) / ((2 ^ (-k).toNat : ℕ) : ℚ)

/-- Haskell `log2Exact`: `some e` when `n = 2 ^ e`, else `none`. -/
def log2Exact (n : ℕ) : Option ℕ :=
  if n = 1 then some 0
  else if h : n ≤ 1 then none
  else if n % 2 = 0 then (log2Exact (n / 2)).map (· + 1)
  else none
decreasing_by omega

/-- A rational whose denominator is a power of two, as a dyadic (Haskell `rationalToDyadic`). -/
def rationalToDyadic (r : ℚ) : Option Dyadic :=
  match log2Exact r.den with
  | some e => some (mkDyadic r.num (-(e : ℤ)))
  | none => none

/-- The order of the values (Haskell `instance Ord Dyadic`: `compare` through `dyadicToRational`). -/
instance : LE Dyadic := ⟨fun a b => dyadicToRat a ≤ dyadicToRat b⟩

/-- The strict order of the values. -/
instance : LT Dyadic := ⟨fun a b => dyadicToRat a < dyadicToRat b⟩

instance (a b : Dyadic) : Decidable (a ≤ b) := inferInstanceAs (Decidable (dyadicToRat a ≤ dyadicToRat b))

instance (a b : Dyadic) : Decidable (a < b) := inferInstanceAs (Decidable (dyadicToRat a < dyadicToRat b))

/-- Haskell `addD`: both mantissas scaled to the smaller exponent, then normalised. -/
def addD : Dyadic → Dyadic → Dyadic
  | ⟨m1, k1⟩, ⟨m2, k2⟩ =>
      let k := min k1 k2
      mkDyadic (m1 * 2 ^ (k1 - k).toNat + m2 * 2 ^ (k2 - k).toNat) k

/-- Haskell `negD`. -/
def negD : Dyadic → Dyadic
  | ⟨m, k⟩ => ⟨-m, k⟩

/-- Haskell `subD`. -/
def subD (a b : Dyadic) : Dyadic := addD a (negD b)

/-- Haskell `mulD`. -/
def mulD : Dyadic → Dyadic → Dyadic
  | ⟨m1, k1⟩, ⟨m2, k2⟩ => mkDyadic (m1 * m2) (k1 + k2)

/-- `x 2^e` (Haskell `mulPow2`). -/
def mulPow2 : Dyadic → ℤ → Dyadic
  | ⟨m, k⟩, e => mkDyadic m (k + e)

/-- The greatest integer at most `x` (Haskell `floorD`; `ℤ` division by a positive divisor is the floor). -/
def floorD : Dyadic → ℤ
  | ⟨m, k⟩ => if 0 ≤ k then m * 2 ^ k.toNat else m / 2 ^ (-k).toNat

/-- The value is an integer (Haskell `isIntegralD`): `k ≥ 0`, which on a canonical dyadic (`m` odd, or `(0, 0)`) holds
exactly when `m 2^k` is an integer. -/
def isIntegralD (d : Dyadic) : Bool := decide (0 ≤ d.k)

/-- The integer `2^e` as a dyadic (Haskell `pow2D`). -/
def pow2D (e : ℤ) : Dyadic := ⟨1, e⟩

/-- The bits of a natural number: `2^(b-1) ≤ n < 2^b` for `n ≥ 1`, and `0` for `n = 0`. -/
def bitLengthNat (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + bitLengthNat (n / 2)
decreasing_by omega

/-- Haskell `bitLength`: the bits of a positive integer, `0` for `n ≤ 0`. -/
def bitLength (n : ℤ) : ℤ := (bitLengthNat n.toNat : ℤ)

/-! ### Refusals -/

/-- The refusals (Haskell `data NumRefusal`, the same constructors). -/
inductive NumRefusal where
  | BadHeapCode (n : ℤ)
  | NoAxes
  | NoPoints
  | AxesMismatch
  | HullInverted (j : ℕ)
  | NotADouble (d : Dyadic)
  | DepthMismatch
  | NotInRoot
  | NeedOneBisection
  | UnalignedCorner
  | OffGrid (i : ℕ) (c : ℤ) (n : ℕ)
  | BadBits (b : ℕ)
  | NotFinite (b : ℕ)
  deriving DecidableEq, Repr

/-- Haskell `renderNumRefusal`. -/
def renderNumRefusal : NumRefusal → String
  | NumRefusal.BadHeapCode n => s!"a heap code is at least 1, got {n}"
  | NumRefusal.NoAxes => "a box needs at least one axis"
  | NumRefusal.NoPoints => "the centred cube needs at least one point"
  | NumRefusal.AxesMismatch => "the axes disagree in number"
  | NumRefusal.HullInverted j => s!"axis {j}: the hull's maximum is below its minimum"
  | NumRefusal.NotADouble d => s!"{d.m} 2^{d.k} is no finite double (a zero width takes its ulp)"
  | NumRefusal.DepthMismatch => "a common ancestor needs two cells of one depth"
  | NumRefusal.NotInRoot => "the point lies outside the root box"
  | NumRefusal.NeedOneBisection => "Lem-CellIndex's display needs p >= 1"
  | NumRefusal.UnalignedCorner =>
      "Lem-CellIndex's display needs a 2^(p - k) to be an integer (the corner on the grid of 2^(k - p))"
  | NumRefusal.OffGrid i c n => s!"axis {i}: the grid coordinate {c} lies outside [0, 2^{n})"
  | NumRefusal.BadBits b => s!"a double's bit pattern lies in [0, 2^64), got {b}"
  | NumRefusal.NotFinite b => s!"the bit pattern {b} is an infinity or a NaN, no finite double"

/-! ### A double's bit pattern -/

/-- The finite double whose IEEE 754 binary64 bit pattern is `b` (the sign bit, 11 exponent bits, 52 fraction bits
`f`), as a dyadic (Haskell `doubleFromBits`): `f 2^-1074` for the exponent field `0` (zero and the subnormals),
`(2^52 + f) 2^(E - 1075)` for a normal field `E`, negated when the sign bit is set; both zeros are `(0, 0)`. Refused: a
pattern outside `[0, 2^64)` (`BadBits`), and the field `2047`, an infinity or a NaN, no finite double (`NotFinite`). -/
def doubleFromBits (b : ℕ) : Except NumRefusal Dyadic :=
  let field : ℤ := (((b / 2 ^ 52) % 2048 : ℕ) : ℤ)
  let frac : ℤ := ((b % 2 ^ 52 : ℕ) : ℤ)
  let mk : ℤ × ℤ := if field = 0 then (frac, -1074) else (frac + 2 ^ 52, field - 1075)
  if 2 ^ 64 ≤ b then Except.error (NumRefusal.BadBits b)
  else if field = 2047 then Except.error (NumRefusal.NotFinite b)
  else Except.ok (mkDyadic (if 2 ^ 63 ≤ b then -mk.1 else mk.1) mk.2)

/-! ### Heap codes -/

/-- A cell's label (Haskell `newtype HeapCode = HeapCode Natural`): root `1`, children `2v` (left, the lower half) and
`2v + 1` (right). Valid when `1 ≤ v` (`HeapCode.Valid`). -/
structure HeapCode where
  /-- the heap code `v` -/
  val : ℕ
  deriving DecidableEq, Repr

/-- A heap code is at least `1`. -/
def HeapCode.Valid (v : HeapCode) : Prop := 1 ≤ v.val

instance (v : HeapCode) : Decidable v.Valid := by
  unfold HeapCode.Valid
  infer_instance

/-- Haskell `mkHeapCode`: refused below `1`. -/
def mkHeapCode (n : ℤ) : Except NumRefusal HeapCode :=
  if 1 ≤ n then Except.ok (HeapCode.mk n.toNat) else Except.error (NumRefusal.BadHeapCode n)

/-- Haskell `heapCodeNatural`. -/
def heapCodeNatural (v : HeapCode) : ℕ := v.val

/-- Haskell `rootCode`. -/
def rootCode : HeapCode := HeapCode.mk 1

/-- The left (`false`) or right (`true`) child (Haskell `childCode`). -/
def childCode (v : HeapCode) (right : Bool) : HeapCode :=
  HeapCode.mk (2 * v.val + (if right then 1 else 0))

/-- `codeDepth`'s loop (Haskell `go x | x <= 1 = 0 | otherwise = 1 + go (x quot 2)`). -/
def codeDepthGo (x : ℕ) : ℕ :=
  if h : x ≤ 1 then 0 else 1 + codeDepthGo (x / 2)
decreasing_by omega

/-- The depth of a heap code (Haskell `codeDepth`). -/
def codeDepth (v : HeapCode) : ℕ := codeDepthGo v.val

/-- `codeTurns`' loop (Haskell `go v acc | v <= 1 = acc | otherwise = go (v quot 2) (odd v : acc)`). -/
def codeTurnsGo (v : ℕ) (acc : List Bool) : List Bool :=
  if h : v ≤ 1 then acc else codeTurnsGo (v / 2) ((v % 2 == 1) :: acc)
termination_by v
decreasing_by omega

/-- `v`'s turns from the root, the first turn first (`true`: right, the upper half) (Haskell `codeTurns`). -/
def codeTurns (v : HeapCode) : List Bool := codeTurnsGo v.val []

/-- `a` is `b` or one of its ancestors (Haskell `isAncestorOrSelf`). -/
def isAncestorOrSelf (a b : HeapCode) : Bool :=
  decide (codeDepth a ≤ codeDepth b) && b.val / 2 ^ (codeDepth b - codeDepth a) == a.val

/-- `commonAncestor`'s loop (Haskell `go x y = if x == y then HeapCode x else go (x quot 2) (y quot 2)`). -/
def commonAncestorGo (x y : ℕ) : ℕ :=
  if h : x = y then x else commonAncestorGo (x / 2) (y / 2)
termination_by x + y
decreasing_by omega

/-- The deepest common ancestor of two cells of one depth, their common prefix (Haskell `commonAncestor`; the Scala's
`ExactRootBox.commonAncestor`). -/
def commonAncestor (a b : HeapCode) : Except NumRefusal HeapCode :=
  if codeDepth a ≠ codeDepth b then Except.error NumRefusal.DepthMismatch
  else Except.ok (HeapCode.mk (commonAncestorGo a.val b.val))

/-! ### Root boxes -/

/-- `∏_j [a_j, a_j + 2^(k_j))`: corners and exponents, one per axis, `d ≥ 1` (Haskell `data RootBox`). -/
structure RootBox where
  /-- the corners `a_j` -/
  corners : List Dyadic
  /-- the exponents `k_j` -/
  exponents : List ℤ
  deriving DecidableEq, Repr

/-- Haskell `mkRootBox`: at least one axis, one exponent per corner. -/
def mkRootBox (cs : List Dyadic) (ks : List ℤ) : Except NumRefusal RootBox :=
  if cs.isEmpty then Except.error NumRefusal.NoAxes
  else if cs.length ≠ ks.length then Except.error NumRefusal.AxesMismatch
  else Except.ok (RootBox.mk cs ks)

/-- Haskell `rbCorners`. -/
def rbCorners (rb : RootBox) : List Dyadic := rb.corners

/-- Haskell `rbExponents`. -/
def rbExponents (rb : RootBox) : List ℤ := rb.exponents

/-- The exponent of the unit in the last place of the finite double whose value is `d` (Java's `Math.ulp`): `E - 52`
for a normal double with `2^E ≤ |d| < 2^(E+1)`, and `-1074` for zero and the subnormals; refused when `d` is no finite
double (Haskell `ulpExp`). -/
def ulpExp (d : Dyadic) : Except NumRefusal ℤ :=
  let b : ℤ := bitLength (d.m.natAbs : ℤ)
  let e : ℤ := d.k + b - 1
  if d.m = 0 then Except.ok (-1074)
  else if b > 53 ∨ d.k < -1074 ∨ e > 1023 then Except.error (NumRefusal.NotADouble d)
  else if e < -1022 then Except.ok (-1074)
  else if d.k < e - 52 then Except.error (NumRefusal.NotADouble d)
  else Except.ok (e - 52)

/-- `rootBoxHull`'s `e0` on one axis: the ulp's exponent of `m_j` on a zero width (About R), else `wk + bitLength wm`
for the width `w = wm 2^wk`, so that `2^(e-1) ≤ w < 2^e`. The test `hi = lo` is structural equality of the two
dyadics, which is equality of their values only because every dyadic entering here is canonical (`mkDyadic`,
`Dyadic.Canonical`): a non-canonical pair of equal value would take the width branch. -/
def hullAxisExp (lo hi : Dyadic) : Except NumRefusal ℤ :=
  if hi = lo then ulpExp lo
  else
    let w := subD hi lo
    Except.ok (w.k + bitLength w.m)

/-- `rootBoxHull`'s `axis` on axis `j` with hull `[lo, hi]` (Dfn-RootBoxR; with `unitFloor`, `e` floored at `0`, `R⁺`):
refused, in order, on an inverted axis (`HullInverted j`), then on a minimum and then a maximum that is no double
(`ulpExp`'s `NotADouble`), at any width; else the corner `a = 2^e floor(lo / 2^e)` and the exponent `e`, plus one if
`hi ≥ a + 2^e`. -/
def hullAxis (unitFloor : Bool) (j : ℕ) (lo hi : Dyadic) : Except NumRefusal (Dyadic × ℤ) :=
  if hi < lo then Except.error (NumRefusal.HullInverted j)
  else do
    let _ ← ulpExp lo
    let _ ← ulpExp hi
    let e0 ← hullAxisExp lo hi
    let e : ℤ := if unitFloor then max e0 0 else e0
    let a := mkDyadic (floorD (mulPow2 lo (-e))) e
    let k : ℤ := if addD a (pow2D e) ≤ hi then e + 1 else e
    pure (a, k)

/-- `traverse axis (zip [0 ..] hull)`, the index carried from `j`. -/
def hullAxes (unitFloor : Bool) : ℕ → List (Dyadic × Dyadic) → Except NumRefusal (List (Dyadic × ℤ))
  | _, [] => Except.ok []
  | j, (lo, hi) :: rest => do
      let ax ← hullAxis unitFloor j lo hi
      let axs ← hullAxes unitFloor (j + 1) rest
      pure (ax :: axs)

/-- Haskell `rootBoxHull`: Dfn-RootBoxR (`unitFloor = false`) or `R⁺` (`unitFloor = true`) from the box hull, one
`(m_j, M_j)` per axis. Refused axis by axis in order: an inverted axis, then a minimum, then a maximum that is no
double; then no axis. -/
def rootBoxHull (unitFloor : Bool) (hull : List (Dyadic × Dyadic)) : Except NumRefusal RootBox := do
  let axes ← hullAxes unitFloor 0 hull
  mkRootBox (axes.map Prod.fst) (axes.map Prod.snd)

/-- Dfn-RootBoxR from the box hull (Haskell `rootBoxR`); on a zero width `e_j` is the ulp's exponent of `m_j` (About R).
The hull is the data's, so its coordinates are doubles on every axis, of any width. -/
def rootBoxR (hull : List (Dyadic × Dyadic)) : Except NumRefusal RootBox := rootBoxHull false hull

/-- `R⁺` of Rmk-Bursts: Dfn-RootBoxR with each `e_j` replaced by `max(e_j, 0)` (Haskell `rootBoxRPlus`). -/
def rootBoxRPlus (hull : List (Dyadic × Dyadic)) : Except NumRefusal RootBox := rootBoxHull true hull

/-- `rootBoxC`'s `leastPow t k = if 2 ^ k >= t then k else leastPow t (k + 1)`, with fuel. -/
def leastPowGo : ℕ → ℤ → ℕ → ℕ
  | 0, _, k => k
  | fuel + 1, t, k => if t ≤ (2 : ℤ) ^ k then k else leastPowGo fuel t (k + 1)

/-- The least `K ≥ 0` with `2 ^ K ≥ t` (fuel `t.toNat` suffices, as `2 ^ K ≥ K + 1`). -/
def leastPow (t : ℤ) : ℕ := leastPowGo t.toNat t 0

/-- Dfn-RootBoxC from the points (Haskell `rootBoxC`): `k_j = floor(x_j)` the unit cube's coordinate, `K` the least
`K ≥ 0` with `2^K ≥ max_j max(kmax_j + 1, -kmin_j)`; the cube `C_K = [-2^K, 2^K)^d`, corners `-2^K`, exponents `K + 1`. -/
def rootBoxC : List (List Dyadic) → Except NumRefusal (ℤ × RootBox)
  | [] => Except.error NumRefusal.NoPoints
  | p0 :: rest =>
      if p0.isEmpty then Except.error NumRefusal.NoAxes
      else if (p0 :: rest).any (fun (p : List Dyadic) => p.length != p0.length) then
        Except.error NumRefusal.AxesMismatch
      else
        let unitsHead : List ℤ := p0.map floorD
        let units : List (List ℤ) := rest.map (fun (p : List Dyadic) => p.map floorD)
        let cols : List (ℤ × ℤ) :=
          units.foldl
            (fun (acc : List (ℤ × ℤ)) (u : List ℤ) =>
              List.zipWith (fun (lh : ℤ × ℤ) (x : ℤ) => (min lh.1 x, max lh.2 x)) acc u)
            (unitsHead.map fun (u : ℤ) => (u, u))
        let t : ℤ := (cols.map fun (lh : ℤ × ℤ) => max (lh.2 + 1) (-lh.1)).foldl max 0
        let kK : ℤ := (leastPow t : ℤ)
        do
          let rb ← mkRootBox (p0.map fun (_ : Dyadic) => negD (pow2D kK)) (p0.map fun (_ : Dyadic) => kK + 1)
          pure (kK, rb)

/-! ### The regular scheme's split axes -/

/-- `widest`'s fold over `zip [0 ..] ks`: keep the first index of the largest exponent. -/
def widestFrom : ℕ × ℤ → ℕ → List ℤ → ℕ × ℤ
  | best, _, [] => best
  | best, i, k :: rest => widestFrom (if k > best.2 then (i, k) else best) (i + 1) rest

/-- `splitAxes`' `widest`: the first axis of the largest exponent (ties to the lowest axis); `none` on no axis. -/
def widest : List ℤ → Option ℕ
  | [] => none
  | k0 :: rest => some (widestFrom (0, k0) 1 rest).1

/-- `[if i == j then k - 1 else k | (i, k) <- zip [0 ..] ks]`, the index carried from `i`. -/
def lowerAt (j : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, k :: rest => (if i = j then k - 1 else k) :: lowerAt j (i + 1) rest

/-- `splitAxes`' `go`. -/
def splitAxesGo : ℕ → List ℤ → List ℕ
  | 0, _ => []
  | n + 1, ks =>
      match widest ks with
      | none => []
      | some j => j :: splitAxesGo n (lowerAt j 0 ks)

/-- The first `n` axes the regular scheme bisects: the first widest side (the largest current exponent), ties to the
lowest axis; each bisection lowers that axis's exponent by one (Haskell `splitAxes`). -/
def splitAxes (rb : RootBox) (n : ℕ) : List ℕ := splitAxesGo n rb.exponents

/-! ### Cell boxes and membership -/

/-- `cellBox`'s `upd i (a, k)`: on the bisected axis `j` the exponent drops by one, and a right turn moves the corner
up by the new side. -/
def cellUpd (j : ℕ) (right : Bool) (i : ℕ) (ak : Dyadic × ℤ) : Dyadic × ℤ :=
  if i = j then ((if right then addD ak.1 (pow2D (ak.2 - 1)) else ak.1), ak.2 - 1) else ak

/-- `zipWith upd [0 ..]`, the index carried from `i`. -/
def cellUpdFrom (j : ℕ) (right : Bool) : ℕ → List (Dyadic × ℤ) → List (Dyadic × ℤ)
  | _, [] => []
  | i, ak :: rest => cellUpd j right i ak :: cellUpdFrom j right (i + 1) rest

/-- `cellBox`'s `step`: one bisection of axis `jr.1`, toward `jr.2`. -/
def cellStep (st : List Dyadic × List ℤ) (jr : ℕ × Bool) : List Dyadic × List ℤ :=
  let ps := cellUpdFrom jr.1 jr.2 0 (List.zip st.1 st.2)
  (ps.map Prod.fst, ps.map Prod.snd)

/-- The box of node `v` of the regular scheme on `rb` (Haskell `cellBox`; the Scala's `ExactRootBox.subBox`): each of
`v`'s turns halves its axis, a right turn moving the corner up by the new side. -/
def cellBox (rb : RootBox) (v : HeapCode) : RootBox :=
  let st := (List.zip (splitAxes rb (codeDepth v)) (codeTurns v)).foldl cellStep (rb.corners, rb.exponents)
  RootBox.mk st.1 st.2

/-- `inRoot`'s `and (zipWith3 ...)`: `a_j ≤ x_j < a_j + 2^(k_j)` on every axis, to the shortest list. -/
def inAxes : List Dyadic → List ℤ → List Dyadic → Bool
  | a :: cs, k :: ks, xj :: xs => (decide (a ≤ xj) && decide (xj < addD a (pow2D k))) && inAxes cs ks xs
  | _, _, _ => true

/-- `x` lies in the box: `a_j ≤ x_j < a_j + 2^(k_j)` on every axis (Haskell `inRoot`). -/
def inRoot (rb : RootBox) (x : List Dyadic) : Bool :=
  x.length == rb.corners.length && inAxes rb.corners rb.exponents x

/-! ### Cell indices and labels -/

/-- Lem-CellIndex's definition on one axis: after `p` bisections the index `floor((x - a) 2^(p - k))`, for
`a ≤ x < a + 2^k` (Haskell `cellIndex`). -/
def cellIndex (a : Dyadic) (k : ℤ) (p : ℕ) (x : Dyadic) : Except NumRefusal ℤ :=
  if x < a ∨ addD a (pow2D k) ≤ x then Except.error NumRefusal.NotInRoot
  else Except.ok (floorD (mulPow2 (subD x a) ((p : ℤ) - k)))

/-- Lem-CellIndex's display: `(floor(x 2^(p - k)) - a 2^(p - k)) mod 2^p`, `p ≥ 1`; no subtraction `x - a`. Answered
only under the lemma's hypotheses, refused as `cellIndex` refuses otherwise: `x` in `[a, a + 2^k)`, and `a 2^(p - k)` an
integer (Haskell `cellIndexMod`). -/
def cellIndexMod (a : Dyadic) (k : ℤ) (p : ℕ) (x : Dyadic) : Except NumRefusal ℤ :=
  if p < 1 then Except.error NumRefusal.NeedOneBisection
  else if x < a ∨ addD a (pow2D k) ≤ x then Except.error NumRefusal.NotInRoot
  else
    let s : ℤ := (p : ℤ) - k
    if !(isIntegralD (mulPow2 a s)) then Except.error NumRefusal.UnalignedCorner
    else Except.ok ((floorD (mulPow2 x s) - floorD (mulPow2 a s)) % 2 ^ p)

/-- `labelAt`'s `bitAt`: the last bit of the cell index of axis `jc.1` after its `jc.2`-th bisection; refused when the
axis is missing from the box or the point. -/
def bitAt (rb : RootBox) (x : List Dyadic) (jc : ℕ × ℕ) : Except NumRefusal ℕ :=
  match rb.corners[jc.1]?, rb.exponents[jc.1]?, x[jc.1]? with
  | some a, some k, some xj =>
      match cellIndex a k jc.2 xj with
      | Except.ok i => Except.ok (i % 2).toNat
      | Except.error r => Except.error r
  | _, _, _ => Except.error NumRefusal.AxesMismatch

/-- `traverse (bitAt axisData)`. -/
def bitsAt (rb : RootBox) (x : List Dyadic) : List (ℕ × ℕ) → Except NumRefusal (List ℕ)
  | [] => Except.ok []
  | jc :: rest => do
      let b ← bitAt rb x jc
      let bs ← bitsAt rb x rest
      pure (b :: bs)

/-- How many times axis `j` occurs in `seen`. -/
def countAxis (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (if i = j then 1 else 0) + countAxis j rest

/-- `runningCounts`' `go`, the axes seen so far in `seen`. -/
def runningCountsGo (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: js => (countAxis j seen + 1) :: runningCountsGo (j :: seen) js

/-- For each position, how many times its axis has occurred so far, itself included (Haskell `runningCounts`). -/
def runningCounts (axes : List ℕ) : List ℕ := runningCountsGo [] axes

/-- The heap code of `x`'s cell at depth `depth`: the bits, in the scheme's order, are the last bits of the axis's cell
index after its `c`-th bisection (left, `0`, is the lower half); no midpoint. Refused for a point of another arity,
and outside the box (Haskell `labelAt`). -/
def labelAt (rb : RootBox) (depth : ℕ) (x : List Dyadic) : Except NumRefusal HeapCode :=
  if x.length ≠ rb.corners.length then Except.error NumRefusal.AxesMismatch
  else if !(inRoot rb x) then Except.error NumRefusal.NotInRoot
  else do
    let axes := splitAxes rb depth
    let bits ← bitsAt rb x (List.zip axes (runningCounts axes))
    pure (HeapCode.mk (bits.foldl (fun (v b : ℕ) => 2 * v + b) 1))

/-! ### Neighbour labels (Prop-NeighbourLabels) -/

/-- `axisCounts`' comprehension over `zip [0 ..] (rbExponents rb)`, the index carried from `i`: for each axis `i`,
how many of `axes` are `i` (the Haskell's `foldl'` count, `countAxis` here). -/
def axisCountsFrom (axes : List ℕ) : ℕ → List ℤ → List ℕ
  | _, [] => []
  | i, _ :: rest => countAxis i axes :: axisCountsFrom axes (i + 1) rest

/-- `n_i(j)` of Prop-NeighbourLabels, one per axis `i`: how many of the first `j` split axes are `i`, so that the cells
of depth `j` have the side `2^(k_i - n_i(j))` on axis `i` and the grid of (i) has `2^(n_i(j))` of them along it
(Haskell `axisCounts`). -/
def axisCounts (rb : RootBox) (j : ℕ) : List ℕ := axisCountsFrom (splitAxes rb j) 0 rb.exponents

/-- `labelCoords`' `digits`: the integer whose binary digits, most significant first, are the bits (right is `1`). -/
def labelCoordsDigits (bits : List Bool) : ℤ :=
  bits.foldl (fun (acc : ℤ) (bit : Bool) => 2 * acc + (if bit then 1 else 0)) 0

/-- `labelCoords`' comprehension over `zip [0 ..] (rbExponents rb)`, the index carried from `i`: the digits of the
turns taken on axis `i`, in the order of the steps. -/
def labelCoordsFrom (steps : List (ℕ × Bool)) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, _ :: rest =>
      labelCoordsDigits ((steps.filter fun (s : ℕ × Bool) => s.1 == i).map Prod.snd) :: labelCoordsFrom steps (i + 1) rest

/-- Prop-NeighbourLabels (ii): the grid coordinates `c(u)` of the node `u`, one per axis; `c_i(u)` is the integer whose
binary digits, most significant first, are `u`'s turns `b_t` with `ι_t = i`, in the order of `t` (Haskell
`labelCoords`). -/
def labelCoords (rb : RootBox) (u : HeapCode) : List ℤ :=
  labelCoordsFrom (List.zip (splitAxes rb (codeDepth u)) (codeTurns u)) 0 rb.exponents

/-- `interleaveCoords`' `positions i`: the positions `t`, counted from `t`, of the entries of `axes` equal to `i`. -/
def interleavePositions (i : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | t, a :: rest => if a = i then t :: interleavePositions i (t + 1) rest else interleavePositions i (t + 1) rest

/-- `interleaveCoords`' `spread`: the positions, last first, each taking the next least significant digit of `c`, at
the bit `j - t` of the code (`ℤ`'s `%` and `/` by `2` are the Haskell's `mod` and `div`). -/
def interleaveSpread (j : ℕ) : List ℕ → ℤ → ℕ
  | [], _ => 0
  | t :: ts, c => (c % 2).toNat * 2 ^ (j - t) + interleaveSpread j ts (c / 2)

/-- `interleaveCoords`' `sum [spread (reverse (positions i)) c | (i, c) <- zip [0 ..] cs]`, the index carried from
`i`. -/
def interleaveSum (axes : List ℕ) : ℕ → List ℤ → ℕ
  | _, [] => 0
  | i, c :: rest =>
      interleaveSpread axes.length (interleavePositions i 1 axes).reverse c + interleaveSum axes (i + 1) rest

/-- Prop-NeighbourLabels (ii), the inverse: the node of depth `j`, the length of `axes` (`ι_1, ..., ι_j`), whose turns
interleave the digits of `c_1, ..., c_d` along the axes, each `c_i` most significant first; the last digit of `c_i`
falls on the last `t` with `ι_t = i`. No range check here: `coordsLabel` refuses a coordinate off the grid (Haskell
`interleaveCoords`). -/
def interleaveCoords (axes : List ℕ) (cs : List ℤ) : HeapCode :=
  HeapCode.mk (2 ^ axes.length + interleaveSum axes 0 cs)

/-- `coordsLabel`'s `[(i, c, n) | (i, c, n) <- zip3 [0 ..] cs ns, c < 0 || c >= 2 ^ n]`, its first entry. -/
def coordsLabelOffGrid : ℕ → List ℤ → List ℕ → Option (ℕ × ℤ × ℕ)
  | i, c :: cs, n :: ns => if c < 0 ∨ (2 : ℤ) ^ n ≤ c then some (i, c, n) else coordsLabelOffGrid (i + 1) cs ns
  | _, _, _ => none

/-- Prop-NeighbourLabels (ii): the node of depth `j` whose grid coordinates are `cs`. Refused unless `cs` has one
coordinate per axis, each in `[0, 2^(n_i(j)))` (Haskell `coordsLabel`). -/
def coordsLabel (rb : RootBox) (j : ℕ) (cs : List ℤ) : Except NumRefusal HeapCode :=
  let ns := axisCounts rb j
  if cs.length ≠ ns.length then Except.error NumRefusal.AxesMismatch
  else
    match coordsLabelOffGrid 0 cs ns with
    | some (i, c, n) => Except.error (NumRefusal.OffGrid i c n)
    | none => Except.ok (interleaveCoords (splitAxes rb j) cs)

/-- The vectors `c + e`, `e` in `{ -1, 0, 1 }^d`, with `0 ≤ c_i + e_i < 2^(n_i)` on every axis, the first axis varying
slowest (Haskell `gridAround`). -/
def gridAround : List ℤ → List ℕ → List (List ℤ)
  | c :: cs, n :: ns =>
      let rest := gridAround cs ns
      ([c - 1, c, c + 1].filter fun (x : ℤ) => decide (0 ≤ x) && decide (x < (2 : ℤ) ^ n)).flatMap
        fun (x : ℤ) => rest.map fun (xs : List ℤ) => x :: xs
  | _, _ => [[]]

/-- Prop-NeighbourLabels (iii): the labels of the cells whose closures meet the closure of `u`'s cell, those of
`c(u) + e` for `e` in `{ -1, 0, 1 }^d` minus `0` with `c(u) + e` in the grid, at most `3^d - 1`; computed from the label
alone, in the order of `e`: the first axis varying slowest, `-1` before `0` before `1` (Haskell `neighbourLabels`). -/
def neighbourLabels (rb : RootBox) (u : HeapCode) : List HeapCode :=
  let j := codeDepth u
  let axes := splitAxes rb j
  let c := labelCoords rb u
  ((gridAround c (axisCounts rb j)).filter fun (v : List ℤ) => v != c).map fun (v : List ℤ) => interleaveCoords axes v

/-! ### The centred root and the encoding's cell `A` -/

/-- `rootCentred`'s `[j | (j, (lo, hi)) <- zip [0 ..] hull, hi < lo]`, its first entry. -/
def firstInverted : ℕ → List (Dyadic × Dyadic) → Option ℕ
  | _, [] => none
  | j, (lo, hi) :: rest => if hi < lo then some j else firstInverted (j + 1) rest

/-- The pipeline's centred root (Rmk-RootChoice, the encoding; the Scala's `ExactRootBox.rootOf "centred"`; Haskell
`rootCentred`): `K` and `C_K` of Dfn-RootBoxC from the hull's two corners, `A` the deepest cell of `C_K`'s scheme that
holds the unit cubes of both corners (at the depth `L_n = d (K + 1)` of Lem-RootBoxC (v)), and `A`'s box. -/
def rootCentred (hull : List (Dyadic × Dyadic)) : Except NumRefusal (ℤ × RootBox × HeapCode × RootBox) :=
  match firstInverted 0 hull with
  | some j => Except.error (NumRefusal.HullInverted j)
  | none => do
      let mins := hull.map Prod.fst
      let maxs := hull.map Prod.snd
      let kc ← rootBoxC [mins, maxs]
      let kK := kc.1
      let ck := kc.2
      let unitDepth : ℕ := ((hull.length : ℤ) * (kK + 1)).toNat
      let lo ← labelAt ck unitDepth mins
      let hi ← labelAt ck unitDepth maxs
      let a ← commonAncestor lo hi
      pure (kK, ck, a, cellBox ck a)

end ProveDog.RegularPaving.Numbers
