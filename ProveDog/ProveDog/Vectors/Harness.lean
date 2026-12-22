/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.RegularPaving.Numbers
import Lean.Data.Json

/-!
# The vectors' harness of the L1MDE spines: one module for every level

Map home: ProveDog.ProveDog.Vectors.Harness. The level-independent half of L0's two CHECK modules,
NumbersVectors and VectorWriter, which each held a copy of it: from L1 up every level's adapter (its table of files,
sec. 4.1) and the writer exe import this module, so no level copies it a third time. A CHECK library, not a proof: it
holds no theorem and no `#eval`, and no root imports it (so `lake build`, `lake check` and the student package never
build it); it is built through the modules that import it.

It holds, each defined ONCE across the release:
- THE WRITER CORE (the Lean twin of `L1mdeVector`'s): `JValue` and its canonical rendering, in the form of
  `spark/l1mde-reference/vectors/README.md`: no whitespace; object keys sorted by code point and unique (`objJ` sorts,
  then refuses a duplicate); integers as JSON numbers only within `±(2^53 - 1)` (`numJ`); strings in ASCII, a character
  outside 0x20-0x7E written as `\u` and four lowercase hex digits (a surrogate pair above U+FFFF); a file is the value
  and one newline. With the renderer's canaries: the escapes and object rules the files may never exercise.
- THE NUMBERS, encoded and read: L0's dyadics, heap codes, root boxes, hulls and points (the twin of layer C,
  `ProveDogDefs.ProveDog.RegularPaving.Numbers`) are every level's numbers. The readers are strict: a dyadic or a
  decimal only in its canonical form, a heap code at least 1, a box only through `mkRootBox`.
- THE CASES AND FILES: `caseJ` and `refusalJ` through the class `VectorRefusal` (each level declares its refusal type
  and an instance; L0's `NumRefusal` has its instance here, beside its numbers), and `levelFile`, a level's file with its
  header, its `reference` a list of key-value pairs (L0's `haskell`, from L1 up `lean`).
- THE OUTCOMES AND THE TEETH: a case's expected outcome against the reference's (`checkCase`, a `read` error kept apart
  from a `mismatch`); its mutants, ONE exact field changed each (`mutations`), each of which must be caught AS A
  MISMATCH (`mustCatch`).
- THE TABLES: a level's files as `FileSpec`s in one `LevelSpec`, read by the level's CHECK (`checkLevel`), its golden
  (`golden`) and the writer exe (`writeLevels`).
- THE GENERATOR of the seeded cases from L1 up (sec. 4.2): SplitMix64 in Lean, with `bits` and `below` draws, and its
  canary (the first words at two seeds, from an independent reference implementation), run by the golden and the exe.
- THE MODES of the exe (sec. 4.3, refined by the split): `--exe` runs `lake exe <name> /out` with no other
  argument, so the exe writes every level of its table, each in the mode its committed set
  gives: `first` when none of its files is committed, `guard` (every file byte-equal to its committed one) when all
  are, a half-committed level refused; `regenerate` (EQUAL or DIFFERS per file) only when the level's spec says so, in
  the commit that names the reason.

The declarations name the twin's through its namespace (`Numbers.Dyadic`): the release's core has a `Dyadic` of its
own, so the twin's bare name resolves only inside a namespace below the twin's (the Defs module's name note).
-/

namespace ProveDog.Vectors.Harness

open Lean (Json)
open ProveDog.RegularPaving

/-! ### Canonical JSON values (Haskell `L1mdeVector.JValue`) -/

/-- A JSON value of the vectors' canonical form. An object holds its keys and its values in two lists of one length,
the keys strictly increasing by code point; `objJ` makes every object, so every object is canonical. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | num (n : ℤ)
  | str (s : String)
  | arr (xs : List JValue)
  | obj (keys : List String) (vals : List JValue)

/-- A hex digit, lowercase. -/
def hexDigit (n : ℕ) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `\u` and four lowercase hex digits (Haskell `u4`). -/
def u4 (n : ℕ) : String :=
  "\\u" ++ (hexDigit (n / 4096 % 16)).toString ++ (hexDigit (n / 256 % 16)).toString
    ++ (hexDigit (n / 16 % 16)).toString ++ (hexDigit (n % 16)).toString

/-- One character in the canonical form (Haskell `escapeChar`). A Lean `Char` is a Unicode scalar value, so no
surrogate code point reaches here (the Haskell's `mkJText`). -/
def escapeChar (c : Char) : String :=
  let o := c.toNat
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if 0x20 ≤ o ∧ o ≤ 0x7E then c.toString
  else if o ≤ 0xFFFF then u4 o
  else u4 (0xD800 + (o - 0x10000) / 0x400) ++ u4 (0xDC00 + (o - 0x10000) % 0x400)

/-- A string in quotes, every character canonical (Haskell `renderText`). -/
def renderText (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- The canonical text of a value (Haskell `render`, its `commaSep` being `String.intercalate ","`): no whitespace; an
object's fields `"key":value` in its key order. One definition, recursing through `List.map` (well-founded on the
value's size; no `mutual` block, which the release's Statements reader does not model). -/
def render : JValue → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => renderText s
  | .arr xs => "[" ++ String.intercalate "," (xs.map render) ++ "]"
  | .obj ks vs =>
      "{" ++ String.intercalate "," (List.zipWith (fun (k r : String) => renderText k ++ ":" ++ r) ks (vs.map render))
        ++ "}"

/-- A vector file's text: the canonical value and one newline (Haskell `renderFile`). -/
def renderFile (v : JValue) : String := render v ++ "\n"

/-! ### Making values: each refuses what the format refuses -/

/-- The bound of a JSON number, `2^53 - 1`. -/
def safeBound : ℤ := 2 ^ 53 - 1

/-- A JSON number, refused outside `±(2^53 - 1)` (Haskell `numJ` through `mkSafeInt`). -/
def numJ (n : ℤ) : Except String JValue :=
  if -safeBound ≤ n ∧ n ≤ safeBound then .ok (.num n)
  else .error s!"integer {n} is outside +-(2^53 - 1): write it as a string field"

/-- An integer as a string field, its decimal (Haskell `integerJ`). -/
def integerJ (n : ℤ) : JValue := .str (toString n)

/-- `kv` inserted before the first key above its own (insertion by code point). -/
def insertKV (kv : String × Except String JValue) :
    List (String × Except String JValue) → List (String × Except String JValue)
  | [] => [kv]
  | x :: xs => if decide (kv.1 < x.1) then kv :: x :: xs else x :: insertKV kv xs

/-- The fields sorted by key. -/
def sortKV : List (String × Except String JValue) → List (String × Except String JValue)
  | [] => []
  | x :: xs => insertKV x (sortKV xs)

/-- Each key below the next, from `a`. -/
def increasingFrom : String → List String → Bool
  | _, [] => true
  | a, b :: rest => decide (a < b) && increasingFrom b rest

/-- The keys strictly increasing (sorted, no duplicate). -/
def strictlyIncreasing : List String → Bool
  | [] => true
  | a :: rest => increasingFrom a rest

/-- An object from its fields in any order (Haskell `objJ` and `mkFields`): sorted by key; a duplicate key refuses. -/
def objJ (kvs : List (String × Except String JValue)) : Except String JValue := do
  let sorted := sortKV kvs
  let keys := sorted.map (·.1)
  if !strictlyIncreasing keys then throw s!"duplicate object key among {keys}"
  let vals ← sorted.mapM (·.2)
  pure (.obj keys vals)

/-- An array of values. -/
def arrJ (xs : List (Except String JValue)) : Except String JValue := do
  let vs ← xs.mapM fun (x : Except String JValue) => x
  pure (.arr vs)

/-! ### The numbers' encoders (Haskell `L1mdeNumbers` and `Spec.hs`) -/

/-- `{"k", "m"}`, both strings (Haskell `dyadicJ`). -/
def dyadicJ (d : Numbers.Dyadic) : Except String JValue :=
  objJ [("k", .ok (integerJ d.k)), ("m", .ok (integerJ d.m))]

/-- A heap code as a string (Haskell `heapCodeJ`). -/
def heapCodeJ (v : Numbers.HeapCode) : JValue := integerJ (v.val : ℤ)

/-- `{"corners": [dyadic], "exponents": [string]}` (Haskell `rootBoxJ`). -/
def rootBoxJ (rb : Numbers.RootBox) : Except String JValue :=
  objJ [("corners", arrJ (rb.corners.map dyadicJ)), ("exponents", .ok (.arr (rb.exponents.map integerJ)))]

/-- A hull, `[[lo, hi], ...]` (Spec.hs `hullJ`). -/
def hullJ (h : List (Numbers.Dyadic × Numbers.Dyadic)) : Except String JValue :=
  arrJ (h.map fun (p : Numbers.Dyadic × Numbers.Dyadic) => arrJ [dyadicJ p.1, dyadicJ p.2])

/-- A point, its coordinates (Spec.hs `pointJ`). -/
def pointJ (pt : List Numbers.Dyadic) : Except String JValue := arrJ (pt.map dyadicJ)

/-- The order of two dyadics' values, as the Haskell's `show (compare x y)` writes it. -/
def cmpStr (a b : Numbers.Dyadic) : String :=
  if a < b then "LT" else if Numbers.dyadicToRat a = Numbers.dyadicToRat b then "EQ" else "GT"

/-! ### Refusals: each level's type, through one class -/

/-- A level's refusal type, as a vector writes it: its kind (the constructor's name, as the Haskell writes it:
`takeWhile (/= ' ') (show r)`) and its detail (its rendering). Each level declares its own refusal type and instance. -/
class VectorRefusal (ε : Type) where
  kind : ε → String
  detail : ε → String

/-- L0's refusal kind: its constructor's name. -/
def refusalKind : Numbers.NumRefusal → String
  | .BadHeapCode _ => "BadHeapCode"
  | .NoAxes => "NoAxes"
  | .NoPoints => "NoPoints"
  | .AxesMismatch => "AxesMismatch"
  | .HullInverted _ => "HullInverted"
  | .NotADouble _ => "NotADouble"
  | .DepthMismatch => "DepthMismatch"
  | .NotInRoot => "NotInRoot"
  | .NeedOneBisection => "NeedOneBisection"
  | .UnalignedCorner => "UnalignedCorner"
  | .OffGrid _ _ _ => "OffGrid"
  | .BadBits _ => "BadBits"
  | .NotFinite _ => "NotFinite"

/-- L0's refusals, every level's numbers' refusals. -/
instance : VectorRefusal Numbers.NumRefusal := ⟨refusalKind, Numbers.renderNumRefusal⟩

/-! ### The cases and the files (Spec.hs `refusalJ`, `caseJ`, `l0File`) -/

/-- A refusal as an output: its detail and its kind. -/
def refusalJ {ε : Type} [VectorRefusal ε] (r : ε) : Except String JValue :=
  objJ [("detail", .ok (.str (VectorRefusal.detail r))), ("kind", .ok (.str (VectorRefusal.kind r)))]

/-- One case: its id, its input, and its output or its refusal. -/
def caseJ {ε : Type} [VectorRefusal ε] (cid : String) (input : Except String JValue)
    (result : Except ε (Except String JValue)) : Except String JValue :=
  match result with
  | .error r => objJ [("id", .ok (.str cid)), ("input", input), ("refusal", refusalJ r)]
  | .ok out => objJ [("id", .ok (.str cid)), ("input", input), ("output", out)]

/-- A vector file of a level: its cases, no close field, the exact fields, the format, the level, the name, the
provenance (the generator's name, the level's seed, and every seed its cases were drawn from), and the reference: the
maths and the level's pairs (L0's `haskell` and `scala`; from L1 up `lean` and `scala`, R-1). -/
def levelFile (level generator : String) (seed : ℤ) (name maths : String) (reference : List (String × String))
    (seeds : List (String × ℤ)) (exact : List String) (cases : List (Except String JValue)) :
    Except String JValue :=
  objJ
    [ ("cases", arrJ cases)
    , ("close", .ok (.arr []))
    , ("exact", .ok (.arr (exact.map JValue.str)))
    , ("format", .ok (.str "l1mde-vectors/1"))
    , ("level", .ok (.str level))
    , ("name", .ok (.str name))
    , ("provenance", objJ
        [ ("generator", .ok (.str generator))
        , ("seed", numJ seed)
        , ("seeds", objJ (seeds.map fun (ks : String × ℤ) => (ks.1, numJ ks.2))) ])
    , ("reference", objJ (("maths", .ok (.str maths))
        :: reference.map fun (kv : String × String) => (kv.1, .ok (.str kv.2)))) ]

/-! ### Reading the canonical JSON (vectors/README.md), strictly -/

/-- An object's field. -/
def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

/-- An array's elements. -/
def arrOf (j : Json) : Except String (List Json) := do
  let a ← j.getArr?
  pure a.toList

/-- A string. -/
def strOf (j : Json) : Except String String := j.getStr?

/-- A JSON number that is a natural number (a depth, a bisection count). -/
def natOf (j : Json) : Except String ℕ := j.getNat?

/-- A boolean. -/
def boolOf (j : Json) : Except String Bool :=
  match j with
  | Json.bool b => pure b
  | _ => throw "not a boolean"

/-- A big integer: a decimal string in its canonical form (no leading zero, `-` only for negatives, no `-0`). -/
def intOf (j : Json) : Except String ℤ := do
  let s ← strOf j
  match s.toInt? with
  | some n => if toString n == s then pure n else throw s!"not a canonical decimal: {s}"
  | none => throw s!"not a decimal integer: {s}"

/-- A natural number written as a canonical decimal string. -/
def natStrOf (j : Json) : Except String ℕ := do
  let n ← intOf j
  if n < 0 then throw s!"a natural number is at least 0, got {n}"
  pure n.toNat

/-- A dyadic `{"k", "m"}`, refused unless canonical (`m` odd, or `(0, 0)`). -/
def dyadicOf (j : Json) : Except String Numbers.Dyadic := do
  let d : Numbers.Dyadic := ⟨← intOf (← field j "m"), ← intOf (← field j "k")⟩
  if !(decide d.Canonical) then throw s!"a dyadic not in canonical form: {d.m} 2^{d.k}"
  pure d

/-- A heap code, a decimal string at least `1`. -/
def heapCodeOf (j : Json) : Except String Numbers.HeapCode := do
  let n ← intOf j
  if n < 1 then throw s!"a heap code is at least 1, got {n}"
  pure ⟨n.toNat⟩

/-- A root box `{"corners", "exponents"}`, built through `mkRootBox` (at least one axis, one exponent per corner). -/
def rootBoxOf (j : Json) : Except String Numbers.RootBox := do
  let cs ← (← arrOf (← field j "corners")).mapM dyadicOf
  let ks ← (← arrOf (← field j "exponents")).mapM intOf
  match Numbers.mkRootBox cs ks with
  | .ok rb => pure rb
  | .error r => throw s!"a box refused by mkRootBox: {refusalKind r}"

/-- One axis of a hull, `[lo, hi]`. -/
def hullAxisOf (j : Json) : Except String (Numbers.Dyadic × Numbers.Dyadic) := do
  match ← arrOf j with
  | [lo, hi] => pure (← dyadicOf lo, ← dyadicOf hi)
  | _ => throw "a hull axis is a pair [lo, hi]"

/-- A point, its coordinates. -/
def pointOf (j : Json) : Except String (List Numbers.Dyadic) := do
  (← arrOf j).mapM dyadicOf

/-! ### Outcomes: an output, or a refusal's kind -/

/-- Why a case failed: it could not be read, or the reference's outcome differs from the vector's. Only a `mismatch` is
a catch for the teeth. -/
inductive CaseError where
  | read (msg : String)
  | mismatch (msg : String)

/-- A case error's message. -/
def CaseError.msg : CaseError → String
  | .read m => s!"unreadable: {m}"
  | .mismatch m => m

/-- A reading's error, tagged as a read error. -/
def rd {α : Type} : Except String α → Except CaseError α
  | .ok a => .ok a
  | .error s => .error (.read s)

/-- The reference's result, a refusal read by its kind. -/
def actual {ε α : Type} [VectorRefusal ε] : Except ε α → Except String α
  | .ok a => .ok a
  | .error r => .error (VectorRefusal.kind r)

/-- The case's expected outcome: its `refusal`'s kind, or its `output` read by `out`; exactly one of the two. -/
def expected {α : Type} (c : Json) (out : Json → Except String α) : Except String (Except String α) :=
  match c.getObjVal? "refusal", c.getObjVal? "output" with
  | .ok r, .error _ => do
      let kind ← strOf (← field r "kind")
      pure (.error kind)
  | .error _, .ok o => do
      let a ← out o
      pure (.ok a)
  | .ok _, .ok _ => throw "a case carries both a refusal and an output"
  | .error _, .error _ => throw "a case carries neither a refusal nor an output"

/-- Two outcomes agree: equal outputs, or refusals of one kind. -/
def sameOutcome {α : Type} [DecidableEq α] : Except String α → Except String α → Bool
  | .ok a, .ok b => decide (a = b)
  | .error s, .error t => s == t
  | _, _ => false

/-- An outcome, for a mismatch's message. -/
def showOutcome {α : Type} [Repr α] : Except String α → String
  | .ok a => s!"the output {repr a}"
  | .error s => s!"the refusal {s}"

/-- One case: its expected outcome against the reference's on its input. A reading failure is a `read` error; a
differing outcome a `mismatch`, naming the case. -/
def checkCase {ε α : Type} [VectorRefusal ε] [DecidableEq α] [Repr α] (out : Json → Except String α)
    (run : Json → Except String (Except ε α)) (c : Json) : Except CaseError Unit := do
  let cid ← rd (strOf (← rd (field c "id")))
  let want ← rd (expected c out)
  let got := actual (← rd (run (← rd (field c "input"))))
  if !(sameOutcome want got) then
    throw (.mismatch s!"{cid}: the vector has {showOutcome want}, the Lean reference gives {showOutcome got}")

/-! ### The teeth -/

/-- The case with its outcome replaced by `key := v`. -/
def withOutcome (c : Json) (key : String) (v : Json) : Except String Json := do
  pure (Json.mkObj [("id", ← field c "id"), ("input", ← field c "input"), (key, v)])

/-- A decimal string one above `j`'s. -/
def plusOne (j : Json) : Except String Json := do
  pure (Json.str (toString ((← intOf j) + 1)))

/-- A dyadic plus one, rendered canonically. -/
def plusOneD (j : Json) : Except String Json := do
  let d := Numbers.addD (← dyadicOf j) ⟨1, 0⟩
  pure (Json.mkObj [("k", Json.str (toString d.k)), ("m", Json.str (toString d.m))])

/-- An array of decimal strings with its first element raised by one; `none` when empty. -/
def bumpFirst (j : Json) : Except String (Option Json) := do
  match ← arrOf j with
  | e :: es => pure (some (Json.arr ((← plusOne e) :: es).toArray))
  | [] => pure none

/-- A boolean negated. -/
def negB (j : Json) : Except String Json := do
  pure (Json.bool (!(← boolOf j)))

/-- The object `o`, whose keys are `keys`, with the value of `k` replaced by `v`. -/
def withKey (o : Json) (keys : List String) (k : String) (v : Json) : Except String Json := do
  let kvs ← keys.mapM fun key =>
    if key == k then pure (key, v) else do pure (key, ← field o key)
  pure (Json.mkObj kvs)

/-- Every mutation of the output `o` (its keys `keys`) with ONE exact field changed: for each key in turn, each changed
value `alts` gives for that key's value. -/
def mutations (o : Json) (keys : List String) (alts : String → Json → Except String (List Json)) :
    Except String (List Json) := do
  let mut out : List Json := []
  for key in keys do
    let cur ← field o key
    let vs ← alts key cur
    for v in vs do
      let o' ← withKey o keys key v
      out := out ++ [o']
  pure out

/-- A root box with its first corner plus one (none when it has no corner). -/
def cornerAlt (cj es : Json) : Except String (List Json) := do
  match ← arrOf cj with
  | c :: rest => pure [Json.mkObj [("corners", Json.arr ((← plusOneD c) :: rest).toArray), ("exponents", es)]]
  | [] => pure []

/-- A root box with its first exponent raised (none when it has no exponent). -/
def exponentAlt (cj es : Json) : Except String (List Json) := do
  match ← bumpFirst es with
  | some es' => pure [Json.mkObj [("corners", cj), ("exponents", es')]]
  | none => pure []

/-- A root box `{corners, exponents}` changed: its first corner plus one, or its first exponent raised. -/
def boxAlts (b : Json) : Except String (List Json) := do
  let cj ← field b "corners"
  let es ← field b "exponents"
  let byCorner ← cornerAlt cj es
  let byExp ← exponentAlt cj es
  pure (byCorner ++ byExp)

/-- The case's check must catch this mutated case AS A MISMATCH; a mutation it passes, or reads as an error, throws. -/
def mustCatch (check : Json → Except CaseError Unit) (what : String) (c : Json) : Except String Unit := do
  let cid ← strOf (← field c "id")
  match check c with
  | .ok () => throw s!"NO TEETH: {cid} passed with {what}"
  | .error (.read m) => throw s!"NO TEETH: {cid} with {what} was unreadable, not a mismatch: {m}"
  | .error (.mismatch _) => pure ()

/-! ### A level's table -/

/-- Where a file's cases come from: rebuilt from the committed file's own cases (L0, whose inputs the Haskell drew: each
input decoded and encoded again, its outcome the reference's), or generated in Lean (from L1 up: the edge cases, then
the seeded ones, sec. 4.2; a thunk, so a table costs nothing until a writer asks). -/
inductive CaseSource where
  | rebuild (f : Json → Except String JValue)
  | generate (cases : Unit → List (Except String JValue))

/-- One file of a level: its name, the maths it checks, its reference's pairs, the seeds its cases were drawn from, its
exact fields, the case count the committed set pins (vectors/README.md), where its cases come from, how the CHECK
compares one case (`checkCase` at the file's output type), and its outputs' mutants, one exact field each. -/
structure FileSpec where
  name : String
  maths : String
  reference : List (String × String)
  seeds : List (String × ℤ)
  exact : List String
  count : ℕ
  source : CaseSource
  check : Json → Except CaseError Unit
  bump : Json → Except String (List Json)

/-- A level's files, with the generator and the seed its provenance names; `regenerate` is set only in a commit that
names why the level's files change (sec. 4.3), and the golden check still requires them byte-equal once they land. -/
structure LevelSpec where
  level : String
  generator : String
  seed : ℤ
  files : List FileSpec
  regenerate : Bool := false

/-! ### Reading and checking a level's committed files -/

/-- A reading's error as an IO error. -/
def liftE {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error s => throw (IO.userError s)

/-- A case's error as an IO error. -/
def liftC {α : Type} : Except CaseError α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e.msg)

/-- The shared vectors, beside the release in the run's archive (the run's working directory is `provedog/release`). -/
def vectorsRoot : System.FilePath := "../../spark/l1mde-reference/vectors"

/-- A level's committed file. -/
def committedPath (level name : String) : System.FilePath := vectorsRoot / level / (name ++ ".json")

/-- A file's cases, after its header is checked: format, level, the exact fields this check compares, no close field
(R-2: the first level with close fields adds their comparison); and their number the one pinned. -/
def readCases (level : String) (fs : FileSpec) : IO (List Json) := do
  let path := committedPath level fs.name
  if !(← path.pathExists) then
    throw (IO.userError s!"no {path} from {← IO.currentDir}: run this module through ias.lean.run, which ships the vectors")
  let j ← liftE (Json.parse (← IO.FS.readFile path))
  let fmt ← liftE (field j "format" >>= strOf)
  let lvl ← liftE (field j "level" >>= strOf)
  let ex ← liftE ((field j "exact" >>= arrOf) >>= fun (xs : List Json) => xs.mapM strOf)
  let cl ← liftE (field j "close" >>= arrOf)
  if fmt != "l1mde-vectors/1" || lvl != level then
    throw (IO.userError s!"{fs.name}.json: format {fmt}, level {lvl}; this check reads l1mde-vectors/1 of {level}")
  if ex != fs.exact then
    throw (IO.userError s!"{fs.name}.json: exact fields {ex}; this check compares {fs.exact}")
  if !cl.isEmpty then
    throw (IO.userError s!"{fs.name}.json: {cl.length} close fields; this check compares exact fields only")
  let cases ← liftE (field j "cases" >>= arrOf)
  if cases.length != fs.count then
    throw (IO.userError s!"{fs.name}.json: {cases.length} cases; this check pins {fs.count} (vectors/README.md, the committed set)")
  pure cases

/-- Check every case of one file, then its teeth: each case with its outcome replaced by a refusal of no kind the
reference gives, and each output case once per exact field, that field alone changed, must be caught as a mismatch.
The cases checked and the mutations caught. -/
def checkFile (level : String) (fs : FileSpec) : IO (ℕ × ℕ) := do
  let cases ← readCases level fs
  let mut caught := 0
  for c in cases do
    liftC (fs.check c)
    let refused ← liftE (withOutcome c "refusal" (Json.mkObj [("kind", Json.str "Teeth")]))
    liftE (mustCatch fs.check "a refusal of no kind the reference gives" refused)
    caught := caught + 1
    match c.getObjVal? "output" with
    | .ok o =>
        let muts ← liftE (fs.bump o)
        for o' in muts do
          let changed ← liftE (withOutcome c "output" o')
          liftE (mustCatch fs.check "an exact output field changed" changed)
          caught := caught + 1
    | .error _ => pure ()
  pure (cases.length, caught)

/-- A level's CHECK: every file at its pinned case count, in the table's order; prints each file's count of cases,
every one equal, and of the mutations caught. -/
def checkLevel (lv : LevelSpec) : IO Unit := do
  let mut equal : List String := []
  let mut teeth : List String := []
  let mut total := 0
  for fs in lv.files do
    let (n, t) ← checkFile lv.level fs
    equal := equal ++ [s!"{fs.name}.json {n}"]
    teeth := teeth ++ [s!"{fs.name}.json {t}"]
    total := total + t
  IO.println s!"{lv.level} VECTORS EQUAL: {String.intercalate ", " equal} cases (exact fields)"
  IO.println s!"{lv.level} TEETH: {total} mutated cases caught as mismatches ({String.intercalate ", " teeth})"

/-! ### The renderer's canaries (the escapes and object rules the files may never exercise) -/

/-- `got` is `want`, else a failure naming the canary. -/
def expectEq (what got want : String) : Except String Unit :=
  if got == want then pure () else throw s!"RENDERER CANARY {what}: got {got}, want {want}"

/-- The canaries: each escape branch, key sorting, a duplicate key refused, the integer bound both ways. -/
def rendererCanaries : Except String Unit := do
  expectEq "quote and backslash" (renderText "a\"b\\c") "\"a\\\"b\\\\c\""
  expectEq "a control as \\u" (renderText "\n") "\"\\u000a\""
  expectEq "DEL as \\u" (renderText (String.singleton (Char.ofNat 0x7F))) "\"\\u007f\""
  expectEq "a BMP character, lowercase hex" (renderText (String.singleton (Char.ofNat 0xE9))) "\"\\u00e9\""
  expectEq "U+FFFF" (renderText (String.singleton (Char.ofNat 0xFFFF))) "\"\\uffff\""
  expectEq "an astral character as a surrogate pair" (renderText (String.singleton (Char.ofNat 0x1D11E)))
    "\"\\ud834\\udd1e\""
  let o ← objJ [("b", numJ 1), ("a", .ok .null), ("ab", .ok (.arr [.bool true, .bool false, .str "x"]))]
  expectEq "keys sorted, nesting, no whitespace" (render o) "{\"a\":null,\"ab\":[true,false,\"x\"],\"b\":1}"
  expectEq "empty array and object" (render (.arr [.arr [], .obj [] []])) "[[],{}]"
  match objJ [("a", .ok .null), ("a", .ok .null)] with
  | .ok _ => throw "RENDERER CANARY a duplicate key was admitted"
  | .error _ => pure ()
  match numJ (2 ^ 53) with
  | .ok _ => throw "RENDERER CANARY 2^53 was admitted as a JSON number"
  | .error _ => pure ()
  let lo ← numJ (-(2 ^ 53 - 1))
  expectEq "the least JSON number" (render lo) "-9007199254740991"

/-! ### The seeded generator of the cases from L1 up (sec. 4.2): SplitMix64, in Lean -/

/-- SplitMix64's state (Steele, Lea and Flood, 2014; the algorithm of Vigna's `splitmix64.c`): one 64-bit word. From
L1 up a level's seeded cases are drawn from it, and a file's `provenance` names
`ProveDog.Vectors.Harness.SplitMix64.next` and its seeds. The vectors carry the drawn values themselves, so no other
implementation needs the generator (the 1-1's S1), and its stream need not equal the Haskell's `L1mdeT4.mkSplitMix`
; the canary below pins it. -/
structure SplitMix64 where
  state : UInt64
  deriving DecidableEq, Repr

/-- The generator at a seed (the seed's low 64 bits). -/
def SplitMix64.ofSeed (seed : ℕ) : SplitMix64 := ⟨UInt64.ofNat seed⟩

/-- One step: the next word and the next state, in wrapping 64-bit arithmetic. -/
def SplitMix64.next (g : SplitMix64) : UInt64 × SplitMix64 :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- The first `n` words. -/
def SplitMix64.words (g : SplitMix64) : ℕ → List UInt64
  | 0 => []
  | n + 1 =>
      let (w, g') := g.next
      w :: SplitMix64.words g' n

/-- The top `k` bits of the next word (`k` at most 64), as a natural number below `2^k`. -/
def SplitMix64.bits (g : SplitMix64) (k : ℕ) : ℕ × SplitMix64 :=
  let (w, g') := g.next
  (w.toNat / 2 ^ (64 - min k 64), g')

/-- A draw below `n` by the next word's multiply-shift, `floor(w n / 2^64)` (0 when `n = 0`). It has no rejection
step, so its bias is below `n / 2^64`; the vectors carry the drawn values, so the bias only shapes which cases are
drawn, never what a reader checks. -/
def SplitMix64.below (g : SplitMix64) (n : ℕ) : ℕ × SplitMix64 :=
  let (w, g') := g.next
  (w.toNat * n / 2 ^ 64, g')

/-- The generator's canary: its first four words at the seeds 0 and 1234567, as an independent reference
implementation of the same algorithm gives them; a change to the port fails here, never as
silently different vectors. -/
def generatorCanary : Except String Unit := do
  let want0 : List UInt64 :=
    [16294208416658607535, 7960286522194355700, 487617019471545679, 17909611376780542444]
  let want1 : List UInt64 :=
    [6457827717110365317, 3203168211198807973, 9817491932198370423, 4593380528125082431]
  let got0 := (SplitMix64.ofSeed 0).words 4
  let got1 := (SplitMix64.ofSeed 1234567).words 4
  if got0 != want0 then throw s!"GENERATOR CANARY seed 0: got {got0}, want {want0}"
  if got1 != want1 then throw s!"GENERATOR CANARY seed 1234567: got {got1}, want {want1}"

/-! ### Writing a level: the golden, the guard and the modes -/

/-- The first position where two character lists differ, `none` when they are equal. -/
def firstDiffAt : ℕ → List Char → List Char → Option ℕ
  | i, x :: xs, y :: ys => if x == y then firstDiffAt (i + 1) xs ys else some i
  | _, [], [] => none
  | i, _, _ => some i

/-- Up to `n` characters of `cs` from position `off`, as a string. -/
def window (cs : List Char) (off n : ℕ) : String :=
  ((cs.drop off).take n).foldl (fun (s : String) (ch : Char) => s.push ch) ""

/-- The writer's text must be the committed text exactly; else the first differing character is named, with 100
characters of each side there. -/
def requireEqual (name committed ours : String) : IO Unit := do
  if ours != committed then
    let cs := committed.toList
    let os := ours.toList
    let off := (firstDiffAt 0 cs os).getD 0
    throw (IO.userError (s!"{name}.json: the Lean writer differs from the committed file at character {off} "
      ++ s!"(committed {cs.length} characters, Lean {os.length}): committed [{window cs off 100}], Lean [{window os off 100}]"))

/-- A file's cases: rebuilt from its committed file, which must then be shipped with the run, or generated. -/
def specCases (level : String) (fs : FileSpec) : IO (List (Except String JValue)) := do
  match fs.source with
  | .rebuild f =>
      let path := committedPath level fs.name
      if !(← path.pathExists) then
        throw (IO.userError s!"no {path} from {← IO.currentDir}: run this through ias.lean.run, which ships the vectors")
      let j ← liftE (Json.parse (← IO.FS.readFile path))
      let cs ← liftE (field j "cases" >>= arrOf)
      pure (cs.map f)
  | .generate g => pure (g ())

/-- A file as the writer renders it, once its case count is the one the table pins. -/
def renderSpec (lv : LevelSpec) (fs : FileSpec) : IO String := do
  let cases ← specCases lv.level fs
  if cases.length != fs.count then
    throw (IO.userError s!"{fs.name}.json: {cases.length} cases; the committed set pins {fs.count} (vectors/README.md)")
  let file ← liftE (levelFile lv.level lv.generator lv.seed fs.name fs.maths fs.reference fs.seeds fs.exact cases)
  pure (renderFile file)

/-- A level's golden: the renderer's canaries, then every file, re-rendered and required equal to the committed file;
one line with every file's case count. -/
def golden (lv : LevelSpec) : IO Unit := do
  liftE rendererCanaries
  let mut counts : List String := []
  for fs in lv.files do
    let path := committedPath lv.level fs.name
    if !(← path.pathExists) then
      throw (IO.userError s!"no {path} from {← IO.currentDir}: run this through ias.lean.run, which ships the vectors")
    let ours ← renderSpec lv fs
    requireEqual fs.name (← IO.FS.readFile path) ours
    counts := counts ++ [s!"{fs.name}.json {fs.count}"]
  liftE generatorCanary
  IO.println s!"{lv.level} WRITER CANARIES: every escape branch, key sorting, the duplicate key and the integer bound as expected"
  IO.println s!"{lv.level} GENERATOR CANARY: SplitMix64's first four words at the seeds 0 and 1234567 as the reference gives them"
  IO.println (s!"{lv.level} WRITER BYTE-EQUAL: {String.intercalate ", " counts} cases "
    ++ s!"(the Lean writer re-renders every committed {lv.level} file)")

/-- How the exe writes a level (sec. 4.3): `guard` requires every file byte-equal to its committed one; `first`
writes a level none of whose files is committed (its first landing); `regenerate` writes every file and names, per
file, whether it is EQUAL to the committed one or DIFFERS, and where. -/
inductive WriteMode where
  | guard
  | first
  | regenerate
  deriving DecidableEq, Repr

/-- The mode a level's committed set gives it: `regenerate` when its spec says so; else `first` when none of its files
is committed, `guard` when all are; a level with some files committed and others not is refused (a half landing). -/
def modeOf (lv : LevelSpec) : IO WriteMode := do
  if lv.regenerate then return .regenerate
  let mut found := 0
  for fs in lv.files do
    if (← (committedPath lv.level fs.name).pathExists) then found := found + 1
  if found == 0 then return .first
  if found == lv.files.length then return .guard
  throw (IO.userError
    s!"{lv.level}: {found} of its {lv.files.length} files are committed: a half-landed level, refused")

/-- Write one level under `<out>/<level>/`, in its mode; one line per file. -/
def writeLevel (out : System.FilePath) (lv : LevelSpec) : IO Unit := do
  let mode ← modeOf lv
  let dir := out / lv.level
  IO.FS.createDirAll dir
  for fs in lv.files do
    let ours ← renderSpec lv fs
    let cp := committedPath lv.level fs.name
    let verdict ← match mode with
      | .guard => do
          requireEqual fs.name (← IO.FS.readFile cp) ours
          pure "equal to the committed file"
      | .first => pure "the level's first landing: no committed file"
      | .regenerate => do
          if (← cp.pathExists) then
            let committed ← IO.FS.readFile cp
            match firstDiffAt 0 committed.toList ours.toList with
            | none => pure "EQUAL to the committed file"
            | some off => pure s!"DIFFERS from the committed file at character {off}"
          else
            pure "NEW: no committed file"
    let path := dir / (fs.name ++ ".json")
    IO.FS.writeFile path ours
    IO.println s!"wrote {path}: {fs.count} cases, {ours.length} characters, {verdict}"

/-- The exe's work: the renderer's canaries, then every
level of the table, each in its mode. -/
def writeLevels (out : System.FilePath) (levels : List LevelSpec) : IO Unit := do
  liftE rendererCanaries
  liftE generatorCanary
  for lv in levels do
    writeLevel out lv

end ProveDog.Vectors.Harness
