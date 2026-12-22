/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.Int.Notation

/-!
# The node labels of the infinite binary tree: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Labels. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Labels`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Labels`).

Split from ProveDog's v4.32 development module `L1MDE.Labels`: the definitions are moved here verbatim, from the
namespace `L1MDE.Labels` to `ProveDog.RegularPaving.Labels`. It holds one theorem, `enc_pos`, because the body of
`encPNat` uses it (a theorem that a definition needs sits in Defs, just before that definition, and not in the
Statements layer). The instance `Decidable (AncOrSelf a x)` is moved here, last, from the v4.32 development module
`L1MDE.MergeWalk` (the generic label lemmas move into Labels).

The definitions are read off the implemented Scala (github.com/lamastex/SparkDensityTree @
c0a1837379719b445de7d4bcde6f76e41123b8a6, src/main/scala/NodeLabel.scala, Apache-2.0; copyright 2017 Tilo Wiklund,
2022 Johannes Graner, 2023 Axel Sandstedt, whose definitions are transcribed here).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Labels

/-- A node of the infinite binary tree: its turns read from the node UP to the root, deepest first
(`false` = a left turn, `true` = a right turn). The root is `[]`. This is Scala `NodeLabel`: the bits of `lab`
below its leading `1`, the least significant bit being the deepest turn. -/
abbrev Label := List Bool

/-- `0` for a left turn, `1` for a right turn (Scala `lab.testBit(0)`). -/
def bit : Bool → ℕ
  | false => 0
  | true => 1

/-- Scala `NodeLabel.lab`: the heap encoding. The root is `1`; a turn `b` below `p` is `2 * lab(p) + b`. -/
def enc : Label → ℕ
  | [] => 1
  | b :: p => 2 * enc p + bit b

/-- Scala `left()`: `NodeLabel(lab << 1)`. -/
def left (p : Label) : Label := false :: p

/-- Scala `right()`: `NodeLabel((lab << 1).flipBit(0))`. -/
def right (p : Label) : Label := true :: p

/-- Scala `parent()` = `ancestor(1)` = `NodeLabel(lab >> 1)`, for a node below the root. -/
def parent : Label → Label
  | [] => []
  | _ :: p => p

/-- Scala `depth()` = `lab.bitLength - 1`. -/
def depth (p : Label) : ℕ := p.length

/-- Scala `ancestor(level)` = `NodeLabel(lab >> level)` (meaningful for `level <= depth`; the Scala carries
the warning "Not checking to make sure we're sufficiently deep"). -/
def ancestor (k : ℕ) (p : Label) : Label := p.drop k

/-- Scala `truncate(toDepth)`: the ancestor at depth `toDepth`, or the node itself when it is not deeper
(`if (toDepth >= fromDepth) this else ancestor(fromDepth - toDepth)`). -/
def truncate (d : ℕ) (p : Label) : Label := p.drop (p.length - d)

/-! ### The decoder: `Label` is the positive integers -/

/-- The inverse of `enc` on `n >= 1` (Scala `NodeLabel(n)` for a valid `n`): peel the least significant bit
(the deepest turn) until only the leading `1` (the root) is left. -/
def dec (n : ℕ) : Label :=
  if h : n ≤ 1 then [] else (n % 2 == 1) :: dec (n / 2)
decreasing_by omega

theorem enc_pos (p : Label) : 0 < enc p := by
  induction p with
  | nil => simp [enc]
  | cons b p ih =>
    show 0 < 2 * enc p + bit b
    omega

/-- `enc` as a positive integer. -/
def encPNat (p : Label) : ℕ+ := ⟨enc p, enc_pos p⟩

/-! ### `truncate` and the ancestor test -/

/-- `a` is a STRICT ancestor of `b`: `a` is shallower, and `b` truncated to `a`'s depth is `a`. -/
def IsAncestorOf (a b : Label) : Prop := a.length < b.length ∧ truncate a.length b = a

instance (a b : Label) : Decidable (IsAncestorOf a b) := by
  unfold IsAncestorOf
  infer_instance

/-! ### `leftRightOrd` -/

/-- Scala `isStrictLeftOf(a, b) = a.truncate(b.depth).lab < b.truncate(a.depth).lab`. -/
def IsStrictLeftOf (a b : Label) : Prop := enc (truncate b.length a) < enc (truncate a.length b)

instance (a b : Label) : Decidable (IsStrictLeftOf a b) := by
  unfold IsStrictLeftOf
  infer_instance

/-- Scala `leftRightOrd.compare(a, b) = if (a == b) 0 else if (isLeftOf(a, b)) -1 else +1`, where
`isLeftOf(a, b) = a == b || isStrictLeftOf(a, b)`. -/
def leftRightCompare (a b : Label) : ℤ :=
  if a = b then 0 else if IsStrictLeftOf a b then -1 else 1

/-! ### Dyadic blocks -/

/-- The first integer of the dyadic block of `p` at depth `D` (for `depth p <= D`). -/
def lo (D : ℕ) (p : Label) : ℕ := enc p * 2 ^ (D - p.length)

/-- One past the last integer of the dyadic block of `p` at depth `D`. -/
def hi (D : ℕ) (p : Label) : ℕ := (enc p + 1) * 2 ^ (D - p.length)

/-! ### `join` -/

/-- The longest common prefix of two root-first turn lists. -/
def lcp : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => if x = y then x :: lcp xs ys else []

/-- Scala `join(a, b)`: the deepest common ancestor-or-self. (The Scala computes it on the integers, as
`a.truncate(d).ancestor((a.truncate(d).lab ^ b.truncate(d).lab).bitLength)` with `d = min` of the depths; here it
is the longest common root-first path.) -/
def join (a b : Label) : Label := (lcp a.reverse b.reverse).reverse

/-! ### Ancestor-or-self -/

/-- `a` is `x` or an ancestor of `x` (Scala `x == a || isDescendantOf(x, a)`, the test of `Truncation.subtree`). -/
def AncOrSelf (a x : Label) : Prop := a.length ≤ x.length ∧ truncate a.length x = a

/-! ### Siblings -/

/-- Scala `sibling()` = `NodeLabel(lab.flipBit(0))` (the root is totalised to itself). -/
def sibling : Label → Label
  | [] => []
  | b :: v => (!b) :: v

/-! ### Moved from `MergeWalk`: the decidability of ancestor-or-self -/

instance (a x : Label) : Decidable (AncOrSelf a x) := by
  unfold AncOrSelf
  infer_instance

end ProveDog.RegularPaving.Labels
