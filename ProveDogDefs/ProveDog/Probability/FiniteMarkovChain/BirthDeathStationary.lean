/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# The stationary law of a finite birth-death chain: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary. This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary`) and the proof layer
(`ProveDog.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary`). It holds no theorem.

Split after the fact, in BMLSPar's pattern, so its rows are `legacy`, never
`pre-registered`. The definitions are moved here verbatim from the proof module. The slice rewrite
(delta 3) makes it a Lean module, makes `P`, `r`, `Z` and `pi` `protected` (`pi` is ambiguous
under `open Real`; full names are unchanged, and the bodies below name them in full), and calls
an up step a damage step, as the proof module's header does.
-/

@[expose] public section

namespace ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (M : ℕ) (b d : K)

/-- Probability of a damage step out of state `i` (none from the cap `M`). -/
def up (i : ℕ) : K := if i < M then b else 0

/-- Probability of a repair step out of state `i` (none from the repaired state `0`). -/
def down (i : ℕ) : K := if 0 < i then d else 0

/-- The transition kernel, on natural-number indices. -/
def Pn (i j : ℕ) : K :=
  (if i + 1 = j then b else 0) + (if j + 1 = i then d else 0) + (if i = j then 1 - up M b i - down d i else 0)

/-- The transition matrix on the state space `Fin (M+1)`. -/
protected def P (i j : Fin (M + 1)) : K := Pn M b d i j

/-- The ratio `r = b/d`. -/
protected def r : K := b / d

/-- The normaliser `Z = Σ_{j ≤ M} r^j`. -/
protected def Z : K := ∑ j ∈ range (M + 1), BirthDeathStationary.r b d ^ j

/-- The candidate stationary law, on natural-number indices. -/
def pin (k : ℕ) : K := BirthDeathStationary.r b d ^ k / BirthDeathStationary.Z M b d

/-- The candidate stationary law on `Fin (M+1)`. -/
protected def pi (k : Fin (M + 1)) : K := pin M b d k

end ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
