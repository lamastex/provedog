/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strong lumpability of a kernel: the statements (the Statements layer)

Map home: ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic. This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and
a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx`
is not a standard axiom): comparator's challenge side, the proof module its solution side.

The slice rewrite (delta 6) moves here the six statements of
`ProveDog.ProveDog.Probability.FiniteMarkovChain.StrongLumpability`, renamed into
`Matrix.IsStronglyLumpable` and restated over `vecMul` (`step P ν` is `ν ᵥ* P`, `push f` is
`lumpVec f`, `(step P)^[n]` is `(· ᵥ* P)^[n]`), with the same hypotheses: `push_step` is
`lumpVec_vecMul`, `push_iterate` is `lumpVec_iterate_vecMul`, `push_stationary` is
`lumpVec_vecMul_eq_self`, `block_path_markov` is `blockPathProb_eq_pathProb`, `lumped_nonneg` is
`nonneg` and `lumped_stochastic` is `sum_row_eq_one`. Their claims carry over by rename (class
`legacy`: they were split after their proofs), and the old names are deprecated aliases in the
proof layer only. The `omit [Fintype T] in` lines are part of the statements and are kept. The
three new statements (`IsStronglyLumpable.mem_rowStochastic`, `iterate_vecMul` and
`weightOfEPs_eq_pathProb`) are written before their proofs: they are `pre-registered` only if
`ias-claim freeze` and the daily anchor are live when their proofs are written (the slice
rewrite's sec 3); otherwise `legacy`.
-/

public section

open Finset

namespace Matrix

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]

/-- Lumping commutes with one step: the lumped image of `ν ᵥ* P` is the lumped image of `ν` times
the block kernel `Q`, from any initial law `ν`. -/
theorem IsStronglyLumpable.lumpVec_vecMul {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (ν : S → ℝ) : lumpVec f (ν ᵥ* P) = lumpVec f ν ᵥ* Q := by
  sorry

/-- Lumping commutes with every number of steps: the lumped law after `n` steps under `P` is the
lumped initial law run `n` steps under `Q`. -/
theorem IsStronglyLumpable.lumpVec_iterate_vecMul {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) (ν : S → ℝ) :
    ∀ n : ℕ, lumpVec f ((· ᵥ* P)^[n] ν) = (· ᵥ* Q)^[n] (lumpVec f ν) := by
  sorry

/-- The lumped image of a stationary law is stationary for the block kernel. -/
theorem IsStronglyLumpable.lumpVec_vecMul_eq_self {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) {π : S → ℝ} (hπ : π ᵥ* P = π) :
    lumpVec f π ᵥ* Q = lumpVec f π := by
  sorry

omit [Fintype T] in
/-- The lumped process is Markov with kernel `Q`: the probability of a block path from `x` depends
on `x` only through its block, and is the `Q`-chain's probability of that path. -/
theorem IsStronglyLumpable.blockPathProb_eq_pathProb {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) :
    ∀ (l : List T) (x : S), blockPathProb P f x l = pathProb Q (f x) l := by
  sorry

omit [Fintype T] in
/-- When `P` has nonnegative entries, so has every row `Q (f x)` of a block that holds a state. -/
theorem IsStronglyLumpable.nonneg {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (hP : ∀ x y, 0 ≤ P x y) (x : S) (t : T) : 0 ≤ Q (f x) t := by
  sorry

/-- When every row of `P` sums to one, so does every row `Q (f x)` of a block that holds a state. -/
theorem IsStronglyLumpable.sum_row_eq_one {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (hP : ∀ x, ∑ y, P x y = 1) (x : S) : ∑ t, Q (f x) t = 1 := by
  sorry

/-- If `P` is row stochastic and every block holds a state (`f` surjective), the block kernel `Q`
is row stochastic. Without `hf`, the rows of `Q` at blocks that hold no state are unconstrained. -/
theorem IsStronglyLumpable.mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) (hP : P ∈ rowStochastic ℝ S)
    (hf : Function.Surjective f) : Q ∈ rowStochastic ℝ T := by
  sorry

/-- Running `n` steps of a law under the kernel `P` is multiplying it by the `n`-th power of `P`. -/
theorem iterate_vecMul [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) (n : ℕ) :
    (· ᵥ* P)^[n] ν = ν ᵥ* (P ^ n) := by
  sorry

/-- The list-form path probability is the endpoint-pair weight of a path: for every quiver path `p`
from `a`, its weight `p.weightOfEPs P` is `pathProb P a` of the states that `p` visits after `a`. -/
theorem weightOfEPs_eq_pathProb {V : Type*} [Quiver V] (P : Matrix V V ℝ) {a b : V}
    (p : Quiver.Path a b) : p.weightOfEPs P = pathProb P a p.vertices.tail := by
  sorry

end Matrix
