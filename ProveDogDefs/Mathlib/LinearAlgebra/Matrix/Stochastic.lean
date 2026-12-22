/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Strong lumpability of a kernel: the definitions (the Defs layer)

Map home: ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic. This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.Mathlib.LinearAlgebra.Matrix.Stochastic`) and the proof layer
(`ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic`). It holds no theorem.

The slice rewrite (delta 6) moves here the definitions of
`ProveDog.ProveDog.Probability.FiniteMarkovChain.StrongLumpability`, in Mathlib's shape, extending
Mathlib's `Mathlib/LinearAlgebra/Matrix/Stochastic.lean`. A kernel is a `Matrix`, and one step of a
law `ν` under `P` is Mathlib's `ν ᵥ* P` (`Matrix.vecMul`), so `step` has no definition here.
`fiberMass` and `push` (which was `fiberMass f ν`) become one `Matrix.lumpVec`, `StronglyLumpable`
becomes `Matrix.IsStronglyLumpable`, and `pathProb` and `blockPathProb` keep their list form as
`Matrix.pathProb` and `Matrix.blockPathProb`. The old names survive as deprecated aliases in the
proof layer only (`step` as a deprecated def, since its arguments flip). Each definition here is a
finite sum, a product or a structural recursion on a list, so none carries a proof term into this
trusted layer.
-/

@[expose] public section

open Finset

namespace Matrix

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]

/-- The lumped image of `g` along `f`: the mass `g` puts on the block `t`, that is, the sum of `g`
over the states that `f` sends to `t`. -/
def lumpVec (f : S → T) (g : S → ℝ) (t : T) : ℝ :=
  ∑ y ∈ univ.filter (fun y => f y = t), g y

/-- Strong lumpability of the kernel `P` along `f`, with block kernel `Q`: from every state `x`,
the probability of moving into the block `t` is `Q (f x) t`, so it is the same for every state of
one block (Kemeny and Snell 1960, Theorem 6.3.2). -/
def IsStronglyLumpable (P : Matrix S S ℝ) (f : S → T) (Q : Matrix T T ℝ) : Prop :=
  ∀ x t, lumpVec f (P x) t = Q (f x) t

/-- The probability under `P`, from the state `x`, of the path of states `l`: the product of the
entries of `P` along `x :: l`. -/
def pathProb {X : Type*} (P : Matrix X X ℝ) : X → List X → ℝ
  | _, [] => 1
  | x, y :: l => P x y * pathProb P y l

/-- The probability under `P`, from the state `x`, of passing through the blocks of `l` in order,
by first-step decomposition: the sum over the next state `y` in the block `t` of `P x y` times the
probability of the rest of the block path from `y`. -/
def blockPathProb (P : Matrix S S ℝ) (f : S → T) : S → List T → ℝ
  | _, [] => 1
  | x, t :: l => ∑ y ∈ univ.filter (fun y => f y = t), P x y * blockPathProb P f y l

end Matrix
