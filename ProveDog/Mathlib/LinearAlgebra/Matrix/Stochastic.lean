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
# Strong lumpability of a kernel

A kernel on the finite state space `S` is a matrix `P : Matrix S S ℝ`, and one step of a law
`ν : S → ℝ` under it is the row vector times the matrix, `ν ᵥ* P`. Lumping along `f : S → T` sends
a vector `g` on `S` to `Matrix.lumpVec f g`, the mass that `g` puts on each block `t` (the states
that `f` sends to `t`). The kernel is *strongly lumpable* along `f`, with block kernel
`Q : Matrix T T ℝ` (`Matrix.IsStronglyLumpable P f Q`), when the probability of moving from a state
`x` into the block `t` is `Q (f x) t`, so it is the same for every state of one block (Kemeny and
Snell 1960, Theorem 6.3.2; only the consequences of the condition are proved here). Under that
hypothesis:

* `Matrix.IsStronglyLumpable.lumpVec_vecMul`: the lumped law commutes with one step, from any
  initial law `ν`;
* `Matrix.IsStronglyLumpable.lumpVec_iterate_vecMul`: the iterate form, so the lumped law after `n`
  steps under `P` is the lumped initial law run `n` steps under `Q`;
* `Matrix.IsStronglyLumpable.lumpVec_vecMul_eq_self`: stationary laws lump to stationary laws of
  `Q`;
* `Matrix.IsStronglyLumpable.blockPathProb_eq_pathProb`: the lumped process is Markov with kernel
  `Q`: the probability of a block path from `x` depends on `x` only through its block `f x`, and is
  the `Q`-chain's probability of that path;
* `Matrix.IsStronglyLumpable.nonneg`, `Matrix.IsStronglyLumpable.sum_row_eq_one`: when `P` has
  nonnegative entries, so has every row `Q (f x)` of a block that holds a state, and when every row
  of `P` sums to one, so does every such row;
* `Matrix.IsStronglyLumpable.mem_rowStochastic`: the block kernel `Q` is row stochastic when `P` is
  and `f` is surjective (without surjectivity, the rows of `Q` at blocks that hold no state are
  unconstrained).

Two results about a single kernel complete the move to Mathlib's matrix language:

* `Matrix.iterate_vecMul`: running `n` steps of a law under `P` is multiplying it by `P ^ n`;
* `Matrix.weightOfEPs_eq_pathProb`: the path-weight bridge: the list-form path probability
  `Matrix.pathProb` of the states a quiver path visits after its start is the path's endpoint-pair
  weight `Quiver.Path.weightOfEPs`.

The declarations sit in Mathlib's `Matrix` namespace and follow Mathlib's naming conventions,
extending Mathlib's `Mathlib/LinearAlgebra/Matrix/Stochastic.lean`. An upstream version would also
take Mathlib's file header, and drop the `#print axioms` lines.

Map home: ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic. This is the proof layer. `Matrix.lumpVec`, `Matrix.IsStronglyLumpable`,
`Matrix.pathProb` and `Matrix.blockPathProb` live in the Defs layer,
`ProveDogDefs.Mathlib.LinearAlgebra.Matrix.Stochastic`, and the theorems below are stated, with the
same names and `sorry` bodies, in the Statements layer,
`ProveDogStatements.Mathlib.LinearAlgebra.Matrix.Stochastic`, which this module never imports. The
slice rewrite (delta 6) moved here
`ProveDog.ProveDog.Probability.FiniteMarkovChain.StrongLumpability`: its six proofs are carried over
to the renamed statements over `vecMul`, and its old names are deprecated aliases at the end of this
file, in their old namespace, each naming its replacement. `step` is a deprecated definition rather
than an alias, since its arguments flip (`step P ν` is `ν ᵥ* P`). The helpers `pathProb_concat` and
`pathProb_concat_tail` are private to this file.
-/

public section

open Finset

namespace Matrix

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]

/-- Lumping commutes with one step: the lumped image of `ν ᵥ* P` is the lumped image of `ν` times
the block kernel `Q`, from any initial law `ν`. -/
theorem IsStronglyLumpable.lumpVec_vecMul {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (ν : S → ℝ) : lumpVec f (ν ᵥ* P) = lumpVec f ν ᵥ* Q := by
  funext t
  have lhs : lumpVec f (ν ᵥ* P) t = ∑ x, ν x * Q (f x) t := by
    simp only [lumpVec, vecMul_apply_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (ν x * ·) (h x t)
  have rhs : (lumpVec f ν ᵥ* Q) t = ∑ x, ν x * Q (f x) t := by
    simp only [vecMul_apply_eq_sum, lumpVec, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun x => ν x * Q (f x) t)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [lhs, rhs]

/-- Lumping commutes with every number of steps: the lumped law after `n` steps under `P` is the
lumped initial law run `n` steps under `Q`. -/
theorem IsStronglyLumpable.lumpVec_iterate_vecMul {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) (ν : S → ℝ) :
    ∀ n : ℕ, lumpVec f ((· ᵥ* P)^[n] ν) = (· ᵥ* Q)^[n] (lumpVec f ν) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.lumpVec_vecMul, ih]

/-- The lumped image of a stationary law is stationary for the block kernel. -/
theorem IsStronglyLumpable.lumpVec_vecMul_eq_self {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) {π : S → ℝ} (hπ : π ᵥ* P = π) :
    lumpVec f π ᵥ* Q = lumpVec f π := by
  rw [← h.lumpVec_vecMul, hπ]

omit [Fintype T] in
/-- The lumped process is Markov with kernel `Q`: the probability of a block path from `x` depends
on `x` only through its block, and is the `Q`-chain's probability of that path. -/
theorem IsStronglyLumpable.blockPathProb_eq_pathProb {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) :
    ∀ (l : List T) (x : S), blockPathProb P f x l = pathProb Q (f x) l := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons t l ih =>
    intro x
    simp only [blockPathProb, pathProb]
    have hin : ∀ y ∈ univ.filter (fun y => f y = t),
        P x y * blockPathProb P f y l = P x y * pathProb Q t l := by
      intro y hy
      rw [ih y, (Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl hin, ← Finset.sum_mul]
    exact congrArg (· * pathProb Q t l) (h x t)

omit [Fintype T] in
/-- When `P` has nonnegative entries, so has every row `Q (f x)` of a block that holds a state. -/
theorem IsStronglyLumpable.nonneg {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (hP : ∀ x y, 0 ≤ P x y) (x : S) (t : T) : 0 ≤ Q (f x) t := by
  rw [← h x t]
  exact Finset.sum_nonneg fun y _ => hP x y

/-- When every row of `P` sums to one, so does every row `Q (f x)` of a block that holds a state. -/
theorem IsStronglyLumpable.sum_row_eq_one {P : Matrix S S ℝ} {f : S → T} {Q : Matrix T T ℝ}
    (h : IsStronglyLumpable P f Q) (hP : ∀ x, ∑ y, P x y = 1) (x : S) : ∑ t, Q (f x) t = 1 := by
  rw [← hP x]
  simp only [← h x]
  exact Finset.sum_fiberwise Finset.univ f (P x)

/-- If `P` is row stochastic and every block holds a state (`f` surjective), the block kernel `Q`
is row stochastic. Without `hf`, the rows of `Q` at blocks that hold no state are unconstrained. -/
theorem IsStronglyLumpable.mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ} {f : S → T}
    {Q : Matrix T T ℝ} (h : IsStronglyLumpable P f Q) (hP : P ∈ rowStochastic ℝ S)
    (hf : Function.Surjective f) : Q ∈ rowStochastic ℝ T := by
  rw [mem_rowStochastic_iff_sum] at hP ⊢
  obtain ⟨hP0, hP1⟩ := hP
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := hf i
    exact h.nonneg hP0 x j
  · obtain ⟨x, rfl⟩ := hf i
    exact h.sum_row_eq_one hP1 x

/-- Running `n` steps of a law under the kernel `P` is multiplying it by the `n`-th power of `P`. -/
theorem iterate_vecMul [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) (n : ℕ) :
    (· ᵥ* P)^[n] ν = ν ᵥ* (P ^ n) := by
  induction n with
  | zero =>
    show ν = ν ᵥ* (P ^ 0)
    rw [pow_zero]
    exact (vecMul_one ..).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    exact vecMul_vecMul ..

/-- Appending one state `c` to a path of states multiplies its probability under `P` by the entry
of `P` from the last state of `x :: l` to `c`. -/
private theorem pathProb_concat {X : Type*} (P : Matrix X X ℝ) (c x : X) (l : List X) :
    pathProb P x (l.concat c) = pathProb P x l * P ((x :: l).getLast (by simp)) c := by
  induction l generalizing x with
  | nil =>
    show P x c * 1 = 1 * P x c
    rw [mul_one, one_mul]
  | cons y l ih =>
    show P x y * pathProb P y (l.concat c) =
      P x y * pathProb P y l * P ((y :: l).getLast (by simp)) c
    rw [ih y, mul_assoc]

/-- The same, read on a nonempty list `L` of states that starts at `x`: the path of states after
`x`, extended by `c`, has the probability of the path after `x` times the entry of `P` from the
last state of `L` to `c`. -/
private theorem pathProb_concat_tail {X : Type*} (P : Matrix X X ℝ) (c x : X) (L : List X)
    (hL : L ≠ []) (hx : L.head? = some x) :
    pathProb P x (L.concat c).tail = pathProb P x L.tail * P (L.getLast hL) c := by
  cases L with
  | nil => exact absurd rfl hL
  | cons y l =>
    have hy : y = x := Option.some.inj hx
    rw [← hy]
    exact pathProb_concat P c y l

/-- The list-form path probability is the endpoint-pair weight of a path: for every quiver path `p`
from `a`, its weight `p.weightOfEPs P` is `pathProb P a` of the states that `p` visits after `a`. -/
theorem weightOfEPs_eq_pathProb {V : Type*} [Quiver V] (P : Matrix V V ℝ) {a b : V}
    (p : Quiver.Path a b) : p.weightOfEPs P = pathProb P a p.vertices.tail := by
  induction p with
  | nil =>
    rw [Quiver.Path.weightOfEPs_nil (P : V → V → ℝ), Quiver.Path.vertices_nil]
    rfl
  | @cons _ c₁ p e ih =>
    rw [Quiver.Path.weightOfEPs_cons (P : V → V → ℝ) p e, ih, Quiver.Path.vertices_cons,
      pathProb_concat_tail P c₁ a p.vertices (Quiver.Path.vertices_ne_nil p)
        (Quiver.Path.vertices_head? p)]
    exact congrArg (pathProb P a p.vertices.tail * P · c₁)
      (Quiver.Path.vertices_getLast p (Quiver.Path.vertices_ne_nil p)).symm

#print axioms IsStronglyLumpable.lumpVec_vecMul
#print axioms IsStronglyLumpable.lumpVec_iterate_vecMul
#print axioms IsStronglyLumpable.lumpVec_vecMul_eq_self
#print axioms IsStronglyLumpable.blockPathProb_eq_pathProb
#print axioms IsStronglyLumpable.nonneg
#print axioms IsStronglyLumpable.sum_row_eq_one
#print axioms IsStronglyLumpable.mem_rowStochastic
#print axioms iterate_vecMul
#print axioms weightOfEPs_eq_pathProb

end Matrix

/-! ### Deprecated names

The names of `ProveDog.ProveDog.Probability.FiniteMarkovChain.StrongLumpability` before the slice
rewrite's delta 6, kept in their old namespace as deprecated aliases of their replacements above. -/

namespace ProveDog.Probability.FiniteMarkovChain.StrongLumpability

@[deprecated Matrix.lumpVec (since := "2026-11-29")] alias fiberMass := Matrix.lumpVec

@[deprecated Matrix.lumpVec (since := "2026-11-29")] alias push := Matrix.lumpVec

@[deprecated Matrix.IsStronglyLumpable (since := "2026-11-29")]
alias StronglyLumpable := Matrix.IsStronglyLumpable

/-- One step of a law under a kernel. Deprecated: it is Mathlib's `Matrix.vecMul` with its
arguments flipped, `step P ν = ν ᵥ* P`. -/
@[deprecated Matrix.vecMul (since := "2026-11-29")]
noncomputable def step {X : Type*} [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) : X → ℝ :=
  Matrix.vecMul ν P

@[deprecated Matrix.pathProb (since := "2026-11-29")] alias pathProb := Matrix.pathProb

@[deprecated Matrix.blockPathProb (since := "2026-11-29")]
alias blockPathProb := Matrix.blockPathProb

@[deprecated Matrix.IsStronglyLumpable.lumpVec_vecMul (since := "2026-11-29")]
alias push_step := Matrix.IsStronglyLumpable.lumpVec_vecMul

@[deprecated Matrix.IsStronglyLumpable.lumpVec_iterate_vecMul (since := "2026-11-29")]
alias push_iterate := Matrix.IsStronglyLumpable.lumpVec_iterate_vecMul

@[deprecated Matrix.IsStronglyLumpable.lumpVec_vecMul_eq_self (since := "2026-11-29")]
alias push_stationary := Matrix.IsStronglyLumpable.lumpVec_vecMul_eq_self

@[deprecated Matrix.IsStronglyLumpable.blockPathProb_eq_pathProb (since := "2026-11-29")]
alias block_path_markov := Matrix.IsStronglyLumpable.blockPathProb_eq_pathProb

@[deprecated Matrix.IsStronglyLumpable.nonneg (since := "2026-11-29")]
alias lumped_nonneg := Matrix.IsStronglyLumpable.nonneg

@[deprecated Matrix.IsStronglyLumpable.sum_row_eq_one (since := "2026-11-29")]
alias lumped_stochastic := Matrix.IsStronglyLumpable.sum_row_eq_one

end ProveDog.Probability.FiniteMarkovChain.StrongLumpability
