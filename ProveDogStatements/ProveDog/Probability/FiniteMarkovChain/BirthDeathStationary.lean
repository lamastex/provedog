/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# The stationary law of a finite birth-death chain: the statements (the Statements layer)

Map home: ProveDog.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary. This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. The `section` with `variable {b d}` and the `omit ... in` lines are part of
the statements and are kept.

Written after the proofs, so every statement here is `legacy`, never
`pre-registered`. The slice rewrite (delta 3) makes it a Lean module, makes `P`, `r`, `Z`
and `pi` `protected` (`pi` is ambiguous under `open Real`; full names are unchanged, and this
file opens them explicitly), adds `P_mem_rowStochastic` (`P` in Mathlib's `Matrix.rowStochastic`), and calls an up
step a damage step, as the proof module's header does. `P_mem_rowStochastic` is new and has no freeze verb yet, so
it is `legacy` too.
-/

public section

namespace ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary

open Finset
open ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary (P r Z pi)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (M : ℕ) (b d : K)

section
variable {b d}

theorem r_pos (hb : 0 < b) (hd : 0 < d) : 0 < r b d := by
  sorry

theorem Z_pos (hb : 0 < b) (hd : 0 < d) : 0 < Z M b d := by
  sorry

omit [IsStrictOrderedRing K] in
/-- **Detailed balance**: `π_k b = π_{k+1} d`. -/
theorem detailed_balance (hd : 0 < d) (k : ℕ) : pin M b d k * b = pin M b d (k + 1) * d := by
  sorry

/-- `Σ_k π_k = 1`. -/
theorem pi_sum (hb : 0 < b) (hd : 0 < d) : ∑ k : Fin (M + 1), pi M b d k = 1 := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inflow to state `j` along damage steps: only from `j - 1`, and only when `j > 0`. -/
theorem inflow_up (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * (if i + 1 = j then b else 0) = if 0 < j then f (j - 1) * b else 0 := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inflow to state `j` along repair steps: only from `j + 1`, and only when `j < M`. -/
theorem inflow_down (f : ℕ → K) (j : ℕ) :
    ∑ i ∈ range (M + 1), f i * (if j + 1 = i then d else 0) = if j < M then f (j + 1) * d else 0 := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Staying at state `j`. -/
theorem inflow_stay (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * (if i = j then 1 - up M b i - down d i else 0)
      = f j * (1 - up M b j - down d j) := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The stationarity equation written out: `(π P)_j` on natural-number indices, `j ≤ M`. -/
theorem piP_eq (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * Pn M b d i j
      = (if 0 < j then f (j - 1) * b else 0) + (if j < M then f (j + 1) * d else 0)
        + f j * (1 - up M b j - down d j) := by
  sorry

/-- **Stationarity**: `π P = π`. -/
theorem stationary (hd : 0 < d) (j : Fin (M + 1)) :
    ∑ i : Fin (M + 1), pi M b d i * P M b d i j = pi M b d j := by
  sorry

/-- Under `0 < b`, `0 < d`, `b + d ≤ 1`, every entry of `P` is nonnegative. -/
theorem P_nonneg (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1) (i j : Fin (M + 1)) : 0 ≤ P M b d i j := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every row of `P` sums to `1`. -/
theorem P_row_sum (i : Fin (M + 1)) : ∑ j : Fin (M + 1), P M b d i j = 1 := by
  sorry

/-- `P` is row stochastic in Mathlib's sense (`Matrix.rowStochastic`): nonnegative entries, rows summing to `1`. -/
theorem P_mem_rowStochastic (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1) :
    (P M b d : Matrix (Fin (M + 1)) (Fin (M + 1)) K) ∈ Matrix.rowStochastic K (Fin (M + 1)) := by
  sorry

/-- **Closed form**, `r ≠ 1`: `π_0 = (1 - r) / (1 - r^(M+1))`. -/
theorem pi_zero_closed_form (hb : 0 < b) (hd : 0 < d) (hr : r b d ≠ 1) :
    pin M b d 0 = (1 - r b d) / (1 - r b d ^ (M + 1)) := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Closed form**, `r = 1`: `π_0 = 1 / (M + 1)`. -/
theorem pi_zero_of_r_eq_one (hr : r b d = 1) : pin M b d 0 = 1 / ((M : K) + 1) := by
  sorry

/-- **Threshold, repair dominates** (`d > b`): for every cap `M`, `π_0 ≥ 1 - b/d`. -/
theorem pi_zero_lower_bound (hb : 0 < b) (hd : 0 < d) (hdb : b < d) : 1 - b / d ≤ pin M b d 0 := by
  sorry

/-- `Z ≥ M + 1` when `r ≥ 1`. -/
theorem Z_ge (hr : 1 ≤ r b d) : (M : K) + 1 ≤ Z M b d := by
  sorry

/-- **Threshold, edits keep up** (`d ≤ b`): `π_0 → 0` as the cap `M → ∞`, in ε-M₀ form. -/
theorem pi_zero_vanishes [Archimedean K] (hb : 0 < b) (hd : 0 < d) (hbd : d ≤ b) :
    ∀ ε : K, 0 < ε → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → pin M b d 0 < ε := by
  sorry

/-! ### Uniqueness: the stationary law is the only one -/

/-- Any stationary vector satisfies detailed balance: balance at `0`, then induction up the chain. -/
theorem flow_balance (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j) :
    ∀ k, k < M → g k * b = g (k + 1) * d := by
  sorry

theorem stationary_geometric (hd : 0 < d) (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j) :
    ∀ k, k ≤ M → g k = g 0 * r b d ^ k := by
  sorry

/-- **Uniqueness**: a normalised stationary vector of the birth-death chain is `π`. -/
theorem stationary_unique (hb : 0 < b) (hd : 0 < d) (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j)
    (hsum : ∑ k ∈ range (M + 1), g k = 1) : ∀ k, k ≤ M → g k = pin M b d k := by
  sorry

/-- **Uniqueness on `Fin (M+1)`**: every normalised stationary law of `P` is `pi`. -/
theorem stationary_unique_fin (hb : 0 < b) (hd : 0 < d) (q : Fin (M + 1) → K)
    (hstat : ∀ j, ∑ i : Fin (M + 1), q i * P M b d i j = q j) (hsum : ∑ k : Fin (M + 1), q k = 1) :
    q = pi M b d := by
  sorry

end

end ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
