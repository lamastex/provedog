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
# The stationary law of a finite birth-death chain

The chain on the finite state space `Fin (M+1)` counts un-repaired damage, capped at `M`:
from state `k`, a damage step moves to `k+1` with probability `b` (only when `k < M`), a
repair moves to `k-1` with probability `d` (only when `k > 0`), and otherwise the chain stays
put. Parameters: `0 < b`, `0 < d`, `b + d ≤ 1`; ratio `r = b/d`. State `0` is the repaired
state.

Proved here:
1. `stationary`: `π_k = r^k / Σ_{j≤M} r^j` satisfies `π P = π`, via detailed balance
   `π_k b = π_{k+1} d` (`detailed_balance`); and `Σ π = 1` (`pi_sum`).
2. `pi_zero_closed_form` (`r ≠ 1`): `π_0 = (1-r)/(1-r^(M+1))`; `pi_zero_of_r_eq_one`
   (`r = 1`): `π_0 = 1/(M+1)`.
3. `pi_zero_lower_bound` (`d > b`): for every `M`, `π_0 ≥ 1 - b/d`; `pi_zero_vanishes`
   (`d ≤ b`): for every `ε > 0` there is `M₀` with `π_0(M) < ε` for all `M ≥ M₀`.
Also `P_nonneg` and `P_row_sum`: under the parameter conditions `P` is a stochastic matrix.

Uniqueness: `stationary_unique`, `stationary_unique_fin`: every normalised stationary law is
`π` (balance at 0 and induction give detailed balance, hence the geometric form). Everything
is over an arbitrary linearly ordered field `K`, so real parameters are covered;
`pi_zero_vanishes` also needs `K` Archimedean, as `ℝ` and `ℚ` are.

Three layers: this is the
proof layer, split after the fact, so `legacy`. `up`, `down`, `Pn`, `P`, `r`, `Z`, `pin` and `pi` live in the Defs layer,
`ProveDogDefs.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary`, and the theorems below are stated, with
the same names and `sorry` bodies, in the Statements layer,
`ProveDogStatements.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary`, which this module never imports.

The slice rewrite (delta 3) makes it a Lean module, makes `P`, `r`, `Z` and `pi`
`protected` (`pi` is ambiguous under `open Real`; full names are unchanged, and this
file opens them explicitly), adds `P_mem_rowStochastic` (`P` in Mathlib's `Matrix.rowStochastic`), and calls an
up step a damage step, as the proof module's header does.
-/

public section

namespace ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary

open Finset
open ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary (P r Z pi)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (M : ℕ) (b d : K)

section
variable {b d}

theorem r_pos (hb : 0 < b) (hd : 0 < d) : 0 < r b d := div_pos hb hd

theorem Z_pos (hb : 0 < b) (hd : 0 < d) : 0 < Z M b d := by
  unfold Z
  have := r_pos hb hd
  exact sum_pos (fun j _ => pow_pos this j) ⟨0, by simp⟩

omit [IsStrictOrderedRing K] in
/-- **Detailed balance**: `π_k b = π_{k+1} d`. -/
theorem detailed_balance (hd : 0 < d) (k : ℕ) : pin M b d k * b = pin M b d (k + 1) * d := by
  unfold pin r
  rw [pow_succ]
  field_simp

/-- `Σ_k π_k = 1`. -/
theorem pi_sum (hb : 0 < b) (hd : 0 < d) : ∑ k : Fin (M + 1), pi M b d k = 1 := by
  unfold BirthDeathStationary.pi
  rw [Fin.sum_univ_eq_sum_range (fun k => pin M b d k) (M + 1)]
  unfold pin
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (Z_pos M hb hd))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inflow to state `j` along damage steps: only from `j - 1`, and only when `j > 0`. -/
theorem inflow_up (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * (if i + 1 = j then b else 0) = if 0 < j then f (j - 1) * b else 0 := by
  rcases j with _ | k
  · simp
  · rw [sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hk
      exact absurd (mem_range.2 (by omega)) hk

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inflow to state `j` along repair steps: only from `j + 1`, and only when `j < M`. -/
theorem inflow_down (f : ℕ → K) (j : ℕ) :
    ∑ i ∈ range (M + 1), f i * (if j + 1 = i then d else 0) = if j < M then f (j + 1) * d else 0 := by
  by_cases hj : j < M
  · rw [sum_eq_single (j + 1)]
    · simp [hj]
    · intro i _ hij
      have : j + 1 ≠ i := fun h => hij h.symm
      simp [this]
    · intro hk
      exact absurd (mem_range.2 (by omega)) hk
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro i hi
    have : j + 1 ≠ i := by
      have := mem_range.1 hi
      omega
    simp [this]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Staying at state `j`. -/
theorem inflow_stay (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * (if i = j then 1 - up M b i - down d i else 0)
      = f j * (1 - up M b j - down d j) := by
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hk
    exact absurd (mem_range.2 (by omega)) hk

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The stationarity equation written out: `(π P)_j` on natural-number indices, `j ≤ M`. -/
theorem piP_eq (f : ℕ → K) (j : ℕ) (hj : j ≤ M) :
    ∑ i ∈ range (M + 1), f i * Pn M b d i j
      = (if 0 < j then f (j - 1) * b else 0) + (if j < M then f (j + 1) * d else 0)
        + f j * (1 - up M b j - down d j) := by
  unfold Pn
  simp only [mul_add, sum_add_distrib]
  rw [inflow_up M f j hj, inflow_down M f j, inflow_stay M f j hj]

/-- **Stationarity**: `π P = π`. -/
theorem stationary (hd : 0 < d) (j : Fin (M + 1)) :
    ∑ i : Fin (M + 1), pi M b d i * P M b d i j = pi M b d j := by
  unfold BirthDeathStationary.pi P
  rw [Fin.sum_univ_eq_sum_range (fun i => pin M b d i * Pn M b d i j) (M + 1)]
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.isLt
  rw [piP_eq M (pin M b d) j hj]
  unfold up down
  by_cases h0 : 0 < (j : ℕ) <;> by_cases hM : (j : ℕ) < M <;> simp only [h0, hM, ite_true, ite_false]
  · have h1 := detailed_balance (b := b) M hd ((j : ℕ) - 1)
    have h2 := detailed_balance (b := b) M hd (j : ℕ)
    rw [Nat.sub_add_cancel h0] at h1
    linear_combination h1 - h2
  · have h1 := detailed_balance (b := b) M hd ((j : ℕ) - 1)
    rw [Nat.sub_add_cancel h0] at h1
    linear_combination h1
  · have h2 := detailed_balance (b := b) M hd (j : ℕ)
    linear_combination -h2
  · ring

/-- Under `0 < b`, `0 < d`, `b + d ≤ 1`, every entry of `P` is nonnegative. -/
theorem P_nonneg (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1) (i j : Fin (M + 1)) : 0 ≤ P M b d i j := by
  unfold P Pn up down
  have h1 : 0 ≤ (if (i : ℕ) + 1 = j then b else 0) := by split_ifs <;> linarith
  have h2 : 0 ≤ (if (j : ℕ) + 1 = i then d else 0) := by split_ifs <;> linarith
  have h3 : 0 ≤ (if (i : ℕ) = j then 1 - (if (i : ℕ) < M then b else 0) - (if 0 < (i : ℕ) then d else 0)
      else 0) := by split_ifs <;> linarith
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every row of `P` sums to `1`. -/
theorem P_row_sum (i : Fin (M + 1)) : ∑ j : Fin (M + 1), P M b d i j = 1 := by
  unfold P
  rw [Fin.sum_univ_eq_sum_range (fun j => Pn M b d i j) (M + 1)]
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.1 i.isLt
  unfold Pn
  simp only [sum_add_distrib]
  have e1 : ∑ j ∈ range (M + 1), (if (i : ℕ) + 1 = j then b else 0) = up M b i := by
    unfold up
    rw [sum_ite_eq]
    by_cases h : (i : ℕ) < M
    · simp [h, show (i : ℕ) + 1 < M + 1 by omega]
    · simp [h, show ¬ ((i : ℕ) + 1 < M + 1) by omega]
  have e2 : ∑ j ∈ range (M + 1), (if j + 1 = (i : ℕ) then d else 0) = down d i := by
    unfold down
    rcases hk : (i : ℕ) with _ | k
    · apply sum_eq_zero
      intro j _
      simp
    · rw [sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hn
        exact absurd (mem_range.2 (by omega)) hn
  have e3 : ∑ j ∈ range (M + 1), (if (i : ℕ) = j then 1 - up M b i - down d i else 0)
      = 1 - up M b i - down d i := by
    rw [sum_ite_eq]
    simp [show (i : ℕ) < M + 1 by omega]
  rw [e1, e2, e3]
  ring

/-- `P` is row stochastic in Mathlib's sense (`Matrix.rowStochastic`): nonnegative entries, rows summing to `1`. -/
theorem P_mem_rowStochastic (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1) :
    (P M b d : Matrix (Fin (M + 1)) (Fin (M + 1)) K) ∈ Matrix.rowStochastic K (Fin (M + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨P_nonneg M hb hd hbd, P_row_sum M⟩

/-- **Closed form**, `r ≠ 1`: `π_0 = (1 - r) / (1 - r^(M+1))`. -/
theorem pi_zero_closed_form (hb : 0 < b) (hd : 0 < d) (hr : r b d ≠ 1) :
    pin M b d 0 = (1 - r b d) / (1 - r b d ^ (M + 1)) := by
  have hr0 : 0 ≤ r b d := le_of_lt (r_pos hb hd)
  have hpow : r b d ^ (M + 1) ≠ 1 := fun h =>
    hr ((pow_eq_one_iff_of_nonneg hr0 (Nat.succ_ne_zero M)).1 h)
  have h1 : r b d - 1 ≠ 0 := sub_ne_zero.2 hr
  have h2 : r b d ^ (M + 1) - 1 ≠ 0 := sub_ne_zero.2 hpow
  have h3 : 1 - r b d ^ (M + 1) ≠ 0 := fun h => h2 (by linarith)
  unfold pin Z
  rw [geom_sum_eq hr, pow_zero]
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Closed form**, `r = 1`: `π_0 = 1 / (M + 1)`. -/
theorem pi_zero_of_r_eq_one (hr : r b d = 1) : pin M b d 0 = 1 / ((M : K) + 1) := by
  unfold pin Z
  rw [hr]
  simp

/-- **Threshold, repair dominates** (`d > b`): for every cap `M`, `π_0 ≥ 1 - b/d`. -/
theorem pi_zero_lower_bound (hb : 0 < b) (hd : 0 < d) (hdb : b < d) : 1 - b / d ≤ pin M b d 0 := by
  have hr0 : 0 < r b d := r_pos hb hd
  have hr1 : r b d < 1 := by
    unfold r
    rw [div_lt_one hd]
    exact hdb
  rw [pi_zero_closed_form M hb hd (ne_of_lt hr1)]
  have hp0 : 0 < r b d ^ (M + 1) := pow_pos hr0 _
  have hp1 : r b d ^ (M + 1) < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (Nat.succ_ne_zero M)
  have hden : 0 < 1 - r b d ^ (M + 1) := by linarith
  have hnum : 0 ≤ 1 - r b d := by linarith
  show 1 - r b d ≤ (1 - r b d) / (1 - r b d ^ (M + 1))
  rw [le_div_iff₀ hden]
  nlinarith

/-- `Z ≥ M + 1` when `r ≥ 1`. -/
theorem Z_ge (hr : 1 ≤ r b d) : (M : K) + 1 ≤ Z M b d := by
  unfold Z
  have : ∑ _j ∈ range (M + 1), (1 : K) ≤ ∑ j ∈ range (M + 1), r b d ^ j :=
    sum_le_sum (fun j _ => one_le_pow₀ hr)
  simpa using this

/-- **Threshold, edits keep up** (`d ≤ b`): `π_0 → 0` as the cap `M → ∞`, in ε-M₀ form. -/
theorem pi_zero_vanishes [Archimedean K] (hb : 0 < b) (hd : 0 < d) (hbd : d ≤ b) :
    ∀ ε : K, 0 < ε → ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → pin M b d 0 < ε := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨M₀, fun M hM => ?_⟩
  have hr : 1 ≤ r b d := by
    unfold r
    rw [le_div_iff₀ hd]
    linarith
  have hZ := Z_ge M hr
  have hZpos := Z_pos M hb hd
  have hM' : (M₀ : K) ≤ M := by exact_mod_cast hM
  have hbig : 1 / ε < Z M b d := by linarith
  unfold pin
  rw [pow_zero]
  rw [div_lt_iff₀ hZpos]
  rw [div_lt_iff₀ hε] at hbig
  linarith


/-! ### Uniqueness: the stationary law is the only one -/

/-- Any stationary vector satisfies detailed balance: balance at `0`, then induction up the chain. -/
theorem flow_balance (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j) :
    ∀ k, k < M → g k * b = g (k + 1) * d := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h := hstat 0 (Nat.zero_le _)
    rw [piP_eq M g 0 (Nat.zero_le _)] at h
    simp only [up, down, lt_irrefl, ite_false, hk, ite_true] at h
    linear_combination -h
  | succ k ih =>
    intro hk
    have h := hstat (k + 1) (by omega)
    rw [piP_eq M g (k + 1) (by omega)] at h
    simp only [up, down, Nat.zero_lt_succ, ite_true, hk, Nat.add_sub_cancel] at h
    have ih' := ih (by omega)
    linear_combination ih' - h

theorem stationary_geometric (hd : 0 < d) (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j) :
    ∀ k, k ≤ M → g k = g 0 * r b d ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hf := flow_balance M g hstat k (by omega)
    have step : g (k + 1) = g k * (b / d) := by
      field_simp
      linarith
    rw [step, ih (by omega), pow_succ]
    unfold r
    ring

/-- **Uniqueness**: a normalised stationary vector of the birth-death chain is `π`. -/
theorem stationary_unique (hb : 0 < b) (hd : 0 < d) (g : ℕ → K)
    (hstat : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j)
    (hsum : ∑ k ∈ range (M + 1), g k = 1) : ∀ k, k ≤ M → g k = pin M b d k := by
  have hgeo := stationary_geometric M hd g hstat
  have hZ : g 0 * Z M b d = 1 := by
    unfold Z
    rw [mul_sum, ← hsum]
    refine sum_congr rfl fun k hk => ?_
    rw [hgeo k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  have hZne : Z M b d ≠ 0 := ne_of_gt (Z_pos M hb hd)
  intro k hk
  rw [hgeo k hk]
  unfold pin
  field_simp
  linear_combination r b d ^ k * hZ

/-- **Uniqueness on `Fin (M+1)`**: every normalised stationary law of `P` is `pi`. -/
theorem stationary_unique_fin (hb : 0 < b) (hd : 0 < d) (q : Fin (M + 1) → K)
    (hstat : ∀ j, ∑ i : Fin (M + 1), q i * P M b d i j = q j) (hsum : ∑ k : Fin (M + 1), q k = 1) :
    q = pi M b d := by
  let g : ℕ → K := fun n => if h : n < M + 1 then q ⟨n, h⟩ else 0
  have hg : ∀ i : Fin (M + 1), g i = q i := fun i => by
    show (if h : (i : ℕ) < M + 1 then q ⟨i, h⟩ else 0) = q i
    rw [dite_eq_left i.isLt]
  have hstat' : ∀ j ≤ M, ∑ i ∈ range (M + 1), g i * Pn M b d i j = g j := by
    intro j hj
    have hjl : j < M + 1 := by omega
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i * Pn M b d i j) (M + 1)]
    have := hstat ⟨j, hjl⟩
    simp only [hg]
    rw [show g j = q ⟨j, hjl⟩ from dite_eq_left hjl]
    exact this
  have hsum' : ∑ k ∈ range (M + 1), g k = 1 := by
    rw [← Fin.sum_univ_eq_sum_range g (M + 1)]
    simp only [hg]
    exact hsum
  funext k
  rw [← hg k]
  exact stationary_unique M hb hd g hstat' hsum' k (Nat.lt_succ_iff.1 k.isLt)

end

#print axioms detailed_balance
#print axioms pi_sum
#print axioms stationary
#print axioms P_nonneg
#print axioms P_row_sum
#print axioms P_mem_rowStochastic
#print axioms pi_zero_closed_form
#print axioms pi_zero_of_r_eq_one
#print axioms pi_zero_lower_bound
#print axioms pi_zero_vanishes
#print axioms flow_balance
#print axioms stationary_geometric
#print axioms stationary_unique
#print axioms stationary_unique_fin
#print axioms r_pos
#print axioms Z_pos
#print axioms inflow_up
#print axioms inflow_down
#print axioms inflow_stay
#print axioms piP_eq
#print axioms Z_ge

end ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
