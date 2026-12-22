/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

/-!
# The Brent (1974) parallel-time bound

For a level-by-level schedule on `p` processors, the bound reads
`T_p ≤ T_∞ + (T_1 − T_∞)/p`, where `T_1` is the total work and `T_∞` the number of
levels. The load-bearing content is the classical Brent bound on a greedy schedule of a
DAG decomposed into `T_∞` antichain levels with per-level work `mᵢ` (so `T_1 = Σ mᵢ`,
`T_∞ = #levels`): on `p` processors level `i` costs `⌈mᵢ/p⌉` steps, and
`Σ ⌈mᵢ/p⌉ ≤ T_∞ + (T_1 − T_∞)/p`.

The theorems below hold for any list `m` of per-level work. The number of levels equals the
depth (the longest precedence chain) when the levels are the ASAP levels of a DAG with
unit-time tasks; that case is `BrentOnLevels`.

We certify the **denominator-cleared** integer form `p · T_p ≤ T_1 + T_∞·(p−1)`, which holds for every `p` over ℕ
(`bmls_parallel_bound`), and its division by `p > 0`, `T_p ≤ T_∞ + (T_1 − T_∞)/p` with truncated subtraction and
floor division (`bmls_parallel_bound_div`); when every level carries work, `T_1 ≥ T_∞` and the subtraction is
genuine. Per-level cost is Mathlib's ceiling division `⌈mᵢ/p⌉ = mᵢ ⌈/⌉ p = (mᵢ + p − 1) / p`.

Scope: the Graham (1966) `(2 − 1/p)` greedy-list-scheduling factor is a separate,
harder result and is not formalised here; it is cited.

Methodology credit: the project layout and the proof-checking workflow follow openai/ten-proofs
(Apache-2.0); no mathematical content is adapted. The bound is Brent (1974); the formalization here
is our own.

Three layers: this is the
proof layer, split after the fact, so `legacy`. `cdiv` lives in the Defs layer, `ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar`, and
the theorems below are stated, with the same names and `sorry` bodies, in the Statements layer,
`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar`, which this module never imports.
-/

public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar

/-- **Brent's bound, denominator-cleared.** For per-level work
`m` (a list whose length is the depth `T_∞` and whose sum is the work `T_1`) and
any number `p` of processors, the parallel time `T_p = Σ ⌈mᵢ/p⌉` satisfies
`p · T_p ≤ T_1 + T_∞·(p − 1)`. It holds for every `p` (at `p = 0` both sides are trivial);
dividing by `p > 0` is `bmls_parallel_bound_div`. -/
theorem bmls_parallel_bound (m : List ℕ) (p : ℕ) :
    p * (m.map (fun mi => cdiv mi p)).sum ≤ m.sum + m.length * (p - 1) := by
  induction m with
  | nil => simp
  | cons a t ih =>
    have hdiv : p * cdiv a p ≤ a + (p - 1) := by
      unfold cdiv
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.mul_div_le (a + p - 1) p).trans (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.add_mul, Nat.one_mul]
    omega

/-- **Brent's bound, divided.** For `p > 0` processors, `T_p ≤ T_∞ + (T_1 − T_∞)/p`, with truncated subtraction
and floor division. When every level carries work (`T_1 ≥ T_∞`) the subtraction is genuine. -/
theorem bmls_parallel_bound_div (m : List ℕ) (p : ℕ) (hp : 0 < p) :
    (m.map (fun mi => cdiv mi p)).sum ≤ m.length + (m.sum - m.length) / p := by
  have h := bmls_parallel_bound m p
  generalize (m.map (fun mi => cdiv mi p)).sum = T at h ⊢
  generalize m.sum = S at h ⊢
  generalize m.length = L at h ⊢
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have e : (q + 1) * L = L * q + L := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have h2 : (q + 1) * T ≤ S - L + (q + 1) * L := by omega
  have h3 : T ≤ (S - L + (q + 1) * L) / (q + 1) := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm T]
    exact h2
  rw [Nat.add_mul_div_left _ _ hp] at h3
  omega

#print axioms bmls_parallel_bound
#print axioms bmls_parallel_bound_div

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
