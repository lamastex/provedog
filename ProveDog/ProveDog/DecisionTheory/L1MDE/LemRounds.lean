/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.LemRounds
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lem-Rounds, the rounds of the minimum-distance search: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds (the three layers: definitions, statements, proofs). Of the
three layers, this is the proof layer. The definitions (the search's rounds `Run`, with the code's facts as its fields,
the Compiles clauses; the round test `Run.Runs`; the `k = 3` run `runK3` in which every round runs; the `k = 4` run
`runK4`, with its size differences `sdK4` and spans `XK4`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.LemRounds`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.LemRounds`,
which this module never imports. It imports the Defs layer, the Statements layer's own seven Mathlib files (so that
`^`, `≤` and `<` on `ℕ` elaborate with the same instances on both sides), and the tactic files
`Mathlib.Tactic.Linarith` (`linarith`, `nlinarith`) and `Mathlib.Tactic.Ring` (`ring`). No earlier release module is
cited.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/LemRounds.lean`
(namespace `IasCert.L1MDE.LemRounds`), read in the release namespace `ProveDog.DecisionTheory.L1MDE.LemRounds`. The
source's definitions are in the Defs layer, verbatim. The statements are unchanged and in the Statements layer's order
(with its `namespace Run` sections around `pow_bound`). Every hypothesis is the statement's own. The source's
`#print axioms` lines move after `end`, with full names. Where a proof departs from the source's:
- `import Mathlib` becomes the narrow imports above. `norm_num` (`test_iff`'s `0 < 2`, `pow_bound` at `0`) becomes
  `omega` and `decide`, so no NormNum file is named.
- The order lemma `lt_of_lt_of_le` (`rounds`, the step `e3`) becomes `Nat.lt_of_lt_of_le`.
- Five private helpers carry the source's monotonicity steps, each with the source's lemma as its first alternative and
  a direct proof after it: `lemRounds_mul_le_mul_left_aux` (`Nat.mul_le_mul_left`, then `Nat.mul_le_mul`, then
  `Nat.mul_le_mul_right` with `Nat.mul_comm`), used for every `Nat.mul_le_mul_left` step of `cands_le`, `shrink`,
  `rounds` and `pow_bound`; `lemRounds_mul_lt_mul_right_aux` (`mul_lt_mul_of_pos_right`, then `Nat.mul_le_mul_right`
  with `Nat.add_mul`, `Nat.one_mul` and `omega`); `lemRounds_lt_of_mul_lt_mul_left_aux` (`lt_of_mul_lt_mul_left`, then
  a case split on `Nat.lt_or_ge`), used in `stops`; `lemRounds_pow_pos_aux` (`pow_pos`, then induction with `pow_succ`
  and `Nat.mul_le_mul`); `lemRounds_pow_le_pow_left_aux` (`Nat.pow_le_pow_left`, then `pow_le_pow_left₀`, then
  induction with `pow_succ` and `Nat.mul_le_mul`). The second, fourth and fifth stand behind the source's step in
  `rounds` and `stops`, in a `first`.
- The round test `k / 2 < sd r` is read from the run hypothesis as a `have` (`span_ge`, `rounds`); `steps_pos` names the
  span bound `hX` before the division step; `rounds` splits the source's `rw [R.s_def, ← R.X_zero]` around a `first`;
  `k3_runs_forever` is a tactic proof in its successor case, and `witness_k4` states its two halves as `have`s.
- An alternative that ends in `ring` or in `rw` ends in `done` (or `all_goals rfl`), so that one leaving a goal fails
  and the next is tried.
- `first` keeps the source's step first and a direct proof second (and third), each closing its goal on its own, in:
  `test_iff` (`Nat.div_lt_iff_lt_mul` against `omega` both ways); `span_ge` (`rw [R.X_zero]` against `R.X_zero` as a
  `have`; `hr.2` against the unfolded `Runs` by `show`); `steps_pos` (`Nat.div_pos` against `Nat.le_div_iff_mul_le`);
  `cands_le` (`hs` read as `1 ≤ s r` against `omega`; `Nat.lt_div_mul_add` against a case split with
  `Nat.le_div_iff_mul_le`; `nlinarith` against `Nat.mul_assoc`, `Nat.mul_comm` and `omega`; `Nat.div_lt_iff_lt_mul`
  against a case split with `Nat.le_div_iff_mul_le`); `final_cands_le` (`Nat.le_of_not_lt` and `Nat.mul_div_le`
  against `omega`); `shrink` (`simpa` against `pow_zero` and `Nat.one_mul`; `Nat.mul_div_le` against a case split on
  `Nat.eq_zero_or_pos` with `Nat.le_div_iff_mul_le`; each `rw [pow_succ]; ring` and `ring` step against `ring` alone and
  a `rw` with `pow_succ`, `Nat.mul_assoc` and `Nat.mul_comm`); `rounds` (`hr.2`; `pow_pos` against
  `lemRounds_pow_pos_aux`; `Nat.mul_div_le` against `Nat.le_div_iff_mul_le`; `mul_lt_mul_of_pos_right` against
  `lemRounds_mul_lt_mul_right_aux`; the source's `rw [Nat.mul_assoc, Nat.mul_comm (R.sd r)]` against a `ring` equation;
  the `ring` steps as in `shrink`, the middle one against `simp only [Nat.mul_assoc]`);
  `final_after_loop` (the source's term against the same with `sd` named and the unfolded `Runs` by `show`);
  `pow_bound` (`decide`, `omega` and `simp` at `0`; `ring` against `rw`; `nlinarith` against `Nat.add_mul` and `omega`);
  `stops` (`Nat.pow_le_pow_left` against `lemRounds_pow_le_pow_left_aux`; `Nat.mul_le_mul` against `Nat.le_trans` of
  two one-sided steps; `linarith` against `omega`; `ring` against `rw`); `k3_runs_forever` (`trivial` against
  `True.intro`; the anonymous pair against the unfolded `Runs` by `show`); `witness_k4` (the anonymous pair and `h.2`
  against the unfolded `Runs` by `show`; `decide` against `omega`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.LemRounds

/-! ### Helpers (private to this proof module) -/

/-- Multiplying on the left keeps `≤` (the source's `Nat.mul_le_mul_left`). -/
private theorem lemRounds_mul_le_mul_left_aux {a b : ℕ} (c : ℕ) (h : a ≤ b) : c * a ≤ c * b := by
  first
  | exact Nat.mul_le_mul_left c h
  | exact Nat.mul_le_mul (Nat.le_refl c) h
  | (rw [Nat.mul_comm c a, Nat.mul_comm c b]
     exact Nat.mul_le_mul_right c h)

/-- Multiplying on the right by a positive number keeps `<` (the source's `mul_lt_mul_of_pos_right`). -/
private theorem lemRounds_mul_lt_mul_right_aux {a b c : ℕ} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  first
  | exact mul_lt_mul_of_pos_right h hc
  | (have h' : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c (show a + 1 ≤ b by omega)
     rw [Nat.add_mul, Nat.one_mul] at h'
     omega)

/-- A common left factor cancels from `<` (the source's `lt_of_mul_lt_mul_left`). -/
private theorem lemRounds_lt_of_mul_lt_mul_left_aux {a b c : ℕ} (h : a * b < a * c) : b < c := by
  first
  | exact lt_of_mul_lt_mul_left h (Nat.zero_le a)
  | (rcases Nat.lt_or_ge b c with hlt | hge
     · exact hlt
     · exfalso
       have h' : a * c ≤ a * b := lemRounds_mul_le_mul_left_aux a hge
       omega)

/-- A power of a positive number is positive (the source's `pow_pos`). -/
private theorem lemRounds_pow_pos_aux {a : ℕ} (ha : 0 < a) : ∀ n : ℕ, 0 < a ^ n
  | 0 => by
    first
    | exact pow_pos ha 0
    | (rw [pow_zero]
       all_goals omega)
  | n + 1 => by
    have ih := lemRounds_pow_pos_aux ha n
    first
    | exact pow_pos ha (n + 1)
    | (have h1 : 1 ≤ a ^ n := by omega
       have ha1 : 1 ≤ a := by omega
       have h2 : 1 * 1 ≤ a ^ (n + 1) := by
         rw [pow_succ]
         exact Nat.mul_le_mul h1 ha1
       omega)

/-- Powers keep `≤` (the source's `Nat.pow_le_pow_left`). -/
private theorem lemRounds_pow_le_pow_left_aux {a b : ℕ} (h : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by
    first
    | exact Nat.pow_le_pow_left h 0
    | (rw [pow_zero, pow_zero]
       all_goals exact Nat.le_refl 1)
  | n + 1 => by
    have ih := lemRounds_pow_le_pow_left_aux h n
    first
    | exact Nat.pow_le_pow_left h (n + 1)
    | exact pow_le_pow_left₀ (Nat.zero_le a) h (n + 1)
    | (rw [pow_succ, pow_succ]
       exact Nat.mul_le_mul ih h)

namespace Run

variable {k L3 : ℕ}

/-- The code's test in multiplicative form. -/
theorem test_iff {n : ℕ} : k / 2 < n ↔ k < n * 2 := by
  first
  | exact Nat.div_lt_iff_lt_mul (by omega)
  | (constructor
     · intro h
       omega
     · intro h
       omega)

theorem span_ge (R : Run k L3) (hL : k ≤ L3) : ∀ r, R.Runs r → k - 1 ≤ R.X r
  | 0, _ => by
    first
    | (rw [R.X_zero]; omega)
    | (have h0 := R.X_zero
       omega)
  | r + 1, hr => by
    rw [R.X_succ]
    have h2 : k / 2 < R.sd r := by
      first
      | exact hr.2
      | exact (show R.Runs r ∧ k / 2 < R.sd r from hr).2
    have := test_iff.mp h2
    omega

/-- A running round has a step of at least 1. -/
theorem steps_pos (R : Run k L3) (hk : 2 ≤ k) (hL : k ≤ L3) (r : ℕ) (hr : R.Runs r) : 0 < R.s r := by
  rw [R.s_def]
  have hX : k - 1 ≤ R.X r := R.span_ge hL r hr
  first
  | exact Nat.div_pos hX (by omega)
  | (have h1 : 1 ≤ R.X r / (k - 1) := (Nat.le_div_iff_mul_le (show 0 < k - 1 by omega)).2 (by omega)
     omega)

/-- A running round scores at most `2k - 2` candidates. -/
theorem cands_le (R : Run k L3) (hk : 2 ≤ k) (hL : k ≤ L3) (r : ℕ) (hr : R.Runs r) : R.h r ≤ 2 * k - 2 := by
  have hs : 0 < R.s r := R.steps_pos hk hL r hr
  have hs1 : 1 ≤ R.s r := by
    first
    | exact hs
    | omega
  have hX : R.X r < R.X r / (k - 1) * (k - 1) + (k - 1) := by
    first
    | exact Nat.lt_div_mul_add (by omega)
    | (rcases Nat.lt_or_ge (R.X r) (R.X r / (k - 1) * (k - 1) + (k - 1)) with hlt | hge
       · exact hlt
       · exfalso
         have h1 : (R.X r / (k - 1) + 1) * (k - 1) ≤ R.X r := by
           rw [Nat.add_mul, Nat.one_mul]
           omega
         have h2 := (Nat.le_div_iff_mul_le (show 0 < k - 1 by omega)).2 h1
         omega)
  rw [← R.s_def] at hX
  have hm : (k - 1) * 1 ≤ (k - 1) * R.s r := lemRounds_mul_le_mul_left_aux (k - 1) hs1
  have h2 : R.X r < 2 * (k - 1) * R.s r := by
    first
    | nlinarith
    | (have e1 : 2 * (k - 1) * R.s r = 2 * ((k - 1) * R.s r) := Nat.mul_assoc 2 (k - 1) (R.s r)
       have e2 : R.s r * (k - 1) = (k - 1) * R.s r := Nat.mul_comm (R.s r) (k - 1)
       rw [e1]
       omega)
  have h3 : R.X r / R.s r < 2 * (k - 1) := by
    first
    | exact (Nat.div_lt_iff_lt_mul hs).mpr h2
    | (rcases Nat.lt_or_ge (R.X r / R.s r) (2 * (k - 1)) with hlt | hge
       · exact hlt
       · exfalso
         have h5 : 2 * (k - 1) * R.s r ≤ R.X r := (Nat.le_div_iff_mul_le hs).1 hge
         omega)
  have h4 := R.h_le r
  generalize R.X r / R.s r = q at h3 h4
  omega

/-- The final round, `2 sd + 1` candidates after the loop stops, scores at most `2k - 2` too. -/
theorem final_cands_le (hk : 3 ≤ k) {sd : ℕ} (hsd : ¬ k / 2 < sd) : 2 * sd + 1 ≤ 2 * k - 2 := by
  first
  | (have h1 : sd ≤ k / 2 := Nat.le_of_not_lt hsd
     have h2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
     omega)
  | omega

/-- The size difference shrinks by a factor `2 / (k - 1)` per round. -/
theorem shrink (R : Run k L3) : ∀ r, (k - 1) ^ r * R.sd r ≤ 2 ^ r * R.s 0
  | 0 => by
    first
    | simpa using R.sd_le 0
    | (rw [pow_zero, pow_zero, Nat.one_mul, Nat.one_mul]
       exact R.sd_le 0)
  | r + 1 => by
    have ih := shrink R r
    have e1 : (k - 1) * R.sd (r + 1) ≤ 2 * R.sd r :=
      calc (k - 1) * R.sd (r + 1) ≤ (k - 1) * R.s (r + 1) := lemRounds_mul_le_mul_left_aux _ (R.sd_le _)
        _ = (k - 1) * (R.X (r + 1) / (k - 1)) := by rw [R.s_def]
        _ ≤ R.X (r + 1) := by
            first
            | exact Nat.mul_div_le _ _
            | (rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
               · have hz : (k - 1) * (R.X (r + 1) / (k - 1)) = 0 := by
                   rw [h0, Nat.zero_mul]
                 omega
               · have h1 := (Nat.le_div_iff_mul_le hpos).1 (Nat.le_refl (R.X (r + 1) / (k - 1)))
                 rw [Nat.mul_comm]
                 exact h1)
        _ = 2 * R.sd r := R.X_succ r
    calc (k - 1) ^ (r + 1) * R.sd (r + 1) = (k - 1) ^ r * ((k - 1) * R.sd (r + 1)) := by
          first
          | (rw [pow_succ]; ring; done)
          | (ring; done)
          | (rw [pow_succ, Nat.mul_assoc]; done)
      _ ≤ (k - 1) ^ r * (2 * R.sd r) := lemRounds_mul_le_mul_left_aux _ e1
      _ = 2 * ((k - 1) ^ r * R.sd r) := by
          first
          | (ring; done)
          | (rw [← Nat.mul_assoc, Nat.mul_comm ((k - 1) ^ r) 2, Nat.mul_assoc]; done)
      _ ≤ 2 * (2 ^ r * R.s 0) := lemRounds_mul_le_mul_left_aux _ ih
      _ = 2 ^ (r + 1) * R.s 0 := by
          first
          | (rw [pow_succ]; ring; done)
          | (ring; done)
          | (rw [pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]; done)

/-- **Lem-Rounds**: if round `r + 1` runs, then `k (k-1)^(r+1) < 2^(r+1) (L₃ - 1)`. -/
theorem rounds (R : Run k L3) (hk : 2 ≤ k) (r : ℕ) (hr : R.Runs (r + 1)) :
    k * (k - 1) ^ (r + 1) < 2 ^ (r + 1) * (L3 - 1) := by
  have h2 : k / 2 < R.sd r := by
    first
    | exact hr.2
    | exact (show R.Runs r ∧ k / 2 < R.sd r from hr).2
  have htest : k < 2 * R.sd r := by have := test_iff.mp h2; omega
  have hP : 0 < (k - 1) ^ r := by
    first
    | exact pow_pos (by omega) r
    | exact lemRounds_pow_pos_aux (by omega) r
  have ha : 0 < k - 1 := by omega
  have hS : (k - 1) * R.s 0 ≤ L3 - 1 := by
    rw [R.s_def]
    first
    | (rw [← R.X_zero]; exact Nat.mul_div_le _ _)
    | (have h1 := (Nat.le_div_iff_mul_le ha).1 (Nat.le_refl (R.X 0 / (k - 1)))
       have h0 := R.X_zero
       rw [Nat.mul_comm]
       omega)
  have e1 : k * (k - 1) ^ r < 2 * R.sd r * (k - 1) ^ r := by
    first
    | exact mul_lt_mul_of_pos_right htest hP
    | exact lemRounds_mul_lt_mul_right_aux htest hP
  have e2 : 2 * R.sd r * (k - 1) ^ r ≤ 2 * (2 ^ r * R.s 0) := by
    first
    | (rw [Nat.mul_assoc, Nat.mul_comm (R.sd r)]
       exact lemRounds_mul_le_mul_left_aux 2 (R.shrink r))
    | (have e : 2 * R.sd r * (k - 1) ^ r = 2 * ((k - 1) ^ r * R.sd r) := by ring
       rw [e]
       exact lemRounds_mul_le_mul_left_aux 2 (R.shrink r))
  have e3 : k * (k - 1) ^ r * (k - 1) < 2 * (2 ^ r * R.s 0) * (k - 1) := by
    first
    | exact mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le e1 e2) ha
    | exact lemRounds_mul_lt_mul_right_aux (Nat.lt_of_lt_of_le e1 e2) ha
  calc k * (k - 1) ^ (r + 1) = k * (k - 1) ^ r * (k - 1) := by
        first
        | (rw [pow_succ]; ring; done)
        | (ring; done)
        | (rw [pow_succ, Nat.mul_assoc]; done)
    _ < 2 * (2 ^ r * R.s 0) * (k - 1) := e3
    _ = 2 * 2 ^ r * ((k - 1) * R.s 0) := by
        first
        | (ring; done)
        | (rw [Nat.mul_comm (k - 1) (R.s 0)]; simp only [Nat.mul_assoc]; done)
    _ ≤ 2 * 2 ^ r * (L3 - 1) := lemRounds_mul_le_mul_left_aux _ hS
    _ = 2 ^ (r + 1) * (L3 - 1) := by
        first
        | (rw [pow_succ]; ring; done)
        | (ring; done)
        | (rw [pow_succ, Nat.mul_comm (2 ^ r) 2]; done)

/-- The final round after the last loop round scores at most `2k - 2` candidates. -/
theorem final_after_loop (R : Run k L3) (hk : 3 ≤ k) {r : ℕ} (hr : R.Runs r) (hstop : ¬ R.Runs (r + 1)) :
    2 * R.sd r + 1 ≤ 2 * k - 2 := by
  first
  | exact final_cands_le hk (fun h => hstop ⟨hr, h⟩)
  | exact final_cands_le (sd := R.sd r) hk (fun h => hstop (show R.Runs r ∧ k / 2 < R.sd r from ⟨hr, h⟩))

end Run

/-- `(n + 2) 2^n ≤ 2 · 3^n`: the counting step of termination. -/
theorem pow_bound : ∀ n : ℕ, (n + 2) * 2 ^ n ≤ 2 * 3 ^ n
  | 0 => by
    first
    | decide
    | omega
    | (simp; done)
  | n + 1 => by
    have ih := pow_bound n
    calc (n + 1 + 2) * 2 ^ (n + 1) = 2 * ((n + 3) * 2 ^ n) := by
          first
          | (ring; done)
          | (rw [pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.mul_comm (n + 1 + 2) 2, Nat.mul_assoc]
             all_goals rfl)
      _ ≤ 3 * ((n + 2) * 2 ^ n) := by
          first
          | nlinarith [Nat.zero_le (n * 2 ^ n)]
          | (rw [Nat.add_mul, Nat.add_mul]
             omega)
      _ ≤ 3 * (2 * 3 ^ n) := lemRounds_mul_le_mul_left_aux 3 ih
      _ = 2 * 3 ^ (n + 1) := by
          first
          | (ring; done)
          | (rw [pow_succ, Nat.mul_comm (3 ^ n) 3, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 3 2]; done)

namespace Run

variable {k L3 : ℕ}

/-- **The search stops** for `k ≥ 4`: round `⌊L₃ / 2⌋` does not run. Here `k ≥ 4` enters: `k - 1 ≥ 3 > 2`. -/
theorem stops (R : Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) : ¬ R.Runs (L3 / 2) := by
  intro hrun
  obtain ⟨r, hr⟩ : ∃ r, L3 / 2 = r + 1 := ⟨L3 / 2 - 1, by omega⟩
  rw [hr] at hrun
  have h1 := R.rounds (by omega) r hrun
  have h3 : 3 ^ (r + 1) ≤ (k - 1) ^ (r + 1) := by
    first
    | exact Nat.pow_le_pow_left (by omega) _
    | exact lemRounds_pow_le_pow_left_aux (by omega) _
  have h4 := pow_bound (r + 1)
  have h5 : 4 * 3 ^ (r + 1) ≤ k * (k - 1) ^ (r + 1) := by
    first
    | exact Nat.mul_le_mul hk h3
    | exact Nat.le_trans (Nat.mul_le_mul_right (3 ^ (r + 1)) hk) (lemRounds_mul_le_mul_left_aux k h3)
  have h6 : (r + 1 + 2) * 2 ^ (r + 1) * 2 < 2 ^ (r + 1) * (L3 - 1) := by
    first
    | linarith
    | omega
  have h7 : (r + 1 + 2) * 2 < L3 - 1 := by
    have h8 : 2 ^ (r + 1) * ((r + 1 + 2) * 2) < 2 ^ (r + 1) * (L3 - 1) := by
      calc 2 ^ (r + 1) * ((r + 1 + 2) * 2) = (r + 1 + 2) * 2 ^ (r + 1) * 2 := by
            first
            | (ring; done)
            | (rw [Nat.mul_comm (2 ^ (r + 1)), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (r + 1))]; done)
        _ < 2 ^ (r + 1) * (L3 - 1) := h6
    exact lemRounds_lt_of_mul_lt_mul_left_aux h8
  omega

end Run

theorem k3_runs_forever : ∀ r, runK3.Runs r
  | 0 => by
    first
    | exact trivial
    | exact True.intro
  | r + 1 => by
    have ih := k3_runs_forever r
    first
    | exact ⟨ih, by show 3 / 2 < 2; decide⟩
    | exact (show runK3.Runs r ∧ 3 / 2 < runK3.sd r from ⟨ih, show 3 / 2 < 2 by decide⟩)

theorem witness_k4 : runK4.Runs 1 ∧ ¬ runK4.Runs 2 := by
  have h1 : runK4.Runs 1 := by
    first
    | exact ⟨trivial, by show 4 / 2 < 4; decide⟩
    | exact (show runK4.Runs 0 ∧ 4 / 2 < runK4.sd 0 from ⟨trivial, show 4 / 2 < 4 by decide⟩)
  have hn : ¬ runK4.Runs 2 := by
    intro h
    have h2 : 4 / 2 < 2 := by
      first
      | exact h.2
      | exact (show runK4.Runs 1 ∧ 4 / 2 < runK4.sd 1 from h).2
    first
    | exact absurd h2 (by decide)
    | omega
  exact ⟨h1, hn⟩

end ProveDog.DecisionTheory.L1MDE.LemRounds

#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.test_iff
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.span_ge
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.steps_pos
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.cands_le
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.final_cands_le
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.shrink
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.rounds
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.final_after_loop
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.pow_bound
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.Run.stops
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.k3_runs_forever
#print axioms ProveDog.DecisionTheory.L1MDE.LemRounds.witness_k4
