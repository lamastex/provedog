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

/-!
# Lem-Rounds, the rounds of the minimum-distance search: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's,
less the tactic files, so that the statements (`^`, `≤` and `<` on `ℕ`) elaborate with the same instances on both
sides.

Split from ProveDog's v4.32 development module `L1MDE.LemRounds`, after the proofs. The names move from
`L1MDE.LemRounds` to `ProveDog.DecisionTheory.L1MDE.LemRounds`; the statements are otherwise unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.LemRounds

namespace Run

variable {k L3 : ℕ}

/-- The code's test in multiplicative form. -/
theorem test_iff {n : ℕ} : k / 2 < n ↔ k < n * 2 := by
  sorry

theorem span_ge (R : Run k L3) (hL : k ≤ L3) : ∀ r, R.Runs r → k - 1 ≤ R.X r := by
  sorry

/-- A running round has a step of at least 1. -/
theorem steps_pos (R : Run k L3) (hk : 2 ≤ k) (hL : k ≤ L3) (r : ℕ) (hr : R.Runs r) : 0 < R.s r := by
  sorry

/-- A running round scores at most `2k - 2` candidates. -/
theorem cands_le (R : Run k L3) (hk : 2 ≤ k) (hL : k ≤ L3) (r : ℕ) (hr : R.Runs r) : R.h r ≤ 2 * k - 2 := by
  sorry

/-- The final round, `2 sd + 1` candidates after the loop stops, scores at most `2k - 2` too. -/
theorem final_cands_le (hk : 3 ≤ k) {sd : ℕ} (hsd : ¬ k / 2 < sd) : 2 * sd + 1 ≤ 2 * k - 2 := by
  sorry

/-- The size difference shrinks by a factor `2 / (k - 1)` per round. -/
theorem shrink (R : Run k L3) : ∀ r, (k - 1) ^ r * R.sd r ≤ 2 ^ r * R.s 0 := by
  sorry

/-- **Lem-Rounds**: if round `r + 1` runs, then `k (k-1)^(r+1) < 2^(r+1) (L₃ - 1)`. -/
theorem rounds (R : Run k L3) (hk : 2 ≤ k) (r : ℕ) (hr : R.Runs (r + 1)) :
    k * (k - 1) ^ (r + 1) < 2 ^ (r + 1) * (L3 - 1) := by
  sorry

/-- The final round after the last loop round scores at most `2k - 2` candidates. -/
theorem final_after_loop (R : Run k L3) (hk : 3 ≤ k) {r : ℕ} (hr : R.Runs r) (hstop : ¬ R.Runs (r + 1)) :
    2 * R.sd r + 1 ≤ 2 * k - 2 := by
  sorry

end Run

/-- `(n + 2) 2^n ≤ 2 · 3^n`: the counting step of termination. -/
theorem pow_bound : ∀ n : ℕ, (n + 2) * 2 ^ n ≤ 2 * 3 ^ n := by
  sorry

namespace Run

variable {k L3 : ℕ}

/-- **The search stops** for `k ≥ 4`: round `⌊L₃ / 2⌋` does not run. Here `k ≥ 4` enters: `k - 1 ≥ 3 > 2`. -/
theorem stops (R : Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) : ¬ R.Runs (L3 / 2) := by
  sorry

end Run

theorem k3_runs_forever : ∀ r, runK3.Runs r := by
  sorry

theorem witness_k4 : runK4.Runs 1 ∧ ¬ runK4.Runs 2 := by
  sorry

end ProveDog.DecisionTheory.L1MDE.LemRounds
