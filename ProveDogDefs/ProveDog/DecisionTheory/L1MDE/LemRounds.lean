/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Lem-Rounds, the rounds of the minimum-distance search: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.LemRounds`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.LemRounds`. The definitions are moved here verbatim, in source
order, into the namespace `ProveDog.DecisionTheory.L1MDE.LemRounds`: the search's rounds `Run` with the code's facts as
its fields (the Compiles clauses), the round test `Run.Runs`, the `k = 3` run `runK3` in which every round runs, and
the `k = 4` run `runK4` (with its size differences `sdK4` and spans `XK4`) that has a loop round. No definition body
uses a theorem of the module.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.LemRounds

/-- The search's rounds, with the code's facts as hypotheses (the Compiles clauses). -/
structure Run (k L3 : ℕ) where
  /-- the span of round `r` -/
  X : ℕ → ℕ
  /-- its step -/
  s : ℕ → ℕ
  /-- its number of candidates -/
  h : ℕ → ℕ
  /-- its size difference -/
  sd : ℕ → ℕ
  X_zero : X 0 = L3 - 1
  X_succ : ∀ r, X (r + 1) = 2 * sd r
  s_def : ∀ r, s r = X r / (k - 1)
  h_le : ∀ r, h r ≤ X r / s r + 1
  sd_le : ∀ r, sd r ≤ s r

namespace Run

variable {k L3 : ℕ}

/-- Round `r` runs: round 0 always, round `r + 1` while the code's test `k / 2 < sd r` holds. -/
def Runs (R : Run k L3) : ℕ → Prop
  | 0 => True
  | r + 1 => R.Runs r ∧ k / 2 < R.sd r

end Run

/-- **`k = 3`, no termination**: a run satisfying every clause, with `L₃ = 5`, in which every round runs. -/
def runK3 : Run 3 5 where
  X := fun _ => 4
  s := fun _ => 2
  h := fun _ => 3
  sd := fun _ => 2
  X_zero := rfl
  X_succ := fun _ => rfl
  s_def := fun _ => rfl
  h_le := fun _ => le_rfl
  sd_le := fun _ => le_rfl

/-- The size differences of a `k = 4` run with `L₃ = 13`. -/
def sdK4 : ℕ → ℕ
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 0

def XK4 : ℕ → ℕ
  | 0 => 12
  | r + 1 => 2 * sdK4 r

/-- **Non-vacuity**: a `k = 4` run with a loop round. -/
def runK4 : Run 4 13 where
  X := XK4
  s := fun r => XK4 r / 3
  h := fun r => XK4 r / (XK4 r / 3) + 1
  sd := sdK4
  X_zero := rfl
  X_succ := fun _ => rfl
  s_def := fun _ => rfl
  h_le := fun _ => le_rfl
  sd_le := fun r => by
    rcases r with _ | _ | _ | r
    · decide
    · decide
    · decide
    · simp [sdK4]

end ProveDog.DecisionTheory.L1MDE.LemRounds
