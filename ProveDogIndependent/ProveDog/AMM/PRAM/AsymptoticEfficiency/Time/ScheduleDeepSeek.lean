/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import Mathlib

/-!
# Brent's bound, independently formalized (ℚ division)

The second of two independent formal statements of Brent's scheduling bound, written from the prose
alone and built only by name (never in the release root, per `lakefile.toml`): a `Fintype`-based
acyclic `Computation`, its work and depth, a schedule on `p` processors, and the bound stated as
`S_brent_independent`, here with rational division.
-/

namespace BrentIndependent

/-- A computation is a finite DAG of unit-time operations. -/
structure Computation where
  Op : Type
  fintypeOp : Fintype Op
  decEqOp : DecidableEq Op
  dep : Op → Op → Prop
  decDep : DecidableRel dep
  acyclic : ∀ x : Op, ¬ Relation.TransGen dep x x

/-- Work is the number of operations, i.e. the size of the DAG. -/
def work (C : Computation) : ℕ :=
  letI := C.fintypeOp
  Fintype.card C.Op

/-- A chain is a finite sequence in which consecutive operations have a dependency edge. -/
def IsDependencyChain (C : Computation) {n : ℕ} (v : Fin n → C.Op) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → C.dep (v i) (v j)

/-- `n` is the length (number of operations) of some dependency chain. -/
def HasChainLength (C : Computation) (n : ℕ) : Prop :=
  ∃ v : Fin n → C.Op, IsDependencyChain C v

/-- Depth is the maximum length of a dependency chain, counted in operations.
We use `work C` as a finite upper bound; acyclicity makes this the true maximum. -/
noncomputable def depth (C : Computation) : ℕ := by
  classical
  letI := C.fintypeOp
  letI := C.decEqOp
  letI := C.decDep
  exact Nat.findGreatest (fun n => HasChainLength C n) (work C)

/-- A schedule on `p` processors: unit-time operations, natural start times,
dependencies respected, and no two operations on the same processor start at
the same integer time. -/
structure Schedule (C : Computation) (p : ℕ) where
  start : C.Op → ℕ
  proc : C.Op → Fin p
  respects_dependencies : ∀ x y : C.Op, C.dep x y → start x + 1 ≤ start y
  no_processor_conflict :
    ∀ x y : C.Op, x ≠ y → proc x = proc y → start x ≠ start y

/-- The time of a schedule is the maximum completion time `start + 1`. -/
def Schedule.time {C : Computation} {p : ℕ} (s : Schedule C p) : ℕ :=
  letI := C.fintypeOp
  letI := C.decEqOp
  (Finset.univ : Finset C.Op).sup (fun x => s.start x + 1)

/-- Brent's scheduling theorem, stated as a proposition (not proved here). -/
def S_brent_independent : Prop :=
  ∀ (C : Computation) (p : ℕ), 0 < p →
    ∃ s : Schedule C p,
      (Schedule.time s : ℚ) ≤ (work C : ℚ) / (p : ℚ) + (depth C : ℚ)

end BrentIndependent
