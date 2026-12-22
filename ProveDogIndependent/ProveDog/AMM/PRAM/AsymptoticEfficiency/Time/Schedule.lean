/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic

/-!
# Brent's bound, independently formalized (ℕ division)

One of two independent formal statements of Brent's scheduling bound, written from the prose alone
and built only by name (never in the release root, per `lakefile.toml`): a DAG of unit-time
operations as a `Finset`-based `Computation`, its work and depth, a schedule on `p` processors, and
the bound stated as `S_brent_independent`, here with natural-number (floor) division.
-/

namespace BrentIndependent

-- Define a computation as a DAG of operations.
-- An operation is represented by a natural number.
-- The dependencies are represented by a set of pairs (source, target).
structure Computation where
  operations : Finset Nat
  dependencies : Finset (Nat × Nat)

-- Work is the total number of operations.
def work (C : Computation) : Nat := C.operations.toList.length

-- Depth is the length of the longest dependency chain.
-- We define it as the longest path in the DAG.
def depth (C : Computation) : Nat :=
  let rec longestPath (v : Nat) (visited : Finset Nat) : Nat :=
    if visited.contains v then 0
    else
      let successors := C.dependencies.filter (fun e => e.1 = v).map Prod.snd
      successors.toList.foldl (fun acc u => max acc (longestPath u (visited.insert v))) 0
  C.operations.toList.foldl (fun acc v => max acc (longestPath v Finset.empty)) 0

-- A schedule on p processors is a function that assigns each operation to a processor.
-- The time of the schedule is the maximum time taken by any processor.
def schedule (C : Computation) (p : Nat) : Type :=
  { f : C.operations → Fin p // ∀ v, f v < p }

def scheduleTime (C : Computation) (p : Nat) (s : schedule C p) : Nat :=
  let rec time (v : Nat) (visited : Finset Nat) : Nat :=
    if visited.contains v then 0
    else
      let successors := C.dependencies.filter (fun e => e.1 = v).map Prod.snd
      successors.toList.foldl (fun acc u => acc + time u (visited.insert v)) 0
  C.operations.toList.foldl (fun acc v => max acc (time v Finset.empty)) 0

-- The theorem statement.
def S_brent_independent (C : Computation) (p : Nat) : Prop :=
  ∀ (s : schedule C p), scheduleTime C p s ≤ (work C) / p + depth C

end BrentIndependent
