/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
import Mathlib.Data.Tree.Basic
import Mathlib.Data.Nat.Log

/-!
# Tree reduction: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement here is `legacy`, never `pre-registered`.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce

universe u

variable {α : Type u}

/-- Every bracketing of `n` inputs has `W = n - 1`. -/
theorem work_eq (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : t.numNodes = n - 1 := by
  sorry

/-- A tree of height `h` has at most `2 ^ h` leaves. -/
theorem numLeaves_le_two_pow_height (t : BinaryTree α) : t.numLeaves ≤ 2 ^ t.height := by
  sorry

/-- Every bracketing of `n` inputs has depth at least `⌈log₂ n⌉`. -/
theorem depth_lower_bound (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : Nat.clog 2 n ≤ t.height := by
  sorry

/-- Every bracketing of `n` inputs has depth at most `n - 1`. -/
theorem depth_le_work (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : t.height ≤ n - 1 := by
  sorry

/-- The fold on `k + 1` inputs has `k + 1` leaves and depth `k`. -/
theorem fold_leaves_depth (k : ℕ) : (fold (k + 1)).numLeaves = k + 1 ∧ (fold (k + 1)).height = k := by
  sorry

/-- On `n ≥ 1` inputs the fold has `n` leaves, `W = n - 1` and `D = n - 1`. -/
theorem fold_work_depth (n : ℕ) (hn : 1 ≤ n) :
    (fold n).numLeaves = n ∧ (fold n).numNodes = n - 1 ∧ (fold n).height = n - 1 := by
  sorry

/-- Unfolding `balanced` at one input. -/
theorem balanced_of_le_one {n : ℕ} (h : n ≤ 1) : balanced n = BinaryTree.nil := by
  sorry

/-- Unfolding `balanced` at two or more inputs. -/
theorem balanced_of_two_le {n : ℕ} (h : 2 ≤ n) :
    balanced n = BinaryTree.node () (balanced ((n + 1) / 2)) (balanced (n / 2)) := by
  sorry

/-- The balanced tree on `n ≥ 1` inputs has `n` leaves. -/
theorem balanced_numLeaves : ∀ n : ℕ, 1 ≤ n → (balanced n).numLeaves = n := by
  sorry

/-- The balanced tree has depth at most `⌈log₂ n⌉`. -/
theorem balanced_height_le (n : ℕ) : (balanced n).height ≤ Nat.clog 2 n := by
  sorry

/-- The balanced tree does `W = n - 1` on `n ≥ 1` inputs. -/
theorem balanced_work (n : ℕ) (hn : 1 ≤ n) : (balanced n).numNodes = n - 1 := by
  sorry

/-- The balanced tree has depth `⌈log₂ n⌉` on `n ≥ 1` inputs. -/
theorem balanced_depth (n : ℕ) (hn : 1 ≤ n) : (balanced n).height = Nat.clog 2 n := by
  sorry

/-- At `n = 8`, `W = 7` and `D = 3`. -/
theorem balanced_eight : (balanced 8).numNodes = 7 ∧ (balanced 8).height = 3 := by
  sorry

/-- U0.L2: tree reduction is work-optimal. -/
theorem work_optimal (n : ℕ) (hn : 1 ≤ n) :
    (balanced n).numNodes = (fold n).numNodes ∧ (fold n).numNodes = n - 1 ∧
      (balanced n).height = Nat.clog 2 n ∧
      ∀ t : BinaryTree Unit, t.numLeaves = n → (balanced n).height ≤ t.height := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
