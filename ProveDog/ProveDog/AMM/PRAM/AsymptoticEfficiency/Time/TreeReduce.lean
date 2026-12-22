/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
import Mathlib.Data.Tree.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Init

/-!
# Tree reduction: the work and the depth of every bracketing of a sum

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce

Three layers: this is the proof layer, split after the fact, so `legacy`. `fold` and `balanced` live in the Defs layer, `ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce`,
and each theorem below is stated, with the same name and a `sorry` body, in the Statements layer,
`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce`, which this module never imports.

A sum of `n` inputs, bracketed in any way, is a Mathlib `BinaryTree Unit` with `n` leaves: the leaves are the
inputs (read, not computed) and the internal nodes are the additions. So the work `W` is `numNodes`, and the
depth `D`, the most additions on one root-to-leaf path, is `height`. `⌈log₂ n⌉` is Mathlib's `Nat.clog 2 n`.
This is item 3 of the AMM design's §3.2, for the ScaDaMaLe book's unit 0: §2.1 (the fold, `T_seq = n - 1`, a
chain), §3.1 ("any bracketing of a sum of `n` numbers uses exactly `n - 1` additions"; the balanced tree has
`W = n - 1` and `D = ⌈log₂ n⌉`) and exercise U0.L2 (work-optimality of tree reduction).

* `work_eq`                     : every bracketing of `n` inputs has `W = n - 1`;
* `numLeaves_le_two_pow_height` : a tree of height `h` has at most `2 ^ h` leaves;
* `depth_lower_bound`           : every bracketing of `n` inputs has `D ≥ ⌈log₂ n⌉`;
* `depth_le_work`               : every bracketing of `n` inputs has `D ≤ n - 1`;
* `fold_work_depth`             : the left fold on `n ≥ 1` inputs has `W = D = n - 1` (via `fold_leaves_depth`);
* `balanced_numLeaves`, `balanced_height_le`, `balanced_work`, `balanced_depth` : the balanced tree on `n ≥ 1`
                                  inputs has `n` leaves, `W = n - 1` and `D = ⌈log₂ n⌉` (via the unfolding
                                  lemmas `balanced_of_le_one` and `balanced_of_two_le`);
* `balanced_eight`              : at `n = 8`, `W = 7` and `D = 3`;
* `work_optimal`                : U0.L2: the balanced tree does the fold's work `T_seq = n - 1`, at depth
                                  `⌈log₂ n⌉`, the least depth of any bracketing of `n` inputs.

Scope: the SHAPE of the computation. Not certified here: that every bracketing computes the same sum (the
associativity licence of §3.1); §3.1's level counts `n / 2^l` (for `n` a power of two); the PRAM time of a
bracketing, which is `BrentOnLevels` applied to the tree read as a `TopoDAG` (its additions as the nodes, numbered
in post-order, with child-to-parent edges), a bridge not formalised here. `T_seq` is the fold's work; the RAM's
step count is the RAM rung's (AMM design §3.1). Rule 5: this is the Mathlib-based form of the U0.L2 half of
`IasCert.Book.Unit00`, whose `RTree` re-declares `BinaryTree Unit`.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce

universe u

variable {α : Type u}

/-! ### Every bracketing -/

/-- **Every bracketing does the same work** (unit 0 §3.1): a tree with `n` leaves (the inputs) has exactly
`n - 1` internal nodes (the additions), whatever its shape. (`n ≥ 1` holds for every tree.) -/
theorem work_eq (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : t.numNodes = n - 1 := by
  have h := t.numLeaves_eq_numNodes_succ
  omega

/-- A tree of height `h` has at most `2 ^ h` leaves. -/
theorem numLeaves_le_two_pow_height (t : BinaryTree α) : t.numLeaves ≤ 2 ^ t.height := by
  induction t with
  | nil => exact Nat.one_le_two_pow
  | node _ l r ihl ihr =>
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hp : 2 ^ (max l.height r.height + 1) = 2 ^ max l.height r.height * 2 := by
      first | exact Nat.pow_succ 2 _ | exact pow_succ 2 _ | rw [Nat.pow_succ]
    show l.numLeaves + r.numLeaves ≤ 2 ^ (max l.height r.height + 1)
    omega

/-- **No bracketing beats `⌈log₂ n⌉`** (U0.L2, the depth half): every bracketing of `n` inputs has depth at least
`Nat.clog 2 n`, because a tree of height `h` has at most `2 ^ h` leaves. -/
theorem depth_lower_bound (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : Nat.clog 2 n ≤ t.height := by
  subst hn
  exact Nat.clog_le_of_le_pow (numLeaves_le_two_pow_height t)

/-- Every bracketing of `n` inputs has depth at most its work, `n - 1` (the fold attains it). -/
theorem depth_le_work (t : BinaryTree α) {n : ℕ} (hn : t.numLeaves = n) : t.height ≤ n - 1 := by
  have h1 := t.height_le_numNodes
  have h2 := work_eq t hn
  omega

/-! ### The fold: the RAM's chain (unit 0 §2.1); `fold` is in the Defs layer -/

/-- The fold on `k + 1` inputs has `k + 1` leaves and depth `k`. -/
theorem fold_leaves_depth (k : ℕ) : (fold (k + 1)).numLeaves = k + 1 ∧ (fold (k + 1)).height = k := by
  induction k with
  | zero => first | exact ⟨rfl, rfl⟩ | simp [fold]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : fold (k + 1 + 1) = BinaryTree.node () (fold (k + 1)) BinaryTree.nil := by
      first | rfl | simp only [fold]
    rw [e]
    refine ⟨?_, Nat.le_antisymm ?_ ?_⟩
    · show (fold (k + 1)).numLeaves + 1 = k + 1 + 1
      omega
    · exact Nat.succ_le_succ (Nat.max_le.2 ⟨Nat.le_of_eq h2, Nat.zero_le k⟩)
    · exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.le_max_left _ _))

/-- **The fold is a chain** (unit 0 §2.1): on `n ≥ 1` inputs the fold has `n` leaves, work `W = n - 1` and depth
`D = n - 1`. Every addition waits for the one before it, so a second processor has nothing to do. -/
theorem fold_work_depth (n : ℕ) (hn : 1 ≤ n) :
    (fold n).numLeaves = n ∧ (fold n).numNodes = n - 1 ∧ (fold n).height = n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2⟩ := fold_leaves_depth k
  exact ⟨h1, work_eq _ h1, by omega⟩

/-! ### The balanced tree (unit 0 §3.1); `balanced` is in the Defs layer -/

/-- Unfolding `balanced` at one input. -/
theorem balanced_of_le_one {n : ℕ} (h : n ≤ 1) : balanced n = BinaryTree.nil := by
  rw [balanced, dite_eq_left h]

/-- Unfolding `balanced` at two or more inputs. -/
theorem balanced_of_two_le {n : ℕ} (h : 2 ≤ n) :
    balanced n = BinaryTree.node () (balanced ((n + 1) / 2)) (balanced (n / 2)) := by
  have h' : ¬ n ≤ 1 := by omega
  rw [balanced, dite_eq_right h']

/-- The balanced tree on `n ≥ 1` inputs has `n` leaves: `⌈n/2⌉ + ⌊n/2⌋ = n`. -/
theorem balanced_numLeaves : ∀ n : ℕ, 1 ≤ n → (balanced n).numLeaves = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 1
    · rw [balanced_of_le_one h]
      show 1 = n
      omega
    · have h2 : 2 ≤ n := by omega
      have e1 := ih ((n + 1) / 2) (by omega) (by omega)
      have e2 := ih (n / 2) (by omega) (by omega)
      rw [balanced_of_two_le h2]
      show (balanced ((n + 1) / 2)).numLeaves + (balanced (n / 2)).numLeaves = n
      omega

/-- The balanced tree has depth at most `⌈log₂ n⌉`, since `⌈log₂ n⌉ = ⌈log₂ ⌈n/2⌉⌉ + 1` for `n ≥ 2`. -/
theorem balanced_height_le (n : ℕ) : (balanced n).height ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 1
    · rw [balanced_of_le_one h]
      exact Nat.zero_le _
    · have h2 : 2 ≤ n := by omega
      have hc : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
        have e := Nat.clog_of_two_le (b := 2) (by decide) h2
        rwa [show n + 2 - 1 = n + 1 by omega] at e
      have ih1 := ih ((n + 1) / 2) (by omega)
      have ih2 := ih (n / 2) (by omega)
      have hm := Nat.clog_mono_right 2 (show n / 2 ≤ (n + 1) / 2 by omega)
      rw [balanced_of_two_le h2, hc]
      exact Nat.succ_le_succ (Nat.max_le.2 ⟨ih1, Nat.le_trans ih2 hm⟩)

/-- **The balanced tree does the same work** (unit 0 §3.1): `W = n - 1` on `n ≥ 1` inputs. -/
theorem balanced_work (n : ℕ) (hn : 1 ≤ n) : (balanced n).numNodes = n - 1 :=
  work_eq _ (balanced_numLeaves n hn)

/-- **The balanced tree has depth `⌈log₂ n⌉`** (unit 0 §1 and §3.1) on `n ≥ 1` inputs. -/
theorem balanced_depth (n : ℕ) (hn : 1 ≤ n) : (balanced n).height = Nat.clog 2 n :=
  Nat.le_antisymm (balanced_height_le n) (depth_lower_bound _ (balanced_numLeaves n hn))

/-- **Unit 0 §3.1 at `n = 8`**: the balanced tree on eight inputs has `W = 7` and `D = 3`. -/
theorem balanced_eight : (balanced 8).numNodes = 7 ∧ (balanced 8).height = 3 := by
  have hw := balanced_work 8 (by decide)
  have hd := balanced_depth 8 (by decide)
  have hc : Nat.clog 2 8 = 3 := by
    first | exact Nat.clog_pow 2 3 (by decide) | decide
  exact ⟨by omega, by omega⟩

/-- **U0.L2: tree reduction is work-optimal.** On `n ≥ 1` inputs the balanced tree does exactly the fold's work,
`T_seq = n - 1` (no bracketing does less or more: `work_eq`), and its depth, `⌈log₂ n⌉`, is the least depth of
any bracketing of the `n` inputs. -/
theorem work_optimal (n : ℕ) (hn : 1 ≤ n) :
    (balanced n).numNodes = (fold n).numNodes ∧ (fold n).numNodes = n - 1 ∧
      (balanced n).height = Nat.clog 2 n ∧
      ∀ t : BinaryTree Unit, t.numLeaves = n → (balanced n).height ≤ t.height := by
  have hf := (fold_work_depth n hn).2.1
  refine ⟨(balanced_work n hn).trans hf.symm, hf, balanced_depth n hn, fun t ht => ?_⟩
  rw [balanced_depth n hn]
  exact depth_lower_bound t ht

#print axioms work_eq
#print axioms numLeaves_le_two_pow_height
#print axioms depth_lower_bound
#print axioms depth_le_work
#print axioms fold_leaves_depth
#print axioms fold_work_depth
#print axioms balanced_of_le_one
#print axioms balanced_of_two_le
#print axioms balanced_numLeaves
#print axioms balanced_height_le
#print axioms balanced_work
#print axioms balanced_depth
#print axioms balanced_eight
#print axioms work_optimal

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
