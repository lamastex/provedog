/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.PavingCount
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Tree.Basic

/-!
# Counting regular pavings: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.PavingCount (the module whole). Of the three layers (definitions,
statements, proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.PavingCount`. The declarations move from the namespace
`L1MDE.PavingCount` to `ProveDog.RegularPaving.PavingCount`; the statements are unchanged. `append_singleton_inj`,
`mem_sub` and `card_sub_lt` are not here: the definitions `sub` and `toTree` need them, so they sit in the Defs layer.
`numNodes_toTree` and `toTree_injective` are proved by well-founded recursion on `I.card`; their `termination_by`
clauses belong to the proofs and are not repeated here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.PavingCount

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

/-- Every node below the root is a node `w` followed by a last (root-end) turn `b`. -/
theorem exists_append_singleton (v : Label) (hv : v ≠ []) : ∃ w b, v = w ++ [b] := by
  sorry

/-- If the root `[]` is in `I`, then `toTree I` is a node with children `toTree (sub false I)` and
`toTree (sub true I)`. -/
theorem toTree_of_mem {I : Finset Label} (h : [] ∈ I) :
    toTree I = BinaryTree.node () (toTree (sub false I)) (toTree (sub true I)) := by
  sorry

/-- If the root `[]` is not in `I`, then `toTree I` is the empty tree `BinaryTree.nil`. -/
theorem toTree_of_not_mem {I : Finset Label} (h : [] ∉ I) : toTree I = BinaryTree.nil := by
  sorry

/-- Truncating the path `w ++ [b]` to depth `k >= 1` truncates `w` to depth `k - 1` and keeps the root turn. -/
theorem truncate_append_singleton {k : ℕ} (hk : 1 ≤ k) (w : Label) (b : Bool) :
    truncate k (w ++ [b]) = truncate (k - 1) w ++ [b] := by
  sorry

/-- If `I` is ancestor-closed, so is the re-rooted subtree `sub b I`, for each turn `b`. -/
theorem ancClosed_sub {I : Finset Label} (hI : AncClosed (· ∈ I)) (b : Bool) : AncClosed (· ∈ sub b I) := by
  sorry

/-- A paving with internal root is its root plus its two re-rooted subtrees. -/
theorem mem_iff_decomp {I : Finset Label} (h : [] ∈ I) {v : Label} :
    v ∈ I ↔ v = [] ∨ ∃ b w, v = w ++ [b] ∧ w ∈ sub b I := by
  sorry

/-- If the root `[]` is in `I`, then `I` has one element more than its two re-rooted subtrees together:
`I.card = (sub false I).card + (sub true I).card + 1`. -/
theorem card_decomp {I : Finset Label} (h : [] ∈ I) :
    I.card = (sub false I).card + (sub true I).card + 1 := by
  sorry

/-- `toTree` keeps the number of internal nodes. -/
theorem numNodes_toTree (I : Finset Label) (hI : AncClosed (· ∈ I)) : (toTree I).numNodes = I.card := by
  sorry

/-- `toTree` is injective on pavings (ancestor-closed sets). -/
theorem toTree_injective (I J : Finset Label) (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J))
    (h : toTree I = toTree J) : I = J := by
  sorry

/-- **Counting pavings.** A finite family of distinct pavings, each with `k` internal nodes (`k + 1` leaves), has at
most `catalan k` members. -/
theorem card_family_le_catalan {k : ℕ} (F : Finset (Finset Label))
    (hF : ∀ I ∈ F, AncClosed (· ∈ I) ∧ I.card = k) : F.card ≤ catalan k := by
  sorry

/-- `catalan k ≤ 4 ^ k`: `(k + 1) * catalan k` is the central binomial coefficient, which is at most `4 ^ k`. -/
theorem catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  sorry

/-- **The bound Lugosi-Nobel uses.** At most `4^k` distinct pavings with `k` internal nodes (`k + 1` leaves). -/
theorem card_family_le_four_pow {k : ℕ} (F : Finset (Finset Label))
    (hF : ∀ I ∈ F, AncClosed (· ∈ I) ∧ I.card = k) : F.card ≤ 4 ^ k := by
  sorry

end ProveDog.RegularPaving.PavingCount
