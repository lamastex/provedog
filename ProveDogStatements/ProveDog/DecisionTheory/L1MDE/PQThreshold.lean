/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max

/-!
# Monotone priority queues are threshold rules: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold (beside Exact and MergeNoG; the three layers:
definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof module, with the
SAME name and statement and a `sorry` body. It imports only Defs layers (this module's; Union's, for
`Antichain`; ThresholdPaving's and Labels') and Mathlib, never a proof module, and it is never imported together with
the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib files as the proof module, less the
tactic files, so that each statement elaborates to the same term on both sides. `prio_append_le`, `prune_reach` and
`split_reach`, proved by structural recursion in the proof module, keep their statements here with `sorry` bodies.

Split from ProveDog's v4.32 development module `L1MDE.PQThreshold` (namespace `ProveDog.L1MDE.PQThreshold`), after
the proofs. The declarations move from the namespace `ProveDog.L1MDE.PQThreshold` to
`ProveDog.DecisionTheory.L1MDE.PQThreshold`; the statements are unchanged. The namespaces opened move from
`L1MDE.Labels` and `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.ThresholdPaving`. No statement names a declaration of Exact (`IsCherry`, which `IsMinCherry`
uses, now sits in ThresholdPaving), so this layer neither imports Exact nor opens its namespace. Of Union it opens only
the definition `Antichain`, named in `lem_pruneTies`, now `ProveDog.RegularPaving.Union.Antichain`: the theorem
`ancClosed_empty`, which the source opened beside it, is used by the proofs only, and this layer imports Union's Defs
layer only.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.PQThreshold

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving
open ProveDog.RegularPaving.Union (Antichain)

variable {α : Type*} [LinearOrder α] {ψ : Label → α}

/-! ### Priorities and the `k`-th value -/

theorem prio_append_le (hψ : PrioMono ψ) : ∀ s v : Label, ψ (s ++ v) ≤ ψ v := by
  sorry

/-- Under a monotone priority, a node's priority is at most each ancestor's. -/
theorem prio_le_truncate (hψ : PrioMono ψ) (j : ℕ) (u : Label) : ψ u ≤ ψ (truncate j u) := by
  sorry

theorem isKthLargest_lt_false {k : ℕ} {t t' : α} (htt : t < t') (h : IsKthLargest ψ k t)
    (h' : IsKthLargest ψ k t') : False := by
  sorry

/-- The `k`-th largest value is well defined. -/
theorem isKthLargest_unique {k : ℕ} {t t' : α} (h : IsKthLargest ψ k t) (h' : IsKthLargest ψ k t') : t = t' := by
  sorry

theorem isKthSmallestOn_lt_false {T : Finset Label} {k : ℕ} {t t' : α} (htt : t < t')
    (h : IsKthSmallestOn T ψ k t) (h' : IsKthSmallestOn T ψ k t') : False := by
  sorry

/-- The `k`-th smallest value on `T` is well defined. -/
theorem isKthSmallestOn_unique {T : Finset Label} {k : ℕ} {t t' : α} (h : IsKthSmallestOn T ψ k t)
    (h' : IsKthSmallestOn T ψ k t') : t = t' := by
  sorry

/-! ### (i) Splitting -/

/-- After the split of a leaf `u` of largest `ψ`, every leaf has priority at most `ψ u`: its two children by
monotonicity, the other leaves by the choice of `u` (`Exact.seb_split_noninc`, for any monotone priority). -/
theorem split_leaf_le (hψ : PrioMono ψ) {S : Finset Label} (hI : AncClosed (· ∈ S)) {u w : Label}
    (hu : IsMaxLeaf ψ S u) (hw : w ∈ leavesOf (insert u S)) : ψ w ≤ ψ u := by
  sorry

/-- Along a splitting run from an ancestor-closed `S`: every state is ancestor-closed, gains one node per step, and its
nodes are those of `S` and the split leaves `x i`. -/
theorem splitRun_inv {S : Finset Label} (hS : AncClosed (· ∈ S)) {k : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun ψ S k θ x) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ (θ j).card = S.card + j ∧ ∀ v ∈ θ j, v ∈ S ∨ ∃ i < j, x i = v := by
  sorry

/-- **Prop-PQThreshold (i), the order.** The priorities of the split nodes do not increase. -/
theorem splitRun_order (hψ : PrioMono ψ) {S : Finset Label} (hS : AncClosed (· ∈ S)) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun ψ S k θ x) :
    ∀ i j, i ≤ j → j < k → ψ (x j) ≤ ψ (x i) := by
  sorry

/-- **Prop-PQThreshold (i).** Let `ψ` be monotone, and run the splitting queue from the root alone for `k = n + 1`
splits, each splitting a leaf of largest `ψ` (any tie-breaking); the split priorities are `ψ (x 0), ..., ψ (x n)`.
Then they do not increase, and with `t = ψ (x n)`: `{u : ψ u > t} ⊆ I(s_k) ⊆ {u : ψ u ≥ t}`, `I(s_k)` has `k` nodes,
and `t` is the `k`-th largest value of `ψ` over all nodes, counted with multiplicity. -/
theorem prop_pqThreshold_i (hψ : PrioMono ψ) {n : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun ψ ∅ (n + 1) θ x) :
    (∀ i j, i ≤ j → j ≤ n → ψ (x j) ≤ ψ (x i)) ∧ (∀ v, ψ (x n) < ψ v → v ∈ θ (n + 1)) ∧
      (∀ v ∈ θ (n + 1), ψ (x n) ≤ ψ v) ∧ (θ (n + 1)).card = n + 1 ∧ IsKthLargest ψ (n + 1) (ψ (x n)) := by
  sorry

/-! ### (ii) Pruning -/

/-- Along a pruning run from an ancestor-closed `T` with `ψ` monotone on `T`: every state is ancestor-closed, lies in
`T` and loses one node per step; the pruned nodes are the `x i`; and every pruned node has priority at most every
node still internal (`Exact.back_inv`, for a priority monotone on `T`). -/
theorem pruneRun_inv {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : PruneRun ψ T k θ x) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ θ j ⊆ T ∧ (θ j).card + j = T.card ∧
      (∀ i < j, x i ∈ T ∧ x i ∉ θ j) ∧ (∀ v ∈ T, v ∉ θ j → ∃ i < j, x i = v) ∧
      ∀ w ∈ T, w ∉ θ j → ∀ v ∈ θ j, ψ w ≤ ψ v := by
  sorry

/-- **Prop-PQThreshold (ii), the order.** The priorities of the pruned cherries do not decrease. -/
theorem pruneRun_order {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : PruneRun ψ T k θ x) :
    ∀ i j, i ≤ j → j < k → ψ (x i) ≤ ψ (x j) := by
  sorry

/-- **Prop-PQThreshold (ii).** Let `T = I(s)` be the internal-node set of a paving and `ψ` monotone on `T`, and prune
`k = n + 1` cherries, each a cherry of smallest `ψ` (any tie-breaking), with priorities `ψ (x 0), ..., ψ (x n)`. Then
they do not decrease, and with `t = ψ (x n)` the pruned set `P = T \ θ k` satisfies
`{u ∈ T : ψ u < t} ⊆ P ⊆ {u ∈ T : ψ u ≤ t}`, has `k` nodes, `t` is the `k`-th smallest value of `ψ` on `T`, counted
with multiplicity, and `P` contains every node of `T` below each of its elements. -/
theorem prop_pqThreshold_ii {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {n : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : PruneRun ψ T (n + 1) θ x) :
    (∀ i j, i ≤ j → j ≤ n → ψ (x i) ≤ ψ (x j)) ∧ (∀ v ∈ T, ψ v < ψ (x n) → v ∈ T \ θ (n + 1)) ∧
      (∀ v ∈ T \ θ (n + 1), ψ v ≤ ψ (x n)) ∧ (T \ θ (n + 1)).card = n + 1 ∧
      IsKthSmallestOn T ψ (n + 1) (ψ (x n)) ∧
      ∀ p ∈ T \ θ (n + 1), ∀ v ∈ T, AncOrSelf p v → v ∈ T \ θ (n + 1) := by
  sorry

/-! ### (iv) The possible pruned sets -/

/-- **Every admissible set is a pruned set** (the converse half of (iv)). Let `ψ` be monotone on `S`, and let `P ⊆ S`
contain every node of `S` below each of its elements, with `{u ∈ S : ψ u < t} ⊆ P ⊆ {ψ ≤ t}`. Prune, at each step, a
cherry lying at or below a node of `P` of least `ψ`: it lies in `P`, has that least value, and is a cherry of
smallest `ψ`. The run has `|P|` steps and ends at `S \ P`. -/
theorem prune_reach (t : α) :
    ∀ (m : ℕ) (S P : Finset Label), P.card = m → P ⊆ S → PrioMonoOn S ψ →
      (∀ p ∈ P, ∀ v ∈ S, AncOrSelf p v → v ∈ P) → (∀ v ∈ S, ψ v < t → v ∈ P) → (∀ v ∈ P, ψ v ≤ t) →
      ∃ θ x, PruneRun ψ S m θ x ∧ θ m = S \ P := by
  sorry

/-- **Prop-PQThreshold (iv).** Let `T = I(s)` be the internal-node set of a paving, `ψ` monotone on `T`, and `t` the
`k`-th smallest value of `ψ` on `T`. The pruned sets of the runs of `k` prunes, each a cherry of smallest `ψ` (every
such cherry may be drawn), are exactly the sets `P ⊆ T` of `k` nodes with `{u ∈ T : ψ u < t} ⊆ P ⊆ {u ∈ T : ψ u ≤ t}`
that contain every node of `T` below each of their elements. -/
theorem prop_pqThreshold_iv {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ} {t : α}
    (ht : IsKthSmallestOn T ψ k t) (P : Finset Label) :
    (∃ θ x, PruneRun ψ T k θ x ∧ T \ θ k = P) ↔
      P ⊆ T ∧ P.card = k ∧ (∀ v ∈ T, ψ v < t → v ∈ P) ∧ (∀ v ∈ P, ψ v ≤ t) ∧
        ∀ p ∈ P, ∀ v ∈ T, AncOrSelf p v → v ∈ P := by
  sorry

/-! ### (iii) and Lem-PruneTies: the ties, combinatorially -/

/-- **Every admissible tree is reached by splitting** (the construction behind (iii)). Let `ψ` be monotone, `I` an
ancestor-closed set holding every node with `ψ > t` and only nodes with `ψ ≥ t`, and `S ⊆ I` ancestor-closed. Split,
at each step, the shallowest ancestor outside the current tree of a node of `I` of largest `ψ` not yet split: it lies
in `I`, has that largest value, and is a leaf of largest `ψ`. The run has `|I| - |S|` steps and ends at `I`. -/
theorem split_reach (hψ : PrioMono ψ) (t : α) {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hgt : ∀ v, t < ψ v → v ∈ I) (hge : ∀ v ∈ I, t ≤ ψ v) :
    ∀ (m : ℕ) (S : Finset Label), S.card + m = I.card → S ⊆ I → AncClosed (· ∈ S) →
      ∃ θ x, SplitRun ψ S m θ x ∧ θ m = I := by
  sorry

/-- **Prop-PQThreshold (iii), the combinatorial half.** In (i), let `ψ` be strict and `t = ψ (x n) > 0`. Then two
nested nodes with `ψ = t` are equal (the nodes with `ψ = t` are pairwise disjoint). With `A = {ψ > t}` (finite, by
(i)): each node with `ψ = t` is the root or has its parent in `A`; whatever the tie-breaking, `I(s_k)` is `A` together
with a subset of `{ψ = t}` of size `k - |A|`; and every subset of `{ψ = t}` of that size occurs, as `I(s_k)` of some
run of `k` splits. -/
theorem prop_pqThreshold_iii [Zero α] (hψ : PrioStrict ψ) {n : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun ψ ∅ (n + 1) θ x) (ht : 0 < ψ (x n)) :
    (∀ v w, ψ v = ψ (x n) → ψ w = ψ (x n) → AncOrSelf v w → v = w) ∧
      ∃ A : Finset Label, (∀ v, v ∈ A ↔ ψ (x n) < ψ v) ∧ (∀ v, ψ v = ψ (x n) → v = [] ∨ parent v ∈ A) ∧
        (∃ X : Finset Label, (∀ v ∈ X, ψ v = ψ (x n)) ∧ X.card = n + 1 - A.card ∧ θ (n + 1) = A ∪ X) ∧
        ∀ X : Finset Label, (∀ v ∈ X, ψ v = ψ (x n)) → X.card = n + 1 - A.card →
          ∃ θ' x', SplitRun ψ ∅ (n + 1) θ' x' ∧ θ' (n + 1) = A ∪ X := by
  sorry

/-- **Lem-PruneTies, the combinatorial half.** In (ii), let `ψ(v) < ψ(u)` whenever `v` lies strictly below `u`, both
in `T`, and let `t = ψ (x n)`, the `k`-th smallest value of `ψ` on `T` by (ii) (`k = n + 1`). Then the nodes of `T`
with `ψ = t` are pairwise disjoint; the pruned set is `{u ∈ T : ψ u < t}` together with a subset of
`{u ∈ T : ψ u = t}` of size `k - |{u ∈ T : ψ u < t}|`; once a prune has value `t`, so do all later ones; and at every
state from which a node of value `t` is pruned, the cherries of smallest `ψ` are exactly the nodes of value `t` not
yet pruned. -/
theorem lem_pruneTies {T : Finset Label} (hT : AncClosed (· ∈ T))
    (hψ : ∀ u ∈ T, ∀ v ∈ T, AncOrSelf u v → u ≠ v → ψ v < ψ u) {n : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : PruneRun ψ T (n + 1) θ x) :
    Antichain (T.filter fun v => ψ v = ψ (x n)) ∧
      (∃ X : Finset Label, X ⊆ T.filter (fun v => ψ v = ψ (x n)) ∧
        X.card = n + 1 - (T.filter fun v => ψ v < ψ (x n)).card ∧
        T \ θ (n + 1) = (T.filter fun v => ψ v < ψ (x n)) ∪ X) ∧
      (∀ i j, i ≤ j → j ≤ n → ψ (x i) = ψ (x n) → ψ (x j) = ψ (x n)) ∧
      ∀ j ≤ n, ψ (x j) = ψ (x n) → ∀ v, IsMinCherry ψ (θ j) v ↔ v ∈ θ j ∧ ψ v = ψ (x n) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.PQThreshold
