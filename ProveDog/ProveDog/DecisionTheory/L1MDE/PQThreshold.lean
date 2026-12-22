/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max

/-!
# Monotone priority queues are threshold rules: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`PrioMono`, `PrioMonoOn`, `PrioStrict`, `IsKthLargest`, `IsKthSmallestOn`, `IsMaxLeaf`, `SplitRun`,
`IsMinCherry`, `PruneRun`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PQThreshold`, which this module never imports. It imports the Defs
layers of PQThreshold, Exact, Union, ThresholdPaving and Labels; the proof modules of Exact, Union, ThresholdPaving and
Labels, for their frozen theorems, cited, never re-proved: Exact's `ancClosed_insert_leaf` and `parent_eq_truncate`,
Union's `ancClosed_empty`, ThresholdPaving's `mem_leavesOf`, `exists_leafOf`, `parent_truncate`, `ancOrSelf_child`,
`exists_cherry_below` and `ancClosed_erase_cherry`, and Labels' `truncate_of_le`, `truncate_truncate`,
`truncate_succ_of_lt` and `eq_of_ancOrSelf_of_length_le`; and the Statements' three Mathlib files.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/PQThreshold.lean`
(namespace `ProveDog.L1MDE.PQThreshold`). The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact` and `ProveDog.L1MDE.Union` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact` and
`ProveDog.RegularPaving.Union`. The source's cherry lemmas of Exact (`ancOrSelf_child`, `exists_cherry_below`,
`ancClosed_erase_cherry`) are ThresholdPaving's now. Exact is still imported, for `ancClosed_insert_leaf`, which no
RegularPaving module holds (`split_leaf_le`, `splitRun_inv`, `split_reach`), and for `parent_eq_truncate`
(`prop_pqThreshold_iii`, kept first, with ThresholdPaving's `parent_truncate` second). Every hypothesis is the
statement's own. Where a proof differs from the source's:
- Three private helpers: `pqThreshold_le_or_lt_aux` (`a ≤ b ∨ b < a`: Mathlib's `le_or_gt` first, `lt_trichotomy`
  second) replaces the source's `by_contra` with `rw [not_le]` (`prune_reach`, `split_reach`, `lem_pruneTies`); `pqThreshold_lt_or_eq_aux` holds the
  source's `lt_or_eq_of_le` (kept first, `lt_trichotomy` second; `prop_pqThreshold_iii`, `lem_pruneTies`);
  `pqThreshold_card_union_aux` holds the source's `Finset.card_union_of_disjoint` (kept first, then
  `Finset.card_union_eq_card_add_card`, then `Finset.card_union_add_card_inter` with
  `Finset.disjoint_iff_inter_eq_empty`; `prop_pqThreshold_iii`, `lem_pruneTies`).
- Tactics outside the imports are replaced: `by_contra` on a membership or on an equation of labels by `by_cases`
  (`prop_pqThreshold_i`, `prop_pqThreshold_iii`, `lem_pruneTies`); `right` by `refine Or.inr ?_`
  (`prop_pqThreshold_iii`).
- Order lemmas on `ℕ`: `le_rfl` becomes `Nat.le_refl` (`prop_pqThreshold_i`, `prop_pqThreshold_ii`, `lem_pruneTies`);
  `le_of_eq` and `le_trans` become `Nat.le_of_eq` and `Nat.le_trans` (`prop_pqThreshold_i`, `prop_pqThreshold_ii`,
  `isKthSmallestOn_lt_false`); `lt_or_eq_of_le` becomes `Nat.lt_or_ge` with `obtain rfl` (`pruneRun_order`);
  `lt_of_le_of_ne` with `le_of_eq` becomes a `Nat.lt_or_ge` case split (`prop_pqThreshold_iii`); the closings by
  `lt_irrefl` / `lt_of_le_of_lt` on card bounds become `omega` over typed `have`s (`isKthSmallestOn_lt_false`,
  `prop_pqThreshold_ii`); `min_eq_left (by omega)` becomes `have hmin : min _ _ = _ := by omega`
  (`prop_pqThreshold_iii`); `hcardAX` is closed by `omega` after the union helper, not by `rw`
  (`prop_pqThreshold_iii`).
- `lt_of_lt_of_eq ht hv.symm` becomes a `have` proved by `rw [hv]` (`prop_pqThreshold_iii`, twice).
- Several steps are stated as `have`s before use (`hTT`, `hsub'` in `pruneRun_inv`; `hex`, `hins` in `split_reach`;
  `hE`, `hE'` in `prop_pqThreshold_iii`), so that each can carry a `first`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `prio_le_truncate` (`unfold truncate` with `List.take_append_drop`, as ThresholdPaving's `mass_le_mass_truncate`);
  `splitRun_order` (`Nat.le_induction` against an induction on `j`); `splitRun_inv` and `pruneRun_inv` (the card
  step: the source's `omega` against `omega` after a rewrite by `Finset.card_insert_of_notMem` /
  `Finset.card_erase_of_mem`);
  `prop_pqThreshold_i` (`Finset.notMem_empty` against `simp`; `Finset.card_empty` with `Nat.zero_add` against `simp`;
  `Finset.mem_insert_self` against `Finset.mem_insert`; `Finset.ssubset_iff_subset_ne`, `Finset.filter_subset` and
  `Finset.card_lt_card` against a bound through `Finset.erase`); `pruneRun_inv` (`Finset.Subset.refl`;
  `(Finset.erase_subset _ _).trans`); `prop_pqThreshold_ii` (`not_le`; `Finset.card_sdiff_add_card_eq_card` against
  `Finset.card_sdiff_add_card_inter`); `prune_reach` (`Finset.sdiff_empty` against `simp`); `prop_pqThreshold_iv`
  (`Finset.sdiff_sdiff_eq_self` against `ext`); `split_reach` (`Finset.exists_mem_notMem_of_card_lt_card` against
  `Finset.exists_of_ssubset`; `Finset.insert_subset_iff` against a direct proof); `prop_pqThreshold_iii`
  (`simp at hj` against `absurd (Nat.zero_le j)`; `parent_eq_truncate` against `parent_truncate`;
  `Finset.empty_subset` against `simp`; `Finset.card_empty` with `Nat.zero_add` against `simp`); `lem_pruneTies`
  (`simp at hl` against `omega` on a typed length equation).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.PQThreshold

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving
open ProveDog.RegularPaving.Union (ancClosed_empty Antichain)
open ProveDog.DecisionTheory.L1MDE.Exact (ancClosed_insert_leaf parent_eq_truncate)

variable {α : Type*} [LinearOrder α] {ψ : Label → α}

/-! ### Helpers (private to this proof module) -/

/-- In a linear order, `a ≤ b` or `b < a`: the case split that replaces the source's `by_contra` with `not_le`
(Mathlib's `le_or_gt` first, `lt_trichotomy` second). -/
private theorem pqThreshold_le_or_lt_aux (a b : α) : a ≤ b ∨ b < a := by
  first
  | exact le_or_gt a b
  | (rcases lt_trichotomy a b with h | h | h
     · exact Or.inl (le_of_lt h)
     · exact Or.inl (le_of_eq h)
     · exact Or.inr h)

/-- `a ≤ b` gives `a < b` or `a = b` (the source's `lt_or_eq_of_le`, kept first). -/
private theorem pqThreshold_lt_or_eq_aux {a b : α} (h : a ≤ b) : a < b ∨ a = b := by
  first
  | exact lt_or_eq_of_le h
  | (rcases lt_trichotomy a b with h' | h' | h'
     · exact Or.inl h'
     · exact Or.inr h'
     · exact absurd (lt_of_le_of_lt h h') (lt_irrefl a))

/-- Two disjoint finite sets of labels: their union has the sum of their sizes (the source's
`Finset.card_union_of_disjoint`, kept first). -/
private theorem pqThreshold_card_union_aux {s t : Finset Label} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  first
  | exact Finset.card_union_of_disjoint h
  | exact Finset.card_union_eq_card_add_card.2 h
  | (have h1 := Finset.card_union_add_card_inter s t
     have h2 : s ∩ t = ∅ := Finset.disjoint_iff_inter_eq_empty.1 h
     rw [h2, Finset.card_empty] at h1
     omega)

/-! ### Priorities and the `k`-th value -/

theorem prio_append_le (hψ : PrioMono ψ) : ∀ s v : Label, ψ (s ++ v) ≤ ψ v
  | [], _ => le_refl _
  | b :: s, v => le_trans (hψ b (s ++ v)) (prio_append_le hψ s v)

/-- Under a monotone priority, a node's priority is at most each ancestor's. -/
theorem prio_le_truncate (hψ : PrioMono ψ) (j : ℕ) (u : Label) : ψ u ≤ ψ (truncate j u) := by
  have h := prio_append_le hψ (u.take (u.length - j)) (truncate j u)
  first
  | (unfold truncate at h ⊢
     rwa [List.take_append_drop] at h)
  | (have e : u.take (u.length - j) ++ truncate j u = u := by
       show u.take (u.length - j) ++ u.drop (u.length - j) = u
       rw [List.take_append_drop]
     rw [e] at h
     exact h)

theorem isKthLargest_lt_false {k : ℕ} {t t' : α} (htt : t < t') (h : IsKthLargest ψ k t)
    (h' : IsKthLargest ψ k t') : False := by
  obtain ⟨⟨A, hA, hAk⟩, -⟩ := h
  obtain ⟨-, B, hBk, hB⟩ := h'
  have hsub : B ⊆ A := fun v hv => (hA v).2 (lt_of_lt_of_le htt (hB v hv))
  have := Finset.card_le_card hsub
  omega

/-- The `k`-th largest value is well defined. -/
theorem isKthLargest_unique {k : ℕ} {t t' : α} (h : IsKthLargest ψ k t) (h' : IsKthLargest ψ k t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact (isKthLargest_lt_false hlt h h').elim
  · exact heq
  · exact (isKthLargest_lt_false hgt h' h).elim

theorem isKthSmallestOn_lt_false {T : Finset Label} {k : ℕ} {t t' : α} (htt : t < t')
    (h : IsKthSmallestOn T ψ k t) (h' : IsKthSmallestOn T ψ k t') : False := by
  have hsub : (T.filter fun v => ψ v ≤ t) ⊆ T.filter fun v => ψ v < t' := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_of_le_of_lt hv.2 htt⟩
  have h1 : k ≤ (T.filter fun v => ψ v < t').card := Nat.le_trans h.2 (Finset.card_le_card hsub)
  have h2 : (T.filter fun v => ψ v < t').card < k := h'.1
  omega

/-- The `k`-th smallest value on `T` is well defined. -/
theorem isKthSmallestOn_unique {T : Finset Label} {k : ℕ} {t t' : α} (h : IsKthSmallestOn T ψ k t)
    (h' : IsKthSmallestOn T ψ k t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact (isKthSmallestOn_lt_false hlt h h').elim
  · exact heq
  · exact (isKthSmallestOn_lt_false hgt h' h).elim

/-! ### (i) Splitting -/

/-- After the split of a leaf `u` of largest `ψ`, every leaf has priority at most `ψ u`: its two children by
monotonicity, the other leaves by the choice of `u` (`Exact.seb_split_noninc`, for any monotone priority). -/
theorem split_leaf_le (hψ : PrioMono ψ) {S : Finset Label} (hI : AncClosed (· ∈ S)) {u w : Label}
    (hu : IsMaxLeaf ψ S u) (hw : w ∈ leavesOf (insert u S)) : ψ w ≤ ψ u := by
  have hleaf := (mem_leavesOf (ancClosed_insert_leaf hI hu.1)).1 hw
  have hnot : w ∉ insert u S := hleaf.1
  rw [Finset.mem_insert, not_or] at hnot
  rcases hleaf.2 with h0 | hp
  · exact hu.2 w ((mem_leavesOf hI).2 ⟨hnot.2, Or.inl h0⟩)
  · change parent w ∈ insert u S at hp
    rcases Finset.mem_insert.1 hp with hpu | hpS
    · cases w with
      | nil =>
        change [] = u at hpu
        exact absurd hpu hnot.1
      | cons b v =>
        change v = u at hpu
        rw [← hpu]
        exact hψ b v
    · exact hu.2 w ((mem_leavesOf hI).2 ⟨hnot.2, Or.inr hpS⟩)

/-- Along a splitting run from an ancestor-closed `S`: every state is ancestor-closed, gains one node per step, and its
nodes are those of `S` and the split leaves `x i`. -/
theorem splitRun_inv {S : Finset Label} (hS : AncClosed (· ∈ S)) {k : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun ψ S k θ x) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ (θ j).card = S.card + j ∧ ∀ v ∈ θ j, v ∈ S ∨ ∃ i < j, x i = v := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hrun.1]
    exact ⟨hS, rfl, fun v hv => Or.inl hv⟩
  | succ j ih =>
    intro hj
    obtain ⟨hI, hcard, hmem⟩ := ih (by omega)
    obtain ⟨hmax, hθ⟩ := hrun.2 j (by omega)
    have hnot : x j ∉ θ j := ((mem_leavesOf hI).1 hmax.1).1
    have hc := Finset.card_insert_of_notMem hnot
    rw [hθ]
    refine ⟨ancClosed_insert_leaf hI hmax.1, ?_, fun v hv => ?_⟩
    · first
      | omega
      | (rw [hc, hcard]
         all_goals omega)
    · rcases Finset.mem_insert.1 hv with h | h
      · exact Or.inr ⟨j, by omega, h.symm⟩
      · rcases hmem v h with h' | ⟨i, hi, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨i, by omega, h'⟩

/-- **Prop-PQThreshold (i), the order.** The priorities of the split nodes do not increase. -/
theorem splitRun_order (hψ : PrioMono ψ) {S : Finset Label} (hS : AncClosed (· ∈ S)) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun ψ S k θ x) :
    ∀ i j, i ≤ j → j < k → ψ (x j) ≤ ψ (x i) := by
  first
  | (intro i j hij
     induction j, hij using Nat.le_induction with
     | base => exact fun _ => le_refl _
     | succ m _ ih =>
       intro hm
       have hstep := hrun.2 m (by omega)
       have hnext := (hrun.2 (m + 1) hm).1.1
       rw [hstep.2] at hnext
       exact le_trans (split_leaf_le hψ (splitRun_inv hS hrun m (by omega)).1 hstep.1 hnext) (ih (by omega)))
  | (intro i j
     induction j with
     | zero =>
       intro hij _
       obtain rfl : i = 0 := by omega
       exact le_refl _
     | succ m ih =>
       intro hij hm
       rcases Nat.lt_or_ge m i with hlt | hge
       · obtain rfl : i = m + 1 := by omega
         exact le_refl _
       · have hstep := hrun.2 m (by omega)
         have hnext := (hrun.2 (m + 1) hm).1.1
         rw [hstep.2] at hnext
         exact le_trans (split_leaf_le hψ (splitRun_inv hS hrun m (by omega)).1 hstep.1 hnext)
           (ih hge (by omega)))

/-- **Prop-PQThreshold (i).** Let `ψ` be monotone, and run the splitting queue from the root alone for `k = n + 1`
splits, each splitting a leaf of largest `ψ` (any tie-breaking); the split priorities are `ψ (x 0), ..., ψ (x n)`.
Then they do not increase, and with `t = ψ (x n)`: `{u : ψ u > t} ⊆ I(s_k) ⊆ {u : ψ u ≥ t}`, `I(s_k)` has `k` nodes,
and `t` is the `k`-th largest value of `ψ` over all nodes, counted with multiplicity. -/
theorem prop_pqThreshold_i (hψ : PrioMono ψ) {n : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hrun : SplitRun ψ ∅ (n + 1) θ x) :
    (∀ i j, i ≤ j → j ≤ n → ψ (x j) ≤ ψ (x i)) ∧ (∀ v, ψ (x n) < ψ v → v ∈ θ (n + 1)) ∧
      (∀ v ∈ θ (n + 1), ψ (x n) ≤ ψ v) ∧ (θ (n + 1)).card = n + 1 ∧ IsKthLargest ψ (n + 1) (ψ (x n)) := by
  have hord := splitRun_order hψ ancClosed_empty hrun
  obtain ⟨hI, hcard, hmem⟩ := splitRun_inv ancClosed_empty hrun (n + 1) (Nat.le_refl _)
  have hstep := hrun.2 n (by omega)
  -- every leaf of `s_k` has priority at most `t`, so a node with `ψ > t` lies in no leaf: it is internal
  have hlow : ∀ v, ψ (x n) < ψ v → v ∈ θ (n + 1) := by
    intro v hv
    by_cases hvn : v ∈ θ (n + 1)
    · exact hvn
    · exfalso
      obtain ⟨j, -, hlf⟩ := exists_leafOf hI hvn
      have hw : truncate j v ∈ leavesOf (insert (x n) (θ n)) := by
        rw [← hstep.2]
        exact (mem_leavesOf hI).2 hlf
      have h1 := split_leaf_le hψ (splitRun_inv ancClosed_empty hrun n (by omega)).1 hstep.1 hw
      exact lt_irrefl _ (lt_of_lt_of_le hv (le_trans (prio_le_truncate hψ j v) h1))
  have hup : ∀ v ∈ θ (n + 1), ψ (x n) ≤ ψ v := by
    intro v hv
    rcases hmem v hv with h | ⟨i, hi, rfl⟩
    · first
      | exact absurd h (Finset.notMem_empty v)
      | (simp at h; done)
    · exact hord i n (by omega) (by omega)
  have hcard' : (θ (n + 1)).card = n + 1 := by
    first
    | (rw [hcard, Finset.card_empty, Nat.zero_add]; done)
    | (rw [hcard]; simp)
  have hxn : x n ∈ θ (n + 1) := by
    rw [hstep.2]
    first
    | exact Finset.mem_insert_self _ _
    | exact Finset.mem_insert.2 (Or.inl rfl)
  refine ⟨fun i j hij hjn => hord i j hij (by omega), hlow, hup, hcard',
    ⟨(θ (n + 1)).filter (fun v => ψ (x n) < ψ v), fun v => ?_, ?_⟩, θ (n + 1), Nat.le_of_eq hcard'.symm, hup⟩
  · rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hlow v h, h⟩⟩
  · first
    | (have hss : (θ (n + 1)).filter (fun v => ψ (x n) < ψ v) ⊂ θ (n + 1) := by
         refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
         have h' := hxn
         rw [← h, Finset.mem_filter] at h'
         exact lt_irrefl _ h'.2
       have := Finset.card_lt_card hss
       omega)
    | (have hss : (θ (n + 1)).filter (fun v => ψ (x n) < ψ v) ⊆ (θ (n + 1)).erase (x n) := by
         intro v hv
         rw [Finset.mem_filter] at hv
         refine Finset.mem_erase.2 ⟨fun h => ?_, hv.1⟩
         rw [h] at hv
         exact lt_irrefl _ hv.2
       have h1 := Finset.card_le_card hss
       have h2 := Finset.card_erase_of_mem hxn
       omega)

/-! ### (ii) Pruning -/

/-- Along a pruning run from an ancestor-closed `T` with `ψ` monotone on `T`: every state is ancestor-closed, lies in
`T` and loses one node per step; the pruned nodes are the `x i`; and every pruned node has priority at most every
node still internal (`Exact.back_inv`, for a priority monotone on `T`). -/
theorem pruneRun_inv {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : PruneRun ψ T k θ x) :
    ∀ j ≤ k, AncClosed (· ∈ θ j) ∧ θ j ⊆ T ∧ (θ j).card + j = T.card ∧
      (∀ i < j, x i ∈ T ∧ x i ∉ θ j) ∧ (∀ v ∈ T, v ∉ θ j → ∃ i < j, x i = v) ∧
      ∀ w ∈ T, w ∉ θ j → ∀ v ∈ θ j, ψ w ≤ ψ v := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [hrun.1]
    have hTT : T ⊆ T := by
      first
      | exact Finset.Subset.refl _
      | exact fun _ h => h
    exact ⟨hT, hTT, Nat.add_zero _, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun v hv hvT => absurd hv hvT, fun w hw hwT _ _ => absurd hw hwT⟩
  | succ j ih =>
    intro hj
    obtain ⟨hI, hsub, hcard, hpr, hgen, hord⟩ := ih (by omega)
    obtain ⟨⟨hu, hmin⟩, hθ⟩ := hrun.2 j (by omega)
    have he := Finset.card_erase_of_mem hu.1
    have hpos : 0 < (θ j).card := Finset.card_pos.2 ⟨_, hu.1⟩
    have hsub' : (θ j).erase (x j) ⊆ T := by
      first
      | exact (Finset.erase_subset _ _).trans hsub
      | exact fun v hv => hsub (Finset.mem_of_mem_erase hv)
    rw [hθ]
    refine ⟨ancClosed_erase_cherry hI hu, hsub', ?_, ?_, ?_, ?_⟩
    · first
      | omega
      | (rw [he]
         all_goals omega)
    · intro i hi
      by_cases hij : i < j
      · exact ⟨(hpr i hij).1, fun h => (hpr i hij).2 (Finset.mem_of_mem_erase h)⟩
      · have hij' : i = j := by omega
        rw [hij']
        exact ⟨hsub hu.1, fun h => (Finset.mem_erase.1 h).1 rfl⟩
    · intro v hv hvθ
      by_cases hvx : v = x j
      · exact ⟨j, by omega, hvx.symm⟩
      · obtain ⟨i, hi, hiv⟩ := hgen v hv (fun h => hvθ (Finset.mem_erase.2 ⟨hvx, h⟩))
        exact ⟨i, by omega, hiv⟩
    · intro w hw hwθ v hv
      rw [Finset.mem_erase] at hv
      by_cases hwx : w = x j
      · -- the node just pruned is no heavier than any node still internal: a cherry lies below it
        rw [hwx]
        obtain ⟨y, hy, hvy⟩ := exists_cherry_below hv.2
        exact le_trans (hmin y hy) (hψ v (hsub hv.2) y (hsub hy.1) hvy)
      · exact hord w hw (fun h => hwθ (Finset.mem_erase.2 ⟨hwx, h⟩)) v hv.2

/-- **Prop-PQThreshold (ii), the order.** The priorities of the pruned cherries do not decrease. -/
theorem pruneRun_order {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : PruneRun ψ T k θ x) :
    ∀ i j, i ≤ j → j < k → ψ (x i) ≤ ψ (x j) := by
  intro i j hij hjk
  rcases Nat.lt_or_ge i j with hlt | hge
  · obtain ⟨-, -, -, hpr, -, hord⟩ := pruneRun_inv hT hψ hrun j (by omega)
    exact hord (x i) (hpr i hlt).1 (hpr i hlt).2 (x j) (hrun.2 j hjk).1.1.1
  · obtain rfl : i = j := by omega
    exact le_refl _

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
  obtain ⟨hI, hsub, hcard, hpr, hgen, hord⟩ := pruneRun_inv hT hψ hrun (n + 1) (Nat.le_refl _)
  have horder := pruneRun_order hT hψ hrun
  have hxn : x n ∈ T \ θ (n + 1) := Finset.mem_sdiff.2 (hpr n (by omega))
  have hlow : ∀ v ∈ T, ψ v < ψ (x n) → v ∈ T \ θ (n + 1) := by
    intro v hv hlt
    refine Finset.mem_sdiff.2 ⟨hv, fun hvθ => ?_⟩
    have hle := hord (x n) (hpr n (by omega)).1 (hpr n (by omega)).2 v hvθ
    first
    | exact absurd hle (not_le.2 hlt)
    | exact lt_irrefl _ (lt_of_lt_of_le hlt hle)
  have hup : ∀ v ∈ T \ θ (n + 1), ψ v ≤ ψ (x n) := by
    intro v hv
    obtain ⟨hvT, hvθ⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨i, hi, rfl⟩ := hgen v hvT hvθ
    exact horder i n (by omega) (by omega)
  have hcardP : (T \ θ (n + 1)).card = n + 1 := by
    first
    | (have := Finset.card_sdiff_add_card_eq_card hsub
       omega)
    | (have h1 := Finset.card_sdiff_add_card_inter T (θ (n + 1))
       have h2 : T ∩ θ (n + 1) = θ (n + 1) := by
         ext v
         rw [Finset.mem_inter]
         exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
       rw [h2] at h1
       omega)
  refine ⟨fun i j hij hjn => horder i j hij (by omega), hlow, hup, hcardP, ⟨?_, ?_⟩, ?_⟩
  · have hss : (T.filter fun v => ψ v < ψ (x n)) ⊆ (T \ θ (n + 1)).erase (x n) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      refine Finset.mem_erase.2 ⟨fun h => ?_, hlow v hv.1 hv.2⟩
      rw [h] at hv
      exact lt_irrefl _ hv.2
    have h1 : (T.filter fun v => ψ v < ψ (x n)).card ≤ ((T \ θ (n + 1)).erase (x n)).card :=
      Finset.card_le_card hss
    have h2 := Finset.card_erase_of_mem hxn
    have h3 : (T.filter fun v => ψ v < ψ (x n)).card < n + 1 := by omega
    exact h3
  · have hss : T \ θ (n + 1) ⊆ T.filter fun v => ψ v ≤ ψ (x n) := by
      intro v hv
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hup v hv⟩
    exact Nat.le_trans (Nat.le_of_eq hcardP.symm) (Finset.card_le_card hss)
  · intro p hp v hv hpv
    refine Finset.mem_sdiff.2 ⟨hv, fun hvθ => ?_⟩
    have h := hI p.length v hvθ
    change truncate p.length v ∈ θ (n + 1) at h
    rw [hpv.2] at h
    exact (Finset.mem_sdiff.1 hp).2 h

/-! ### (iv) The possible pruned sets -/

/-- **Every admissible set is a pruned set** (the converse half of (iv)). Let `ψ` be monotone on `S`, and let `P ⊆ S`
contain every node of `S` below each of its elements, with `{u ∈ S : ψ u < t} ⊆ P ⊆ {ψ ≤ t}`. Prune, at each step, a
cherry lying at or below a node of `P` of least `ψ`: it lies in `P`, has that least value, and is a cherry of
smallest `ψ`. The run has `|P|` steps and ends at `S \ P`. -/
theorem prune_reach (t : α) :
    ∀ (m : ℕ) (S P : Finset Label), P.card = m → P ⊆ S → PrioMonoOn S ψ →
      (∀ p ∈ P, ∀ v ∈ S, AncOrSelf p v → v ∈ P) → (∀ v ∈ S, ψ v < t → v ∈ P) → (∀ v ∈ P, ψ v ≤ t) →
      ∃ θ x, PruneRun ψ S m θ x ∧ θ m = S \ P
  | 0, S, P, hm, _, _, _, _, _ => by
    refine ⟨fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, ?_⟩
    show S = S \ P
    first
    | (rw [Finset.card_eq_zero.1 hm, Finset.sdiff_empty]; done)
    | (rw [Finset.card_eq_zero.1 hm]; simp)
  | m + 1, S, P, hm, hPS, hψ, hcl, hlow, hup => by
    obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
    obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image P ψ ⟨p0, hp0⟩
    obtain ⟨y, hy, hpy⟩ := exists_cherry_below (hPS hp)
    have hyP : y ∈ P := hcl p hp y hy.1 hpy
    have hyp : ψ y = ψ p := le_antisymm (hψ p (hPS hp) y hy.1 hpy) (hpmin y hyP)
    have hstep : IsMinCherry ψ S y := by
      refine ⟨hy, fun v hv => ?_⟩
      rcases pqThreshold_le_or_lt_aux (ψ y) (ψ v) with hle | hlt
      · exact hle
      · have h1 := hpmin v (hlow v hv.1 (lt_of_lt_of_le hlt (hup y hyP)))
        rw [← hyp] at h1
        exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
    have hcard : (P.erase y).card = m := by
      have := Finset.card_erase_of_mem hyP
      omega
    obtain ⟨θ, x, ⟨h0, hrun⟩, hend⟩ := prune_reach t m (S.erase y) (P.erase y) hcard
      (fun v hv => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hv).1, hPS (Finset.mem_of_mem_erase hv)⟩)
      (fun u hu v hv => hψ u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      (fun q hq v hv hqv => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hv).1,
        hcl q (Finset.mem_of_mem_erase hq) v (Finset.mem_of_mem_erase hv) hqv⟩)
      (fun v hv hlt => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hv).1, hlow v (Finset.mem_of_mem_erase hv) hlt⟩)
      (fun v hv => hup v (Finset.mem_of_mem_erase hv))
    refine ⟨(fun i => match i with
      | 0 => S
      | r + 1 => θ r), (fun i => match i with
      | 0 => y
      | r + 1 => x r), ⟨rfl, fun i hi => ?_⟩, ?_⟩
    · cases i with
      | zero =>
        show IsMinCherry ψ S y ∧ θ 0 = S.erase y
        exact ⟨hstep, h0⟩
      | succ r =>
        show IsMinCherry ψ (θ r) (x r) ∧ θ (r + 1) = (θ r).erase (x r)
        exact hrun r (by omega)
    · show θ m = S \ P
      rw [hend]
      ext v
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hvy, hvS⟩, hvP⟩
        exact ⟨hvS, fun h => hvP ⟨hvy, h⟩⟩
      · rintro ⟨hvS, hvP⟩
        exact ⟨⟨fun hvy => hvP (by rw [hvy]; exact hyP), hvS⟩, fun h => hvP h.2⟩

/-- **Prop-PQThreshold (iv).** Let `T = I(s)` be the internal-node set of a paving, `ψ` monotone on `T`, and `t` the
`k`-th smallest value of `ψ` on `T`. The pruned sets of the runs of `k` prunes, each a cherry of smallest `ψ` (every
such cherry may be drawn), are exactly the sets `P ⊆ T` of `k` nodes with `{u ∈ T : ψ u < t} ⊆ P ⊆ {u ∈ T : ψ u ≤ t}`
that contain every node of `T` below each of their elements. -/
theorem prop_pqThreshold_iv {T : Finset Label} (hT : AncClosed (· ∈ T)) (hψ : PrioMonoOn T ψ) {k : ℕ} {t : α}
    (ht : IsKthSmallestOn T ψ k t) (P : Finset Label) :
    (∃ θ x, PruneRun ψ T k θ x ∧ T \ θ k = P) ↔
      P ⊆ T ∧ P.card = k ∧ (∀ v ∈ T, ψ v < t → v ∈ P) ∧ (∀ v ∈ P, ψ v ≤ t) ∧
        ∀ p ∈ P, ∀ v ∈ T, AncOrSelf p v → v ∈ P := by
  constructor
  · rintro ⟨θ, x, hrun, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := ht.1; omega⟩
    obtain ⟨-, hlow, hup, hcard, hkth, hcl⟩ := prop_pqThreshold_ii hT hψ hrun
    have htn : ψ (x n) = t := isKthSmallestOn_unique hkth ht
    rw [htn] at hlow hup
    exact ⟨fun v hv => (Finset.mem_sdiff.1 hv).1, hcard, hlow, hup, hcl⟩
  · rintro ⟨hPT, hcard, hlow, hup, hcl⟩
    subst hcard
    obtain ⟨θ, x, hrun, hend⟩ := prune_reach t P.card T P rfl hPT hψ hcl hlow hup
    refine ⟨θ, x, hrun, ?_⟩
    rw [hend]
    first
    | (rw [Finset.sdiff_sdiff_eq_self hPT]; done)
    | (ext v
       rw [Finset.mem_sdiff, Finset.mem_sdiff]
       constructor
       · rintro ⟨hvT, hv⟩
         by_cases hvP : v ∈ P
         · exact hvP
         · exact (hv ⟨hvT, hvP⟩).elim
       · intro hvP
         exact ⟨hPT hvP, fun h => h.2 hvP⟩)

/-! ### (iii) and Lem-PruneTies: the ties, combinatorially -/

/-- **Every admissible tree is reached by splitting** (the construction behind (iii)). Let `ψ` be monotone, `I` an
ancestor-closed set holding every node with `ψ > t` and only nodes with `ψ ≥ t`, and `S ⊆ I` ancestor-closed. Split,
at each step, the shallowest ancestor outside the current tree of a node of `I` of largest `ψ` not yet split: it lies
in `I`, has that largest value, and is a leaf of largest `ψ`. The run has `|I| - |S|` steps and ends at `I`. -/
theorem split_reach (hψ : PrioMono ψ) (t : α) {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hgt : ∀ v, t < ψ v → v ∈ I) (hge : ∀ v ∈ I, t ≤ ψ v) :
    ∀ (m : ℕ) (S : Finset Label), S.card + m = I.card → S ⊆ I → AncClosed (· ∈ S) →
      ∃ θ x, SplitRun ψ S m θ x ∧ θ m = I
  | 0, S, hm, hSI, _ => ⟨fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      (Finset.eq_of_subset_of_card_le hSI (by omega) : S = I)⟩
  | m + 1, S, hm, hSI, hS => by
    have hex : ∃ v0, v0 ∈ I ∧ v0 ∉ S := by
      first
      | exact Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < I.card)
      | (obtain ⟨v0, hv0I, hv0S⟩ := Finset.exists_of_ssubset
           (Finset.ssubset_iff_subset_ne.2 ⟨hSI, fun h => by rw [h] at hm; omega⟩)
         exact ⟨v0, hv0I, hv0S⟩)
    obtain ⟨v0, hv0I, hv0S⟩ := hex
    obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (I \ S) ψ ⟨v0, Finset.mem_sdiff.2 ⟨hv0I, hv0S⟩⟩
    obtain ⟨hvI, hvS⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨j, -, hlf⟩ := exists_leafOf hS hvS
    have haI : truncate j v ∈ I := hI j v hvI
    have hav : ψ v ≤ ψ (truncate j v) := prio_le_truncate hψ j v
    have hmax : IsMaxLeaf ψ S (truncate j v) := by
      refine ⟨(mem_leavesOf hS).2 hlf, fun w hw => ?_⟩
      rcases pqThreshold_le_or_lt_aux (ψ w) (ψ (truncate j v)) with hle | hlt
      · exact hle
      · have hwI : w ∈ I := hgt w (lt_of_le_of_lt (hge _ haI) hlt)
        have hwS : w ∉ S := ((mem_leavesOf hS).1 hw).1
        exact absurd (lt_of_lt_of_le hlt (le_trans (hvmax w (Finset.mem_sdiff.2 ⟨hwI, hwS⟩)) hav))
          (lt_irrefl _)
    have hnot : truncate j v ∉ S := hlf.1
    have hins : insert (truncate j v) S ⊆ I := by
      first
      | exact Finset.insert_subset_iff.2 ⟨haI, hSI⟩
      | (intro w hw
         rcases Finset.mem_insert.1 hw with h | h
         · rw [h]
           exact haI
         · exact hSI h)
    obtain ⟨θ, x, ⟨h0, hrun⟩, hend⟩ := split_reach hψ t hI hgt hge m (insert (truncate j v) S)
      (by rw [Finset.card_insert_of_notMem hnot]; omega) hins (ancClosed_insert_leaf hS hmax.1)
    refine ⟨(fun i => match i with
      | 0 => S
      | r + 1 => θ r), (fun i => match i with
      | 0 => truncate j v
      | r + 1 => x r), ⟨rfl, fun i hi => ?_⟩, hend⟩
    cases i with
    | zero =>
      show IsMaxLeaf ψ S (truncate j v) ∧ θ 0 = insert (truncate j v) S
      exact ⟨hmax, h0⟩
    | succ r =>
      show IsMaxLeaf ψ (θ r) (x r) ∧ θ (r + 1) = insert (x r) (θ r)
      exact hrun r (by omega)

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
  obtain ⟨-, hlow, hup, hcard, ⟨A, hA, hAk⟩, -⟩ := prop_pqThreshold_i hψ.1 hrun
  -- two nested nodes of value `t > 0` are equal: below one, the child on the path has value `< t`
  have hdisj : ∀ v w, ψ v = ψ (x n) → ψ w = ψ (x n) → AncOrSelf v w → v = w := by
    intro v w hv hw hvw
    by_cases hne : v = w
    · exact hne
    · exfalso
      have hlt : v.length < w.length := by
        rcases Nat.lt_or_ge v.length w.length with h | h
        · exact h
        · exact absurd (eq_of_ancOrSelf_of_length_le hvw h) hne
      obtain ⟨b, hb⟩ := truncate_succ_of_lt hlt
      rw [hvw.2] at hb
      have h1 := prio_le_truncate hψ.1 (v.length + 1) w
      rw [hb] at h1
      have h0 : 0 < ψ v := by
        rw [hv]
        exact ht
      have h3 := lt_of_le_of_lt h1 (hψ.2 b v h0)
      rw [hv, hw] at h3
      exact lt_irrefl _ h3
  -- the parent of a node of value `t > 0` has value `> t`
  have hpar : ∀ v, ψ v = ψ (x n) → v = [] ∨ ψ (x n) < ψ (parent v) := by
    intro v hv
    cases v with
    | nil => exact Or.inl rfl
    | cons b w =>
      refine Or.inr ?_
      have h0 : 0 < ψ (b :: w) := by
        rw [hv]
        exact ht
      have h := hψ.2 b w (lt_of_lt_of_le h0 (hψ.1 b w))
      rw [hv] at h
      exact h
  refine ⟨hdisj, A, hA, fun v hv => (hpar v hv).imp id (fun h => (hA _).2 h), ?_, fun X hX hXc => ?_⟩
  · -- `I(s_k)` is `A` together with its nodes of value `t`
    have heq : θ (n + 1) = A ∪ (θ (n + 1)).filter (fun v => ψ v = ψ (x n)) := by
      ext v
      rw [Finset.mem_union, Finset.mem_filter, hA]
      constructor
      · intro hv
        rcases pqThreshold_lt_or_eq_aux (hup v hv) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hv, h.symm⟩
      · rintro (h | h)
        · exact hlow v h
        · exact h.1
    have hd : Disjoint A ((θ (n + 1)).filter (fun v => ψ v = ψ (x n))) := by
      rw [Finset.disjoint_left]
      intro v hvA hvX
      have h1 := (hA v).1 hvA
      rw [(Finset.mem_filter.1 hvX).2] at h1
      exact lt_irrefl _ h1
    have hc := pqThreshold_card_union_aux hd
    rw [← heq, hcard] at hc
    exact ⟨(θ (n + 1)).filter (fun v => ψ v = ψ (x n)), fun v hv => (Finset.mem_filter.1 hv).2, by omega, heq⟩
  · -- every subset of the ties of the right size occurs: `A ∪ X` is a tree between `{ψ > t}` and `{ψ ≥ t}`
    have hAX : AncClosed (· ∈ A ∪ X) := by
      intro j v hv
      change v ∈ A ∪ X at hv
      show truncate j v ∈ A ∪ X
      rw [Finset.mem_union] at hv ⊢
      rcases hv with hvA | hvX
      · exact Or.inl ((hA _).2 (lt_of_lt_of_le ((hA v).1 hvA) (prio_le_truncate hψ.1 j v)))
      · by_cases hj : v.length ≤ j
        · rw [truncate_of_le hj]
          exact Or.inr hvX
        · rcases hpar v (hX v hvX) with h0 | hp
          · rw [h0] at hj
            first
            | (simp at hj; done)
            | exact absurd (Nat.zero_le j) hj
          · have hmin : min j (v.length - 1) = j := by omega
            have e : truncate j (parent v) = truncate j v := by
              first
              | rw [parent_eq_truncate, truncate_truncate, hmin]
              | (have hpv : parent v = truncate (v.length - 1) v := by
                   have e' := parent_truncate (k := v.length) (l := v) (by omega) (Nat.le_refl _)
                   rwa [truncate_of_le (p := v) (Nat.le_refl _)] at e'
                 rw [hpv, truncate_truncate, hmin])
            have h1 := prio_le_truncate hψ.1 j (parent v)
            rw [e] at h1
            exact Or.inl ((hA _).2 (lt_of_lt_of_le hp h1))
    have hd : Disjoint A X := by
      rw [Finset.disjoint_left]
      intro v hvA hvX
      have h1 := (hA v).1 hvA
      rw [hX v hvX] at h1
      exact lt_irrefl _ h1
    have hcardAX : (A ∪ X).card = n + 1 := by
      have h1 := pqThreshold_card_union_aux hd
      omega
    have hE : (∅ : Finset Label) ⊆ A ∪ X := by
      first
      | exact Finset.empty_subset _
      | (intro w hw
         simp at hw)
    have hE' : (∅ : Finset Label).card + (n + 1) = (A ∪ X).card := by
      first
      | (rw [Finset.card_empty, Nat.zero_add, hcardAX]; done)
      | (rw [hcardAX]; simp)
    exact split_reach hψ.1 (ψ (x n)) hAX (fun v hv => Finset.mem_union.2 (Or.inl ((hA v).2 hv)))
      (fun v hv => (Finset.mem_union.1 hv).elim (fun h => le_of_lt ((hA v).1 h))
        (fun h => le_of_eq (hX v h).symm))
      (n + 1) ∅ hE' hE ancClosed_empty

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
  have hmono : PrioMonoOn T ψ := by
    intro u hu v hv huv
    by_cases h : u = v
    · subst h
      exact le_refl _
    · exact le_of_lt (hψ u hu v hv huv h)
  obtain ⟨hord, hlow, hup, hcard, -, -⟩ := prop_pqThreshold_ii hT hmono hrun
  refine ⟨?_, ?_, fun i j hij hjn hi => ?_, fun j hj hjt v => ?_⟩
  · intro v hv w hw hvw
    rw [Finset.mem_filter] at hv hw
    by_cases hne : v = w
    · exact hne
    · exfalso
      have h := hψ v hv.1 w hw.1 hvw hne
      rw [hv.2, hw.2] at h
      exact lt_irrefl _ h
  · -- the pruned set is `{ψ < t}` together with its nodes of value `t`
    have heq : T \ θ (n + 1) = (T.filter fun v => ψ v < ψ (x n)) ∪
        (T \ θ (n + 1)).filter (fun v => ψ v = ψ (x n)) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        rcases pqThreshold_lt_or_eq_aux (hup v hv) with h | h
        · exact Or.inl ⟨(Finset.mem_sdiff.1 hv).1, h⟩
        · exact Or.inr ⟨hv, h⟩
      · rintro (h | h)
        · exact hlow v h.1 h.2
        · exact h.1
    have hd : Disjoint (T.filter fun v => ψ v < ψ (x n)) ((T \ θ (n + 1)).filter (fun v => ψ v = ψ (x n))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.1 hv1).2
      rw [(Finset.mem_filter.1 hv2).2] at h1
      exact lt_irrefl _ h1
    have hc := pqThreshold_card_union_aux hd
    rw [← heq, hcard] at hc
    refine ⟨(T \ θ (n + 1)).filter (fun v => ψ v = ψ (x n)), fun v hv => ?_, by omega, heq⟩
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨(Finset.mem_sdiff.1 hv.1).1, hv.2⟩
  · -- the prunes of value `t` are the last ones
    refine le_antisymm (hord j n hjn (Nat.le_refl n)) ?_
    rw [← hi]
    exact hord i j hij hjn
  · -- from a prune of value `t` on, the least cherries are the unpruned nodes of value `t`
    obtain ⟨-, hsub, -, -, -, -⟩ := pruneRun_inv hT hmono hrun j (by omega)
    obtain ⟨hxj, -⟩ := hrun.2 j (by omega)
    have hge : ∀ y ∈ θ j, ψ (x n) ≤ ψ y := by
      intro y hy
      rcases pqThreshold_le_or_lt_aux (ψ (x n)) (ψ y) with hle | hlt
      · exact hle
      · obtain ⟨c, hc, hyc⟩ := exists_cherry_below hy
        have h1 := hxj.2 c hc
        rw [hjt] at h1
        exact absurd (lt_of_le_of_lt (le_trans h1 (hmono y (hsub hy) c (hsub hc.1) hyc)) hlt) (lt_irrefl _)
    constructor
    · intro hv
      refine ⟨hv.1.1, le_antisymm ?_ (hge v hv.1.1)⟩
      rw [← hjt]
      exact hv.2 (x j) hxj.1
    · rintro ⟨hv, hvt⟩
      have hchild : ∀ b : Bool, (b :: v) ∉ θ j := by
        intro b hb
        have hne : v ≠ b :: v := by
          intro h
          have hl := congrArg List.length h
          first
          | (simp at hl; done)
          | (have hl' : v.length = v.length + 1 := hl
             omega)
        have h := hψ v (hsub hv) (b :: v) (hsub hb) (ancOrSelf_child b v) hne
        rw [hvt] at h
        exact lt_irrefl _ (lt_of_le_of_lt (hge _ hb) h)
      refine ⟨⟨hv, hchild false, hchild true⟩, fun c hc => ?_⟩
      rw [hvt]
      exact hge c hc.1

end ProveDog.DecisionTheory.L1MDE.PQThreshold

#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prio_append_le
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prio_le_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.isKthLargest_lt_false
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.isKthLargest_unique
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.isKthSmallestOn_lt_false
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.isKthSmallestOn_unique
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.split_leaf_le
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.splitRun_inv
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.splitRun_order
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prop_pqThreshold_i
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.pruneRun_inv
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.pruneRun_order
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prop_pqThreshold_ii
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prune_reach
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prop_pqThreshold_iv
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.split_reach
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.prop_pqThreshold_iii
#print axioms ProveDog.DecisionTheory.L1MDE.PQThreshold.lem_pruneTies
