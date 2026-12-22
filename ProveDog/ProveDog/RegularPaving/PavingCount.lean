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
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Tree.Basic

/-!
# Counting regular pavings: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.PavingCount. Of the three layers (definitions, statements,
proofs), this is the proof layer. The definitions `sub` and `toTree`, with the three theorems they need
(`append_singleton_inj`, `mem_sub`, `card_sub_lt`), live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.PavingCount`, and are used from there, never declared again; each theorem below is
stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.RegularPaving.PavingCount`, which this module never imports. It imports the Defs layers of
PavingCount, ThresholdPaving and Labels, the proof module of ThresholdPaving (for its frozen theorem `root_mem`, cited,
never re-proved; Labels' proof module comes through it), and the Statements' five Mathlib files.

A regular paving is its ancestor-closed finite set `I` of internal nodes (`AncClosed`). `toTree` sends `I` to a Mathlib
`BinaryTree Unit`, keeps the number of internal nodes (`numNodes_toTree`) and is injective on ancestor-closed sets
(`toTree_injective`); so a finite family of distinct pavings with `k` internal nodes has at most `catalan k` members
(`card_family_le_catalan`, through Mathlib's `BinaryTree.treesOfNumNodesEq_card_eq_catalan`), and
`catalan k ≤ 4 ^ k` (`catalan_le_four_pow`): `card_family_le_four_pow`. What is counted is the SHAPE of the tree; a
shape is a paving only because the bisection rule and the root box are fixed.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/PavingCount.lean`
(namespace `IasCert.L1MDE.PavingCount`). The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels` and
`IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.ThresholdPaving`. Every hypothesis is the statement's own. Where a proof differs from the
source's:
- `append_singleton_inj`, `sub`, `mem_sub`, `card_sub_lt` and `toTree` are not here: they are the Defs layer's.
- Three private helpers: `pavingCount_drop_append_aux` (core's `List.drop_append_of_le_length`, proved by recursion; the
  second alternative of `truncate_append_singleton`); `pavingCount_card_insert_aux` (`Finset.card_insert_of_notMem`,
  then its older name, then `simp`) and `pavingCount_card_union_aux` (`Finset.card_union_of_disjoint`, then
  `Finset.card_union_eq_card_add_card`, then `Finset.card_union_add_card_inter`, as PQThreshold's union helper), both
  for `card_decomp`'s closing rewrite.
- Tactics outside the imports are replaced: Mathlib's `conv_lhs => rw [toTree]` (`toTree_of_mem`, `toTree_of_not_mem`)
  by `rw [toTree]`, which rewrites every instance of the pattern as fixed at its first match, here only the left
  side's `toTree I`; `conv_lhs => rw [hI]`
  (`card_decomp`) by the rewrite at `congrArg Finset.card hI`; `right` (`card_decomp`) by `refine Or.inr ?_`;
  `by_contra` (`numNodes_toTree`, `toTree_injective`) by case splits on `Nat.eq_zero_or_pos` / `by_cases`.
- `le_trans` (`card_family_le_four_pow`) becomes `Nat.le_trans`.
- Where the source left a `by omega` argument for a later rewrite to fix, the implicit is named and the argument typed:
  `truncate_append_singleton (k := k + 1) (show 1 ≤ k + 1 by omega)` (`ancClosed_sub`).
- `#print axioms` stands after `end`, fully qualified, one per Statements theorem.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `exists_append_singleton` (`simpa` against `List.reverse_eq_nil_iff`; `rfl` against `h`; `List.reverse_cons` against
  `simp`); `toTree_of_mem` and `toTree_of_not_mem` (`simp [h]` against the source's `dif_pos` / `dif_neg`, kept second
  as deprecated); `truncate_append_singleton` (`List.drop_append_of_le_length` against the helper);
  `ancClosed_sub` (`Nat.add_sub_cancel` against a typed `omega` equation); `card_decomp` (`simp` against direct proofs
  of `hnot` and `hdisj`); `numNodes_toTree` (`simp only [BinaryTree.numNodes]` against a `show`; `simp` against `rw`
  with `all_goals rfl`); `toTree_injective` (`BinaryTree.node.inj` against `injection`; `simp only [esub]` against a
  direct two-way proof); `catalan_le_four_pow` (`succ_mul_catalan_eq_centralBinom` against
  `catalan_eq_centralBinom_div` with `Nat.div_le_self`). The helpers carry their own: `pavingCount_drop_append_aux`
  (`rfl` against `simp`; `Nat.not_succ_le_zero` and `Nat.le_of_succ_le_succ` against `omega` after
  `simp only [List.length_nil]` / `[List.length_cons]`; the recursive call by `exact` against `simp only` with
  `List.cons_append`, `List.drop_succ_cons`), and the two card helpers as listed above.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.PavingCount

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

/-! ### Helpers (private to this proof module) -/

/-- Dropping at most `l₁.length` turns of `l₁ ++ l₂` drops them from `l₁` (core's `List.drop_append_of_le_length`,
proved by recursion). -/
private theorem pavingCount_drop_append_aux (l₂ : Label) :
    ∀ (n : ℕ) (l₁ : Label), n ≤ l₁.length → (l₁ ++ l₂).drop n = l₁.drop n ++ l₂
  | 0, _, _ => by
    first
    | rfl
    | simp
  | n + 1, [], h => by
    first
    | exact (Nat.not_succ_le_zero n h).elim
    | (simp only [List.length_nil] at h
       all_goals omega)
  | n + 1, _ :: l₁, h => by
    have h' : n ≤ l₁.length := by
      first
      | exact Nat.le_of_succ_le_succ h
      | (simp only [List.length_cons] at h
         omega)
    have ih := pavingCount_drop_append_aux l₂ n l₁ h'
    first
    | exact ih
    | (simp only [List.cons_append, List.drop_succ_cons]
       exact ih)

/-- Inserting a new label adds one to the size. -/
private theorem pavingCount_card_insert_aux {a : Label} {s : Finset Label} (h : a ∉ s) :
    (insert a s).card = s.card + 1 := by
  first
  | exact Finset.card_insert_of_notMem h
  | exact Finset.card_insert_of_not_mem h
  | simp [h]

/-- Two disjoint finite sets of labels: their union has the sum of their sizes. -/
private theorem pavingCount_card_union_aux {s t : Finset Label} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  first
  | exact Finset.card_union_of_disjoint h
  | exact Finset.card_union_eq_card_add_card.2 h
  | (have h1 := Finset.card_union_add_card_inter s t
     have h2 : s ∩ t = ∅ := Finset.disjoint_iff_inter_eq_empty.1 h
     rw [h2, Finset.card_empty] at h1
     omega)

/-! ### The tree of a paving -/

/-- Every node below the root is a node `w` followed by a last (root-end) turn `b`. -/
theorem exists_append_singleton (v : Label) (hv : v ≠ []) : ∃ w b, v = w ++ [b] := by
  obtain ⟨b, r, hr⟩ : ∃ b r, v.reverse = b :: r := by
    cases h : v.reverse with
    | nil =>
      have h0 : v = [] := by
        first
        | simpa using h
        | exact List.reverse_eq_nil_iff.mp h
      exact absurd h0 hv
    | cons b r =>
      first
      | exact ⟨b, r, rfl⟩
      | exact ⟨b, r, h⟩
  refine ⟨r.reverse, b, ?_⟩
  first
  | (rw [← List.reverse_reverse v, hr, List.reverse_cons]; done)
  | (rw [← List.reverse_reverse v, hr]; simp)

/-- If the root `[]` is in `I`, then `toTree I` is a node with children `toTree (sub false I)` and
`toTree (sub true I)`. -/
theorem toTree_of_mem {I : Finset Label} (h : [] ∈ I) :
    toTree I = BinaryTree.node () (toTree (sub false I)) (toTree (sub true I)) := by
  rw [toTree]
  first
  | (simp [h]; done)
  | rw [dif_pos h]

/-- If the root `[]` is not in `I`, then `toTree I` is the empty tree `BinaryTree.nil`. -/
theorem toTree_of_not_mem {I : Finset Label} (h : [] ∉ I) : toTree I = BinaryTree.nil := by
  rw [toTree]
  first
  | (simp [h]; done)
  | rw [dif_neg h]

/-- Truncating the path `w ++ [b]` to depth `k >= 1` truncates `w` to depth `k - 1` and keeps the root turn. -/
theorem truncate_append_singleton {k : ℕ} (hk : 1 ≤ k) (w : Label) (b : Bool) :
    truncate k (w ++ [b]) = truncate (k - 1) w ++ [b] := by
  unfold truncate
  rw [List.length_append, List.length_singleton, show w.length + 1 - k = w.length - (k - 1) by omega]
  first
  | exact List.drop_append_of_le_length (by omega)
  | exact pavingCount_drop_append_aux [b] _ w (by omega)

/-- If `I` is ancestor-closed, so is the re-rooted subtree `sub b I`, for each turn `b`. -/
theorem ancClosed_sub {I : Finset Label} (hI : AncClosed (· ∈ I)) (b : Bool) : AncClosed (· ∈ sub b I) := by
  intro k w hw
  change w ∈ sub b I at hw
  show truncate k w ∈ sub b I
  rw [mem_sub] at hw ⊢
  have h := hI (k + 1) (w ++ [b]) hw
  change truncate (k + 1) (w ++ [b]) ∈ I at h
  first
  | rwa [truncate_append_singleton (k := k + 1) (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel] at h
  | (rw [truncate_append_singleton (k := k + 1) (show 1 ≤ k + 1 by omega), show k + 1 - 1 = k by omega] at h
     exact h)

/-- A paving with internal root is its root plus its two re-rooted subtrees. -/
theorem mem_iff_decomp {I : Finset Label} (h : [] ∈ I) {v : Label} :
    v ∈ I ↔ v = [] ∨ ∃ b w, v = w ++ [b] ∧ w ∈ sub b I := by
  constructor
  · intro hv
    by_cases hv0 : v = []
    · exact Or.inl hv0
    · obtain ⟨w, b, rfl⟩ := exists_append_singleton v hv0
      exact Or.inr ⟨b, w, rfl, mem_sub.2 hv⟩
  · rintro (rfl | ⟨b, w, rfl, hw⟩)
    · exact h
    · exact mem_sub.1 hw

/-- If the root `[]` is in `I`, then `I` has one element more than its two re-rooted subtrees together:
`I.card = (sub false I).card + (sub true I).card + 1`. -/
theorem card_decomp {I : Finset Label} (h : [] ∈ I) :
    I.card = (sub false I).card + (sub true I).card + 1 := by
  have hI : I = insert [] ((sub false I).image (fun w => w ++ [false]) ∪
      (sub true I).image (fun w => w ++ [true])) := by
    ext v
    rw [mem_iff_decomp h, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (h0 | ⟨b, w, rfl, hw⟩)
      · exact Or.inl h0
      · refine Or.inr ?_
        cases b
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩
    · rintro (h0 | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨false, w, rfl, hw⟩
      · exact Or.inr ⟨true, w, rfl, hw⟩
  have hnot : [] ∉ ((sub false I).image (fun w => w ++ [false]) ∪
      (sub true I).image (fun w => w ++ [true])) := by
    first
    | (simp; done)
    | (intro hm
       rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hm
       rcases hm with ⟨w, _, hw⟩ | ⟨w, _, hw⟩
       · have hl := congrArg List.length hw
         simp only [List.length_append, List.length_cons, List.length_nil] at hl
         all_goals omega
       · have hl := congrArg List.length hw
         simp only [List.length_append, List.length_cons, List.length_nil] at hl
         all_goals omega)
  have hdisj : Disjoint ((sub false I).image (fun w => w ++ [false]))
      ((sub true I).image (fun w => w ++ [true])) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨w1, _, rfl⟩ := h1
    obtain ⟨w2, _, h⟩ := h2
    have hr := congrArg List.reverse h
    first
    | (simp at hr; done)
    | (rw [List.reverse_append, List.reverse_append] at hr
       exact Bool.noConfusion (List.cons.inj hr).1)
  have hc := congrArg Finset.card hI
  rw [pavingCount_card_insert_aux hnot, pavingCount_card_union_aux hdisj,
    Finset.card_image_of_injective _ (append_singleton_inj false),
    Finset.card_image_of_injective _ (append_singleton_inj true)] at hc
  exact hc

/-! ### `toTree` keeps the size and is injective -/

/-- `toTree` keeps the number of internal nodes. -/
theorem numNodes_toTree (I : Finset Label) (hI : AncClosed (· ∈ I)) : (toTree I).numNodes = I.card := by
  by_cases h0 : [] ∈ I
  · rw [toTree_of_mem h0]
    first
    | simp only [BinaryTree.numNodes]
    | show (toTree (sub false I)).numNodes + (toTree (sub true I)).numNodes + 1 = I.card
    rw [numNodes_toTree (sub false I) (ancClosed_sub hI false),
      numNodes_toTree (sub true I) (ancClosed_sub hI true), card_decomp h0]
  · have hc : I.card = 0 := by
      rcases Nat.eq_zero_or_pos I.card with hc | hpos
      · exact hc
      · obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
        exact absurd (root_mem hI hu) h0
    first
    | (simp [toTree_of_not_mem h0, hc]; done)
    | (rw [toTree_of_not_mem h0, hc]
       all_goals rfl)
termination_by I.card
decreasing_by
  all_goals exact card_sub_lt (by assumption)

/-- `toTree` is injective on pavings (ancestor-closed sets). -/
theorem toTree_injective (I J : Finset Label) (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J))
    (h : toTree I = toTree J) : I = J := by
  by_cases h0 : [] ∈ I
  · have hJ0 : [] ∈ J := by
      by_cases hJ0 : [] ∈ J
      · exact hJ0
      · rw [toTree_of_mem h0, toTree_of_not_mem hJ0] at h
        cases h
    rw [toTree_of_mem h0, toTree_of_mem hJ0] at h
    first
    | obtain ⟨-, hl, hr⟩ := BinaryTree.node.inj h
    | injection h with _ hl hr
    have e0 := toTree_injective (sub false I) (sub false J) (ancClosed_sub hI false) (ancClosed_sub hJ false) hl
    have e1 := toTree_injective (sub true I) (sub true J) (ancClosed_sub hI true) (ancClosed_sub hJ true) hr
    have esub : ∀ b, sub b I = sub b J := by
      intro b
      cases b
      · exact e0
      · exact e1
    ext v
    rw [mem_iff_decomp h0, mem_iff_decomp hJ0]
    first
    | (simp only [esub]; done)
    | (constructor
       · rintro (h1 | ⟨b, w, hv, hw⟩)
         · exact Or.inl h1
         · exact Or.inr ⟨b, w, hv, by rw [← esub b]; exact hw⟩
       · rintro (h1 | ⟨b, w, hv, hw⟩)
         · exact Or.inl h1
         · exact Or.inr ⟨b, w, hv, by rw [esub b]; exact hw⟩)
  · have hJ0 : [] ∉ J := by
      intro hJ0
      rw [toTree_of_not_mem h0, toTree_of_mem hJ0] at h
      cases h
    ext v
    constructor
    · intro hv
      exact absurd (root_mem hI hv) h0
    · intro hv
      exact absurd (root_mem hJ hv) hJ0
termination_by I.card
decreasing_by
  all_goals exact card_sub_lt (by assumption)

/-! ### Counting pavings -/

/-- **Counting pavings.** A finite family of distinct pavings, each with `k` internal nodes (`k + 1` leaves), has at
most `catalan k` members. -/
theorem card_family_le_catalan {k : ℕ} (F : Finset (Finset Label))
    (hF : ∀ I ∈ F, AncClosed (· ∈ I) ∧ I.card = k) : F.card ≤ catalan k := by
  have hinj : Set.InjOn toTree (F : Set (Finset Label)) := by
    intro I hI J hJ h
    exact toTree_injective I J (hF I (Finset.mem_coe.1 hI)).1 (hF J (Finset.mem_coe.1 hJ)).1 h
  rw [← Finset.card_image_of_injOn hinj, ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨I, hI, rfl⟩ := hx
  rw [BinaryTree.mem_treesOfNumNodesEq, numNodes_toTree I (hF I hI).1, (hF I hI).2]

/-- `catalan k ≤ 4 ^ k`: `(k + 1) * catalan k` is the central binomial coefficient, which is at most `4 ^ k`. -/
theorem catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  first
  | (have h1 := succ_mul_catalan_eq_centralBinom k
     have h2 := Nat.centralBinom_le_four_pow k
     have h3 : catalan k ≤ (k + 1) * catalan k := by
       rw [Nat.add_mul, Nat.one_mul]
       omega
     omega)
  | (rw [catalan_eq_centralBinom_div]
     exact Nat.le_trans (Nat.div_le_self _ _) (Nat.centralBinom_le_four_pow k))

/-- **The bound Lugosi-Nobel uses.** At most `4^k` distinct pavings with `k` internal nodes (`k + 1` leaves). -/
theorem card_family_le_four_pow {k : ℕ} (F : Finset (Finset Label))
    (hF : ∀ I ∈ F, AncClosed (· ∈ I) ∧ I.card = k) : F.card ≤ 4 ^ k :=
  Nat.le_trans (card_family_le_catalan F hF) (catalan_le_four_pow k)

end ProveDog.RegularPaving.PavingCount

#print axioms ProveDog.RegularPaving.PavingCount.exists_append_singleton
#print axioms ProveDog.RegularPaving.PavingCount.toTree_of_mem
#print axioms ProveDog.RegularPaving.PavingCount.toTree_of_not_mem
#print axioms ProveDog.RegularPaving.PavingCount.truncate_append_singleton
#print axioms ProveDog.RegularPaving.PavingCount.ancClosed_sub
#print axioms ProveDog.RegularPaving.PavingCount.mem_iff_decomp
#print axioms ProveDog.RegularPaving.PavingCount.card_decomp
#print axioms ProveDog.RegularPaving.PavingCount.numNodes_toTree
#print axioms ProveDog.RegularPaving.PavingCount.toTree_injective
#print axioms ProveDog.RegularPaving.PavingCount.card_family_le_catalan
#print axioms ProveDog.RegularPaving.PavingCount.catalan_le_four_pow
#print axioms ProveDog.RegularPaving.PavingCount.card_family_le_four_pow
