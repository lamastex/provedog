/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.FindSubtree
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Order.Defs.LinearOrder

/-!
# Thm-Find (iv) and Cor-Safe, the subtree partitioner's `findSubtree`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree.
Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`lrCompare`, `loop`,
`findCore`, `findSubtree`, `maxSubtreeDepth`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.FindSubtree`, and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.FindSubtree`, which this module never imports. It imports the Defs
layers of this module and of MergeWalk (for `SafeDepth`), CountMap (for `CountMap`) and Labels, the proof module of
Labels (for its frozen theorems `truncate_length`, `truncate_truncate`, `truncate_of_le`, `truncate_of_common`,
`join_suffix_left`, `join_suffix_right`, `suffix_join`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `join_ancOrSelf_left`,
`join_ancOrSelf_right`, `join_greatest` and `eq_of_ancOrSelf_of_length_le`, cited, never re-proved), and the one Mathlib
file of the Statements layer (`Mathlib.Order.Defs.LinearOrder`; no tactic file: every tactic used here is Lean core's).
No theorem of MergeWalk or CountMap is cited, so their proof modules are not imported. As in the Statements layer, the
source's `noncomputable section` with `open Classical` is a plain `section`, so `open Classical` stays scoped.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/FindSubtree.lean`
(namespace `IasCert.L1MDE.FindSubtree`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap` and
`IasCert.L1MDE.MergeWalk` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and
`ProveDog.DecisionTheory.L1MDE.MergeWalk`. Every hypothesis is the statement's own. Where a proof differs from the
source's:
- The definitions moved to the Defs layer.
- Private helpers (suffix `_aux`): `findSubtree_mem_cons_aux` and `findSubtree_not_mem_nil_aux` (core's `List.mem_cons`
  and `List.not_mem_nil`, re-proved as MergeWalk and SEBQueue re-prove them; `foldl_max_ge` and the fold helper);
  `findSubtree_pairwise_cons_aux` and `findSubtree_pairwise_cons_mk_aux` (core's `List.pairwise_cons`, both ways, as in
  MergeWalk) with `findSubtree_strict_of_sorted_aux` (`pairwise_strict_of_sorted` by induction on the list);
  `findSubtree_length_getD_aux` (`length_getD_le` by induction on the list); `findSubtree_truncate_truncate_aux`
  (`truncate d (truncate δ x) = truncate d x` for `d ≤ δ`; `findSubtree_truncate`, `truncate_of_ancOrSelf`);
  `findSubtree_findCore_congr_aux` (`findCore` of equal families; `findSubtree_truncate`); `findSubtree_foldl_ge_aux`
  (any fold whose step keeps the accumulator and bounds the depth; `le_maxSubtreeDepth`).
- Order lemmas: `le_rfl` (`foldl_max_ge`) becomes `Nat.le_refl`; `le_antisymm` (`join_truncate`) becomes
  `Nat.le_antisymm`. `foldl_max_ge`'s `by simp` on the empty list becomes `findSubtree_not_mem_nil_aux`, its
  `List.mem_cons` becomes `findSubtree_mem_cons_aux` with a `rw` in place of the `rfl` pattern, and each of its two
  order steps is stated by a `show` of the unfolded fold.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `join_truncate` (the source's `List.IsSuffix` steps, `List.drop_suffix`, `List.suffix_of_suffix_length_le`,
  `IsSuffix.trans` / `length_le` / `eq_of_length`, against a direct proof by Labels' ancestor-or-self lemmas
  `join_greatest`, `truncate_of_common` and `eq_of_ancOrSelf_of_length_le`); `length_getD_le` (`unfold List.getD`, a
  case split on `us[k]?` with `simp` and `List.mem_of_getElem?`, against the induction helper); `findSubtree_truncate`
  (`unfold`, `truncate_truncate` with `min_eq_left`, `rw` of the two families, against the two helpers);
  `truncate_of_ancOrSelf` (the `calc` with `min_eq_left` against the helper); `cor_safe` (the `rw` chain against
  `congrArg`); `foldl_max_ge` (`le_trans` with `le_max_left` / `le_max_right`, then their `Nat.` forms, then `omega`);
  `le_maxSubtreeDepth` (the source's term against the fold helper, its steps by `Nat.le_max_left` /
  `Nat.le_max_right`, `le_max_left` / `le_max_right` or `omega`); `pairwise_strict_of_sorted` (`List.Pairwise.and` and
  `List.Pairwise.imp` against the induction helper); and the helpers `findSubtree_pairwise_cons_aux` (the constructor's
  field order), `findSubtree_pairwise_cons_mk_aux` (`List.Pairwise.cons` against `List.pairwise_cons`),
  `findSubtree_length_getD_aux` (`rfl` against `cases` and `simp` on `List.getD`), `findSubtree_truncate_truncate_aux`
  (`truncate_truncate` with `min_eq_left` against a direct proof by `truncate_of_common`) and
  `findSubtree_findCore_congr_aux` (`subst` against `rw`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.FindSubtree

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

section

open Classical

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem findSubtree_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- No label is a member of the empty list (core's `List.not_mem_nil`, re-proved). -/
private theorem findSubtree_not_mem_nil_aux {x : Label} (h : x ∈ ([] : List Label)) : False := by
  cases h

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem findSubtree_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem findSubtree_pairwise_cons_mk_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.2 ⟨h1, h2⟩

/-- Distinct labels, each before the next or equal to it, are strictly sorted (by induction on the list). -/
private theorem findSubtree_strict_of_sorted_aux : ∀ (l : List Label), l.Pairwise (fun a b => a ≠ b) →
    l.Pairwise (fun a b => a = b ∨ IsStrictLeftOf a b) → l.Pairwise IsStrictLeftOf
  | [], _, _ => List.Pairwise.nil
  | a :: t, hnd, hs => by
    obtain ⟨hnd1, hnd2⟩ := findSubtree_pairwise_cons_aux hnd
    obtain ⟨hs1, hs2⟩ := findSubtree_pairwise_cons_aux hs
    refine findSubtree_pairwise_cons_mk_aux (fun a' ha' => ?_) (findSubtree_strict_of_sorted_aux t hnd2 hs2)
    have h1 : a = a' ∨ IsStrictLeftOf a a' := hs1 a' ha'
    have h2 : a ≠ a' := hnd1 a' ha'
    exact h1.resolve_left h2

/-- Each `us.getD k []` is a member of `us` or the root, so it is no deeper than `δ` (by induction on the list). -/
private theorem findSubtree_length_getD_aux {δ : ℕ} :
    ∀ (us : List Label), (∀ u ∈ us, u.length ≤ δ) → ∀ k : ℕ, (us.getD k []).length ≤ δ
  | [], _, k => by
    have e : ([] : List Label).getD k [] = [] := by
      first
      | rfl
      | (cases k <;> rfl)
      | (simp; done)
    rw [e]
    exact Nat.zero_le _
  | a :: t, hus, 0 => by
    have e : (a :: t).getD 0 [] = a := by
      first
      | rfl
      | (simp; done)
    rw [e]
    exact hus a (List.Mem.head _)
  | a :: t, hus, k + 1 => by
    have e : (a :: t).getD (k + 1) [] = t.getD k [] := by
      first
      | rfl
      | (simp; done)
    rw [e]
    exact findSubtree_length_getD_aux t (fun u hu => hus u (List.Mem.tail _ hu)) k

/-- Truncating the depth-`δ` ancestor to a depth `d ≤ δ` is truncating the label to `d`. -/
private theorem findSubtree_truncate_truncate_aux {d δ : ℕ} (hd : d ≤ δ) (x : Label) :
    truncate d (truncate δ x) = truncate d x := by
  first
  | (rw [truncate_truncate, min_eq_left hd]; done)
  | (have h1 : AncOrSelf (truncate d (truncate δ x)) x :=
       ancOrSelf_trans (ancOrSelf_truncate d (truncate δ x)) (ancOrSelf_truncate δ x)
     have h2 : AncOrSelf (truncate d x) x := ancOrSelf_truncate d x
     have hl1 := truncate_length d (truncate δ x)
     have hl2 := truncate_length δ x
     have hl3 := truncate_length d x
     have hlen : (truncate d (truncate δ x)).length = (truncate d x).length := by omega
     have hc : truncate (truncate d (truncate δ x)).length (truncate d x) = truncate d (truncate δ x) :=
       truncate_of_common h1.2 h2.2 (Nat.le_of_eq hlen)
     have hb : truncate (truncate d (truncate δ x)).length (truncate d x) = truncate d x :=
       truncate_of_le (Nat.le_of_eq hlen.symm)
     exact hc.symm.trans hb)

/-- `findCore` sees the leaf only through its two families of values: equal families give equal results. -/
private theorem findSubtree_findCore_congr_aux (us : List Label) {f g : ℕ → Int} {j₁ j₂ : ℕ → ℕ} (hf : f = g)
    (hj : j₁ = j₂) : findCore f j₁ us = findCore g j₂ us := by
  first
  | (subst hf
     subst hj
     rfl)
  | rw [hf, hj]

/-- A fold whose step never lowers the accumulator and is at least the depth of the label it reads is at least its
start and at least the depth of every label it reads. -/
private theorem findSubtree_foldl_ge_aux (f : ℕ → Label → ℕ) (hf₁ : ∀ m u, m ≤ f m u)
    (hf₂ : ∀ m u, u.length ≤ f m u) :
    ∀ (us : List Label) (m : ℕ), m ≤ us.foldl f m ∧ ∀ u ∈ us, u.length ≤ us.foldl f m
  | [], m => ⟨Nat.le_refl _, fun _ hu => (findSubtree_not_mem_nil_aux hu).elim⟩
  | v :: vs, m => by
    obtain ⟨h1, h2⟩ := findSubtree_foldl_ge_aux f hf₁ hf₂ vs (f m v)
    refine ⟨Nat.le_trans (hf₁ m v) h1, ?_⟩
    intro u hu
    rcases findSubtree_mem_cons_aux hu with he | hu'
    · rw [he]
      exact Nat.le_trans (hf₂ m v) h1
    · exact h2 u hu'

/-! ### Thm-Find (iv) -/

/-- The join with a node no deeper than `delta` does not see below depth `delta`. -/
theorem join_truncate {δ : ℕ} (x : Label) {u : Label} (hu : u.length ≤ δ) : join (truncate δ x) u = join x u := by
  first
  | (have ht : truncate δ x <:+ x := List.drop_suffix _ _
     have h1 : join (truncate δ x) u <:+ join x u :=
       suffix_join ((join_suffix_left _ _).trans ht) (join_suffix_right _ _)
     have hjx : join x u <:+ truncate δ x := by
       apply List.suffix_of_suffix_length_le (join_suffix_left x u) ht
       rw [truncate_length]
       have h3 := (join_suffix_left x u).length_le
       have h4 := (join_suffix_right x u).length_le
       omega
       done
     have h2 : join x u <:+ join (truncate δ x) u := suffix_join hjx (join_suffix_right _ _)
     exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le))
  | (have hxt : AncOrSelf (truncate δ x) x := ancOrSelf_truncate δ x
     have hjl : AncOrSelf (join x u) x := join_ancOrSelf_left x u
     have hjr : AncOrSelf (join x u) u := join_ancOrSelf_right x u
     have h1 : AncOrSelf (join (truncate δ x) u) (join x u) :=
       join_greatest (ancOrSelf_trans (join_ancOrSelf_left (truncate δ x) u) hxt)
         (join_ancOrSelf_right (truncate δ x) u)
     have h3 : (join x u).length ≤ x.length := hjl.1
     have h4 : (join x u).length ≤ u.length := hjr.1
     have h5 := truncate_length δ x
     have hlen : (join x u).length ≤ (truncate δ x).length := by omega
     have hjx : AncOrSelf (join x u) (truncate δ x) := ⟨hlen, truncate_of_common hjl.2 hxt.2 hlen⟩
     have h2 : AncOrSelf (join x u) (join (truncate δ x) u) := join_greatest hjx hjr
     exact eq_of_ancOrSelf_of_length_le h1 h2.1)

/-- If every label of `us` has length at most `δ`, so does `us.getD k []`, for every index `k`. -/
theorem length_getD_le {δ : ℕ} {us : List Label} (hus : ∀ u ∈ us, u.length ≤ δ) (k : ℕ) :
    (us.getD k []).length ≤ δ := by
  first
  | (unfold List.getD
     rcases h : us[k]? with _ | u
     · simp
     · simpa using hus u (List.mem_of_getElem? h))
  | exact findSubtree_length_getD_aux us hus k

/-- **Thm-Find (iv).** If every subtree has depth at most `delta`, `findSubtree` depends on the leaf only through its
ancestor at depth `delta`: for any list of subtrees and any leaf. -/
theorem findSubtree_truncate {δ : ℕ} {us : List Label} (hus : ∀ u ∈ us, u.length ≤ δ) (x : Label) :
    findSubtree x us = findSubtree (truncate δ x) us := by
  first
  | (unfold findSubtree
     have hcmp : (fun k => lrCompare (truncate (us.getD k []).length x) (us.getD k [])) =
         (fun k => lrCompare (truncate (us.getD k []).length (truncate δ x)) (us.getD k [])) := by
       funext k
       rw [truncate_truncate, min_eq_left (length_getD_le hus k)]
       done
     have hjd : (fun k => (join x (us.getD k [])).length) =
         (fun k => (join (truncate δ x) (us.getD k [])).length) := by
       funext k
       rw [join_truncate x (length_getD_le hus k)]
       done
     rw [hcmp, hjd]
     done)
  | (have hcmp : (fun k => lrCompare (truncate (us.getD k []).length x) (us.getD k [])) =
         (fun k => lrCompare (truncate (us.getD k []).length (truncate δ x)) (us.getD k [])) := by
       funext k
       rw [findSubtree_truncate_truncate_aux (length_getD_le hus k) x]
     have hjd : (fun k => (join x (us.getD k [])).length) =
         (fun k => (join (truncate δ x) (us.getD k [])).length) := by
       funext k
       rw [join_truncate x (length_getD_le hus k)]
     exact findSubtree_findCore_congr_aux us hcmp hjd)

/-! ### Cor-Safe -/

/-- Below a node of depth at least `delta`, every label has that node's ancestor at depth `delta`. -/
theorem truncate_of_ancOrSelf {δ : ℕ} {u l : Label} (hu : δ ≤ u.length) (h : AncOrSelf u l) :
    truncate δ l = truncate δ u := by
  first
  | (calc truncate δ l = truncate (min δ u.length) l := by rw [min_eq_left hu]; done
       _ = truncate δ (truncate u.length l) := (truncate_truncate _ _ _).symm
       _ = truncate δ u := by rw [h.2]; done)
  | (have e : truncate δ (truncate u.length l) = truncate δ l := findSubtree_truncate_truncate_aux hu l
     have hl : truncate u.length l = u := h.2
     exact e.symm.trans (congrArg (truncate δ) hl))

/-- **Cor-Safe, first condition, for every stored label.** With `getPartition l = assign (findSubtree l us)` and every
subtree no deeper than `delta`, every node of depth `>= delta` has all its stored labels on one partition, whether they
lie in a subtree or in a gap between subtrees. -/
theorem cor_safe {δ : ℕ} {c : CountMap} (us : List Label) (hus : ∀ u ∈ us, u.length ≤ δ) (assign : Label → ℕ) :
    SafeDepth (fun l => assign (findSubtree l us)) δ c := by
  intro u hu l₁ _ l₂ _ h₁ h₂
  show assign (findSubtree l₁ us) = assign (findSubtree l₂ us)
  first
  | (rw [findSubtree_truncate hus l₁, findSubtree_truncate hus l₂, truncate_of_ancOrSelf hu h₁,
       truncate_of_ancOrSelf hu h₂]
     done)
  | (have e₁ : findSubtree l₁ us = findSubtree (truncate δ l₁) us := findSubtree_truncate hus l₁
     have e₂ : findSubtree l₂ us = findSubtree (truncate δ l₂) us := findSubtree_truncate hus l₂
     have t : truncate δ l₁ = truncate δ l₂ :=
       (truncate_of_ancOrSelf hu h₁).trans (truncate_of_ancOrSelf hu h₂).symm
     have e : findSubtree l₁ us = findSubtree l₂ us :=
       e₁.trans ((congrArg (fun y => findSubtree y us) t).trans e₂.symm)
     exact congrArg assign e)

/-- Folding `max m u.length` over `us` from `m` gives a value at least `m` and at least the length of every `u ∈ us`. -/
theorem foldl_max_ge : ∀ (us : List Label) (m : ℕ),
    m ≤ us.foldl (fun m u => max m u.length) m ∧ ∀ u ∈ us, u.length ≤ us.foldl (fun m u => max m u.length) m
  | [], m => ⟨Nat.le_refl _, fun _ hu => (findSubtree_not_mem_nil_aux hu).elim⟩
  | v :: vs, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge vs (max m v.length)
    refine ⟨?_, ?_⟩
    · show m ≤ vs.foldl (fun m u => max m u.length) (max m v.length)
      first
      | exact le_trans (le_max_left _ _) h1
      | exact Nat.le_trans (Nat.le_max_left _ _) h1
      | omega
    · intro u hu
      rcases findSubtree_mem_cons_aux hu with he | hu'
      · rw [he]
        show v.length ≤ vs.foldl (fun m u => max m u.length) (max m v.length)
        first
        | exact le_trans (le_max_right _ _) h1
        | exact Nat.le_trans (Nat.le_max_right _ _) h1
        | omega
      · exact h2 u hu'

/-- Every subtree of `us` is no deeper than the code's `maxSubtreeDepth us`. -/
theorem le_maxSubtreeDepth (us : List Label) : ∀ u ∈ us, u.length ≤ maxSubtreeDepth us := by
  first
  | exact (foldl_max_ge us 0).2
  | (unfold maxSubtreeDepth
     refine (findSubtree_foldl_ge_aux _ ?_ ?_ us 0).2
     · intro m u
       first
       | exact Nat.le_max_left _ _
       | exact le_max_left _ _
       | omega
     · intro m u
       first
       | exact Nat.le_max_right _ _
       | exact le_max_right _ _
       | omega)

/-- **Cor-Safe with the code's depth limit.** `delta = maxSubtreeDepth` is safe (first condition) for subtree
partitioning, for every stored label. -/
theorem cor_safe_maxSubtreeDepth {c : CountMap} (us : List Label) (assign : Label → ℕ) :
    SafeDepth (fun l => assign (findSubtree l us)) (maxSubtreeDepth us) c :=
  cor_safe us (le_maxSubtreeDepth us) assign

/-- **Cor-Safe, second condition.** A partition's labels, distinct and sorted by leftRightOrd (each before the next or
equal), are in strictly left-right order. -/
theorem pairwise_strict_of_sorted {l : List Label} (hnd : l.Nodup)
    (hs : l.Pairwise fun a b => a = b ∨ IsStrictLeftOf a b) : l.Pairwise IsStrictLeftOf := by
  first
  | exact (hs.and hnd).imp fun h => h.1.resolve_left h.2
  | exact findSubtree_strict_of_sorted_aux l hnd hs

end

end ProveDog.DecisionTheory.L1MDE.FindSubtree

#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.join_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.length_getD_le
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.findSubtree_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.truncate_of_ancOrSelf
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.cor_safe
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.foldl_max_ge
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.le_maxSubtreeDepth
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.cor_safe_maxSubtreeDepth
#print axioms ProveDog.DecisionTheory.L1MDE.FindSubtree.pairwise_strict_of_sorted
