/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Defs.PartialOrder

/-!
# Thm-DSSC (iii), conditions (C) and (S) for the records: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions. Of the three layers (definitions, statements, proofs), this is the proof
layer. The definitions (`sortRecs`, `CondC`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCConditions`, which this module never imports. It imports the Defs
layers the Statements layer imports (its own, PathRefine's, Scan's, DSSC's, ThresholdPaving's and Labels'), the proof
modules of PathRefine, Scan, DSSC, ThresholdPaving and Labels, for their frozen theorems, cited, never re-proved:
PathRefine's `inSet_record` and `condR_of_onLeaves`; Scan's `yCount_cons`; DSSC's `yCount_nil`; ThresholdPaving's
`mem_leavesOf` and `leafOf_unique`; Labels' `ancOrSelf_iff`, `ancOrSelf_refl`, `ancOrSelf_trans`,
`eq_of_ancOrSelf_of_length_le`, `truncate_of_le`, `lo_lt_hi`, `strictLeft_iff_block` and
`leftRight_total_on_antichain` (Scan's and PathRefine's proof modules are ported in parallel; their theorems are cited
by their frozen Statements names). Its Mathlib imports are exactly the Statements layer's (no tactic file: every tactic
used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/DSSCConditions.lean` (namespace `ProveDog.DecisionTheory.L1MDE.DSSCConditions`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.DSSC`, `IasCert.L1MDE.Scan` and
`ProveDog.L1MDE.PathRefine` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.DSSC`, `ProveDog.DecisionTheory.L1MDE.Scan` and
`ProveDog.DecisionTheory.L1MDE.PathRefine`, and the source's `IasCert.L1MDE.MergeWalk.ancOrSelf_trans` read as Labels'.
The definitions moved to the Defs layer and are not repeated. Every hypothesis is the statement's own. Where a proof
differs from the source's:
- The namespaces opened are exactly the Statements layer's: PathRefine's `inSet_record` (`yCount_witness`) and
  `condR_of_onLeaves` (`hR_of_records`) are written with their full names
  `ProveDog.DecisionTheory.L1MDE.PathRefine.*`, and only `OnLeaves` is opened from PathRefine. The source's
  `noncomputable section` is a plain `section`, as in the Statements layer, with its `open Classical`.
- Private helpers (prefix `dsscCond_`, suffix `_aux`), placed before the `section` so that `open Classical` does not
  reach them: `dsscCond_pairwise_cons_aux` and `dsscCond_mem_singleton_aux` stand for core's `List.pairwise_cons` and
  `List.mem_singleton` (whose argument kinds moved between the Lean pins; `sorted_of_key`, `condC_depth`), and
  `List.Mem.head _` / `List.Mem.tail _` stand for the source's `List.mem_cons_self ..` / `List.mem_cons_of_mem _`
  throughout; `dsscCond_ite_pos_aux` and `dsscCond_ite_neg_aux` stand for the deprecated `if_pos` / `if_neg`
  (`sum_ind`); `dsscCond_mergeSort_sorted_aux` holds the source's `List.pairwise_mergeSort` step (`sortRecs_sorted`);
  and the direct proofs behind the fallbacks: `dsscCond_mem_append_left_aux`, `dsscCond_mem_append_right_aux` and
  `dsscCond_mem_flatten_aux` (core's `List.mem_flatten`), `dsscCond_perm_refl_aux`, `dsscCond_perm_append_left_aux`,
  `dsscCond_perm_append_right_aux` and `dsscCond_perm_append_aux` (core's `List.Perm.refl` and `List.Perm.append`),
  `dsscCond_perm_map_aux` and `dsscCond_perm_sum_aux` (`List.Perm.map` with Mathlib's `List.Perm.sum_eq`),
  `dsscCond_map_map_aux` (core's `List.map_map`) and `dsscCond_sum_map_append_aux` (core's `List.map_append` with
  `List.sum_append`).
- Order lemmas: `le_of_eq` (`depth_records`, `leaf_records`) and `le_trans` (`leaf_records`) become `Nat.le_of_eq` and
  `Nat.le_trans`; `le_rfl` (`leaf_records`) becomes `Nat.le_refl _`; the source's `simp` / `omega` proofs of the sort
  key's transitivity and totality (`sortRecs_sorted`) become `decide_eq_true` / `of_decide_eq_true` with `Nat.le_trans`
  and a case split on `Nat.lt_or_ge`.
- Restated steps: `sorted_of_key` states its head clause and its recursive call as `have`s and its conclusion as the
  `Pairwise` of the mapped cons (Scan's `Sorted` unfolds to it); `sortRecs_sorted` states the transitivity and
  totality of the sort key as `have`s; `thm_dssc_iii_S` states the flatten membership as a `have`; `sum_ind` states the
  cons step of the map's sum and the length of the cons as `have`s, and each `if` is closed by `simp` before the
  helpers; `yCount_witness` states its recursive call as a `have`; `count_points` states the permutation of the sum as
  a `have`. `rw [...] <;> rfl` and `rw [...] <;> exact` endings become `all_goals rfl` / `all_goals exact`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `sortRecs_perm` (`unfold sortRecs` with `List.mergeSort_perm p _` against the term `List.mergeSort_perm _ _`, as in
  Pavings, and `List.mergeSort_perm ..`); `sorted_of_key` (`unfold Sorted` with `List.Pairwise.nil` against the term;
  the cons conclusion as a term against `unfold Sorted` with `List.map_cons`);
  `sortRecs_sorted` (`exact` against `unfold sortRecs`); `flatten_sort_perm` (`List.Perm.refl` against
  `List.Perm.nil`; the source's `rw` with `List.flatten_cons` and `List.Perm.append` against
  `dsscCond_perm_append_aux`); `thm_dssc_iii_S` (`List.mem_flatten` against `dsscCond_mem_flatten_aux`);
  `flatten_singletons` (the source's `show` against `rw` with `List.map_cons` and `List.flatten_cons`); `condC_depth`,
  `condC_map` and `condC_leaves` (`List.map_map` against `dsscCond_map_map_aux`; `List.Perm.refl` against
  `dsscCond_perm_refl_aux`); `sum_ind` (`simp [hQ]` against the `if` helpers; `rw [List.map_cons, List.sum_cons]`
  against `simp only` and `rfl`; `rfl` against `List.length_cons`; `simp` with or without `omega` against the `if`
  helpers); `yCount_witness` (`simp [yCount_nil]` against `yCount_nil` up to unfolding; the source's `rw` chain through
  `yCount_cons`, `List.flatten_cons`, `List.map_append` and `List.sum_append` against `yCount_cons` and
  `dsscCond_sum_map_append_aux` as `have`s); `count_points` (Mathlib's `List.Perm.sum_eq` of `List.Perm.map` against
  `dsscCond_perm_sum_aux` of `dsscCond_perm_map_aux`); and the helpers `dsscCond_pairwise_cons_aux` (the constructor's
  field order), `dsscCond_mergeSort_sorted_aux` (`List.pairwise_mergeSort` with either form of totality, with and
  without `(le := le)`, against its older name `List.sorted_mergeSort`; `cases` against `absurd` with `decide`),
  `dsscCond_perm_sum_aux` (`rw` against `simp only`) and `dsscCond_sum_map_append_aux` (`rw` against `simp` and a
  `show`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCConditions

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.DecisionTheory.L1MDE.DSSC
  ProveDog.DecisionTheory.L1MDE.Scan
open ProveDog.DecisionTheory.L1MDE.PathRefine (OnLeaves)

/-! ### Helpers (private to this proof module) -/

/-- `Pairwise` on a cons (core's `List.pairwise_cons`; the constructor's two fields, in either order of the pin). -/
private theorem dsscCond_pairwise_cons_aux {α : Type*} {rel : α → α → Prop} {a : α} {l : List α} :
    (a :: l).Pairwise rel ↔ (∀ a' ∈ l, rel a a') ∧ l.Pairwise rel := by
  constructor
  · intro hp
    cases hp with
    | cons h1 h2 =>
      first
      | exact ⟨h1, h2⟩
      | exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    first
    | exact List.Pairwise.cons h1 h2
    | exact List.Pairwise.cons h2 h1

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem dsscCond_mem_singleton_aux {α : Type*} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

/-- A member of the left part is a member of the append. -/
private theorem dsscCond_mem_append_left_aux {α : Type*} {a : α} (l₂ : List α) :
    ∀ l₁ : List α, a ∈ l₁ → a ∈ l₁ ++ l₂
  | [], h => by cases h
  | b :: l₁, h => by
    show a ∈ b :: (l₁ ++ l₂)
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (dsscCond_mem_append_left_aux l₂ l₁ h')

/-- A member of the right part is a member of the append. -/
private theorem dsscCond_mem_append_right_aux {α : Type*} {a : α} {l₂ : List α} (h : a ∈ l₂) :
    ∀ l₁ : List α, a ∈ l₁ ++ l₂
  | [] => by
    show a ∈ l₂
    exact h
  | b :: l₁ => by
    show a ∈ b :: (l₁ ++ l₂)
    exact List.Mem.tail _ (dsscCond_mem_append_right_aux h l₁)

/-- A member of a member of `ps` is a member of `ps.flatten` (core's `List.mem_flatten`, one way). -/
private theorem dsscCond_mem_flatten_aux {α : Type*} {a : α} {q : List α} (ha : a ∈ q) :
    ∀ ps : List (List α), q ∈ ps → a ∈ ps.flatten
  | [], h => by cases h
  | p :: ps, h => by
    show a ∈ p ++ ps.flatten
    cases h with
    | head => exact dsscCond_mem_append_left_aux _ _ ha
    | tail _ h' => exact dsscCond_mem_append_right_aux (dsscCond_mem_flatten_aux ha ps h') p

/-- Every list is a permutation of itself (core's `List.Perm.refl`). -/
private theorem dsscCond_perm_refl_aux {α : Type*} : ∀ l : List α, l.Perm l
  | [] => List.Perm.nil
  | x :: l => List.Perm.cons x (dsscCond_perm_refl_aux l)

/-- Appending one list on the left keeps a permutation. -/
private theorem dsscCond_perm_append_left_aux {α : Type*} {t₁ t₂ : List α} (h : t₁.Perm t₂) :
    ∀ l : List α, (l ++ t₁).Perm (l ++ t₂)
  | [] => by
    show t₁.Perm t₂
    exact h
  | x :: l => by
    show (x :: (l ++ t₁)).Perm (x :: (l ++ t₂))
    exact List.Perm.cons x (dsscCond_perm_append_left_aux h l)

/-- Appending one list on the right keeps a permutation. -/
private theorem dsscCond_perm_append_right_aux {α : Type*} (t : List α) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁ ++ t).Perm (l₂ ++ t) := by
  induction h with
  | nil => exact dsscCond_perm_refl_aux _
  | cons x _ ih => exact List.Perm.cons x ih
  | swap x y l => exact List.Perm.swap x y (l ++ t)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two permutations append to a permutation (core's `List.Perm.append`). -/
private theorem dsscCond_perm_append_aux {α : Type*} {l₁ l₂ t₁ t₂ : List α} (h₁ : l₁.Perm l₂)
    (h₂ : t₁.Perm t₂) : (l₁ ++ t₁).Perm (l₂ ++ t₂) :=
  (dsscCond_perm_append_right_aux t₁ h₁).trans (dsscCond_perm_append_left_aux h₂ l₂)

/-- Mapping keeps a permutation (core's `List.Perm.map`). -/
private theorem dsscCond_perm_map_aux {α β : Type*} (g : α → β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.map g).Perm (l₂.map g) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.cons (g x) ih
  | swap x y l => exact List.Perm.swap (g x) (g y) (l.map g)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Permuted lists of numbers have the same sum (Mathlib's `List.Perm.sum_eq`, on `ℕ`). -/
private theorem dsscCond_perm_sum_aux {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    first
    | (rw [List.sum_cons, List.sum_cons, ih]; done)
    | (simp only [List.sum_cons, ih]; done)
  | swap x y l =>
    first
    | (rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
       omega)
    | (simp only [List.sum_cons]
       omega)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Mapping twice is mapping the composite (core's `List.map_map`, re-proved). -/
private theorem dsscCond_map_map_aux {α β γ : Type*} (f : α → β) (g : β → γ) :
    ∀ l : List α, (l.map f).map g = l.map fun x => g (f x)
  | [] => rfl
  | a :: l => by
    show g (f a) :: (l.map f).map g = g (f a) :: l.map fun x => g (f x)
    rw [dsscCond_map_map_aux f g l]

/-- A count over a concatenation is the sum of the two counts (core's `List.map_append` with `List.sum_append`). -/
private theorem dsscCond_sum_map_append_aux {α : Type*} (F : α → ℕ) :
    ∀ l₁ l₂ : List α, ((l₁ ++ l₂).map F).sum = (l₁.map F).sum + (l₂.map F).sum
  | [], l₂ => by
    first
    | (rw [List.nil_append, List.map_nil, List.sum_nil, Nat.zero_add]; done)
    | (simp; done)
    | (show (l₂.map F).sum = 0 + (l₂.map F).sum
       omega)
  | a :: l₁, l₂ => by
    first
    | (rw [List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
         dsscCond_sum_map_append_aux F l₁ l₂]
       all_goals omega)
    | (simp only [List.cons_append, List.map_cons, List.sum_cons, dsscCond_sum_map_append_aux F l₁ l₂]
       all_goals omega)
    | (show F a + ((l₁ ++ l₂).map F).sum = (F a + (l₁.map F).sum) + (l₂.map F).sum
       rw [dsscCond_sum_map_append_aux F l₁ l₂]
       all_goals omega)

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`). -/
private theorem dsscCond_ite_pos_aux {c : Prop} {ic : Decidable c} {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`). -/
private theorem dsscCond_ite_neg_aux {c : Prop} {ic : Decidable c} {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ic with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-- Core's merge sort sorts along a total preorder (the source's `List.pairwise_mergeSort`, earlier
`List.sorted_mergeSort`). -/
private theorem dsscCond_mergeSort_sorted_aux {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b : α, le a b = true ∨ le b a = true) (L : List α) :
    (L.mergeSort le).Pairwise (fun a b => le a b = true) := by
  have htot : ∀ a b : α, (le a b || le b a) = true := by
    intro a b
    cases h : le a b
    · rcases htotal a b with h' | h'
      · rw [h] at h'
        cases h'
      · exact h'
    · rfl
  have hnot : ∀ a b : α, (!le a b) = true → le b a = true := by
    intro a b h
    rcases htotal a b with h' | h'
    · rw [h'] at h
      first
      | cases h
      | exact absurd h (by decide)
    · exact h'
  first
  | exact List.pairwise_mergeSort htrans htot L
  | exact List.pairwise_mergeSort (le := le) htrans htot L
  | exact List.pairwise_mergeSort htrans hnot L
  | exact List.pairwise_mergeSort (le := le) htrans hnot L
  | exact List.sorted_mergeSort htrans hnot L
  | exact List.sorted_mergeSort htrans htot L

section

open Classical

variable {X ι R : Type*}

/-! ### (S) after one sort per partition -/

/-- One sort is a permutation of the partition (Lean core's `List.mergeSort_perm`). -/
theorem sortRecs_perm (D : ℕ) (p : List (Label × ℕ)) : (sortRecs D p).Perm p := by
  first
  | (unfold sortRecs
     exact List.mergeSort_perm p _)
  | exact List.mergeSort_perm _ _
  | exact List.mergeSort_perm ..

/-- A list ordered by the block start, of depth at most `D`, whose distinct labels form an antichain, is in (S). -/
theorem sorted_of_key {D : ℕ} :
    ∀ l : List (Label × ℕ), (∀ r ∈ l, r.1.length ≤ D) → (∀ a ∈ l, ∀ b ∈ l, AncOrSelf a.1 b.1 → a.1 = b.1) →
      l.Pairwise (fun r s => decide (lo D r.1 ≤ lo D s.1) = true) → Sorted (l.map (·.1))
  | [], _, _, _ => by
    first
    | (unfold Sorted
       exact List.Pairwise.nil)
    | exact List.Pairwise.nil
  | r :: l, hD, hA, hk => by
    obtain ⟨hk1, hk2⟩ := dsscCond_pairwise_cons_aux.mp hk
    have ih : Sorted (l.map (·.1)) := sorted_of_key l (fun s hs => hD s (List.Mem.tail _ hs))
      (fun a ha b hb => hA a (List.Mem.tail _ ha) b (List.Mem.tail _ hb)) hk2
    have hhead : ∀ w ∈ l.map (·.1), r.1 = w ∨ IsStrictLeftOf r.1 w := by
      intro w hw
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
      have hrm : r ∈ r :: l := List.Mem.head _
      have hsm : s ∈ r :: l := List.Mem.tail _ hs
      have hle : lo D r.1 ≤ lo D s.1 := of_decide_eq_true (hk1 s hs)
      by_cases he : r.1 = s.1
      · exact Or.inl he
      · have h1 : ¬ IsAncestorOf r.1 s.1 := fun h => he (hA r hrm s hsm ((ancOrSelf_iff _ _).mpr (Or.inr h)))
        have h2 : ¬ IsAncestorOf s.1 r.1 := fun h => he (hA s hsm r hrm ((ancOrSelf_iff _ _).mpr (Or.inr h))).symm
        rcases leftRight_total_on_antichain he h1 h2 with h | h
        · exact Or.inr h
        · have h' := (strictLeft_iff_block (hD s hsm) (hD r hrm)).mp h
          have hlt := lo_lt_hi D s.1
          exfalso
          omega
    have hgoal : (r.1 :: l.map (·.1)).Pairwise (fun v w => v = w ∨ IsStrictLeftOf v w) :=
      dsscCond_pairwise_cons_aux.mpr ⟨hhead, ih⟩
    first
    | exact hgoal
    | (unfold Sorted
       rw [List.map_cons]
       exact hgoal)

/-- **Thm-DSSC (iii), (S) after one sort.** A partition whose distinct labels form an antichain, all of depth at most
`D`, is in (S) once sorted: left-right order, repeated labels allowed (Scan's `Sorted`). -/
theorem sortRecs_sorted (D : ℕ) (p : List (Label × ℕ)) (hD : ∀ r ∈ p, r.1.length ≤ D)
    (hA : ∀ a ∈ p, ∀ b ∈ p, AncOrSelf a.1 b.1 → a.1 = b.1) : Sorted ((sortRecs D p).map (·.1)) := by
  have hm : ∀ r ∈ sortRecs D p, r ∈ p := fun r hr => (sortRecs_perm D p).mem_iff.mp hr
  refine sorted_of_key (D := D) (sortRecs D p) (fun r hr => hD r (hm r hr))
    (fun a ha b hb => hA a (hm a ha) b (hm b hb)) ?_
  have htrans : ∀ a b c : Label × ℕ, decide (lo D a.1 ≤ lo D b.1) = true →
      decide (lo D b.1 ≤ lo D c.1) = true → decide (lo D a.1 ≤ lo D c.1) = true :=
    fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htotal : ∀ a b : Label × ℕ,
      decide (lo D a.1 ≤ lo D b.1) = true ∨ decide (lo D b.1 ≤ lo D a.1) = true := by
    intro a b
    rcases Nat.lt_or_ge (lo D a.1) (lo D b.1) with h | h
    · exact Or.inl (decide_eq_true (show lo D a.1 ≤ lo D b.1 by omega))
    · exact Or.inr (decide_eq_true (show lo D b.1 ≤ lo D a.1 by omega))
  have hs := dsscCond_mergeSort_sorted_aux (fun (r s : Label × ℕ) => decide (lo D r.1 ≤ lo D s.1)) htrans htotal p
  first
  | exact hs
  | (unfold sortRecs
     exact hs)

/-- Sorting each partition keeps the flattened round a permutation of the unsorted one. -/
theorem flatten_sort_perm (D : ℕ) :
    ∀ ps : List (List (Label × ℕ)), (ps.map (sortRecs D)).flatten.Perm ps.flatten
  | [] => by
    first
    | exact List.Perm.refl _
    | exact List.Perm.nil
  | p :: ps => by
    have ih := flatten_sort_perm D ps
    first
    | (rw [List.map_cons, List.flatten_cons, List.flatten_cons]
       exact (sortRecs_perm D p).append ih)
    | exact dsscCond_perm_append_aux (sortRecs_perm D p) ih

/-- **Thm-DSSC (iii), (S) after one sort per partition, in ThmExact's shape.** If each round's partitions hold the
records once each (ThmExact's `hperm`) and the records' distinct labels form an antichain of depth at most `D`, then
after one sort per partition they still do (`hperm`), and every partition is in (S) (`hS`). -/
theorem thm_dssc_iii_S (D : ℕ) (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs) (hD : ∀ r ∈ recs, r.1.length ≤ D)
    (hA : ∀ a ∈ recs, ∀ b ∈ recs, AncOrSelf a.1 b.1 → a.1 = b.1) :
    (∀ Θ, ((parts Θ).map (sortRecs D)).flatten.Perm recs) ∧
      ∀ Θ, ∀ p ∈ (parts Θ).map (sortRecs D), Sorted (p.map (·.1)) := by
  refine ⟨fun Θ => (flatten_sort_perm D (parts Θ)).trans (hperm Θ), fun Θ p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hm : ∀ r ∈ q, r ∈ recs := by
    intro r hr
    have hf : r ∈ (parts Θ).flatten := by
      first
      | exact List.mem_flatten.mpr ⟨q, hq, hr⟩
      | exact dsscCond_mem_flatten_aux hr (parts Θ) hq
    exact (hperm Θ).mem_iff.mp hf
  exact sortRecs_sorted D q (fun r hr => hD r (hm r hr)) (fun a ha b hb => hA a (hm a ha) b (hm b hb))

/-! ### (C) over the points -/

/-- The witness of one singleton record per point flattens back to the points (a helper for `condC_depth`). -/
theorem flatten_singletons (lab : X → Label) :
    ∀ ys : List X, ((ys.map fun x => (lab x, [x])).map Prod.snd).flatten = ys
  | [] => rfl
  | y :: ys => by
    first
    | (show y :: ((ys.map fun x => (lab x, [x])).map Prod.snd).flatten = y :: ys
       rw [flatten_singletons lab ys])
    | (rw [List.map_cons, List.map_cons, List.flatten_cons, flatten_singletons lab ys]
       all_goals rfl)

/-- **Thm-DSSC (iii), (C) for the depth-`D` labels** (Phase 2): one record `(lab x, 1)` per point of the root box. -/
theorem condC_depth (pts : List X) (inBox : X → Bool) (lab : X → Label) :
    CondC pts inBox lab ((pts.filter inBox).map fun x => (lab x, 1)) := by
  refine ⟨(pts.filter inBox).map fun x => (lab x, [x]), ?_, ?_, ?_⟩
  · first
    | (rw [List.map_map]
       all_goals rfl)
    | (rw [dsscCond_map_map_aux]
       all_goals rfl)
  · rw [flatten_singletons lab (pts.filter inBox)]
    all_goals (first | exact List.Perm.refl _ | exact dsscCond_perm_refl_aux _)
  · intro w hw x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hw
    rw [dsscCond_mem_singleton_aux hx]
    all_goals exact ancOrSelf_refl _

/-- **Thm-DSSC (iii), (C) is kept by any map that sends a label to an ancestor-or-self:** the record `(v, κ)` becomes
`(g v, κ)` and represents the same points. -/
theorem condC_map {pts : List X} {inBox : X → Bool} {lab : X → Label} {recs : List (Label × ℕ)}
    (hC : CondC pts inBox lab recs) (g : Label → Label) (hg : ∀ r ∈ recs, AncOrSelf (g r.1) r.1) :
    CondC pts inBox lab (recs.map fun r => (g r.1, r.2)) := by
  obtain ⟨W, rfl, hP, hA⟩ := hC
  refine ⟨W.map fun w => (g w.1, w.2), ?_, ?_, ?_⟩
  · first
    | (rw [List.map_map, List.map_map]
       all_goals rfl)
    | (rw [dsscCond_map_map_aux, dsscCond_map_map_aux]
       all_goals rfl)
  · have e : (W.map fun w => (g w.1, w.2)).map Prod.snd = W.map Prod.snd := by
      first
      | (rw [List.map_map]
         all_goals rfl)
      | (rw [dsscCond_map_map_aux]
         all_goals rfl)
    rw [e]
    exact hP
  · intro w hw x hx
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact ancOrSelf_trans (hg (w0.1, w0.2.length) (List.mem_map.mpr ⟨w0, hw0, rfl⟩)) (hA w0 hw0 x hx)

/-- **Thm-DSSC (iii), (C) for the pushforward to the leaves:** each point's record at the node `g (lab x)` at or above
its label, such as the leaf of `S` that contains it (the first round's records, returned before MinimiseLeaves). -/
theorem condC_leaves (pts : List X) (inBox : X → Bool) (lab : X → Label) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, AncOrSelf (g (lab x)) (lab x)) :
    CondC pts inBox lab ((pts.filter inBox).map fun x => (g (lab x), 1)) := by
  have h := condC_map (condC_depth pts inBox lab) g (fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact hg x hx)
  first
  | (rw [List.map_map] at h
     exact h)
  | (rw [dsscCond_map_map_aux] at h
     exact h)

/-- A count of the points satisfying `P`, when `P` agrees with one proposition `Q` on the whole list: all of them or
none (a helper for `yCount_witness`). -/
theorem sum_ind (P : X → Prop) (Q : Prop) :
    ∀ l : List X, (∀ x ∈ l, P x ↔ Q) → (l.map fun x => if P x then (1 : ℕ) else 0).sum = if Q then l.length else 0
  | [], _ => by
    by_cases hQ : Q
    · first
      | (simp [hQ]; done)
      | (rw [dsscCond_ite_pos_aux hQ]
         all_goals rfl)
    · first
      | (simp [hQ]; done)
      | (rw [dsscCond_ite_neg_aux hQ]
         all_goals rfl)
  | x :: l, h => by
    have hx := h x (List.Mem.head _)
    have ih := sum_ind P Q l (fun y hy => h y (List.Mem.tail _ hy))
    have e : ((x :: l).map fun y => if P y then (1 : ℕ) else 0).sum =
        (if P x then (1 : ℕ) else 0) + (l.map fun y => if P y then (1 : ℕ) else 0).sum := by
      first
      | (rw [List.map_cons, List.sum_cons]; done)
      | (simp only [List.map_cons, List.sum_cons]; done)
      | rfl
    have hlen : (x :: l).length = l.length + 1 := by
      first
      | rfl
      | exact List.length_cons ..
    rw [e, ih, hlen]
    by_cases hQ : Q
    · have hP : P x := hx.mpr hQ
      first
      | (simp [hQ, hP]; done)
      | (simp [hQ, hP]
         omega)
      | (rw [dsscCond_ite_pos_aux hP, dsscCond_ite_pos_aux hQ, dsscCond_ite_pos_aux hQ]
         all_goals omega)
    · have hP : ¬ P x := fun hP' => hQ (hx.mp hP')
      first
      | (simp [hQ, hP]; done)
      | (rw [dsscCond_ite_neg_aux hP, dsscCond_ite_neg_aux hQ, dsscCond_ite_neg_aux hQ]
         all_goals omega)

/-- Under (R) for the cells `cs`, the count `yCount` over a witness's records equals the count, over the points the
witness lists, of those whose label is in `InSet` (PathRefine's `inSet_record` for each record). -/
theorem yCount_witness (cs : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (lab : X → Label) :
    ∀ W : List (Label × List X), (∀ w ∈ W, ∀ c ∈ cs, ¬ IsAncestorOf w.1 c) →
      (∀ w ∈ W, ∀ x ∈ w.2, AncOrSelf w.1 (lab x)) →
      yCount cs f θ ϑ (W.map fun w => (w.1, w.2.length)) =
        (((W.map Prod.snd).flatten).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum
  | [], _, _ => by
    first
    | (simp [yCount_nil]; done)
    | exact yCount_nil cs f θ ϑ
  | w :: W, hR, hA => by
    have hw := sum_ind (fun x => InSet cs f θ ϑ (lab x)) (InSet cs f θ ϑ w.1) w.2
      (fun x hx => ProveDog.DecisionTheory.L1MDE.PathRefine.inSet_record f θ ϑ (hR w (List.Mem.head _))
        (hA w (List.Mem.head _) x hx))
    have ih := yCount_witness cs f θ ϑ lab W (fun v hv => hR v (List.Mem.tail _ hv))
      (fun v hv => hA v (List.Mem.tail _ hv))
    first
    | (rw [List.map_cons, List.map_cons, yCount_cons, List.flatten_cons, List.map_append, List.sum_append, hw, ih]
       all_goals rfl)
    | (have e1 : yCount cs f θ ϑ ((w :: W).map fun w => (w.1, w.2.length)) =
           (if InSet cs f θ ϑ w.1 then w.2.length else 0) + yCount cs f θ ϑ (W.map fun w => (w.1, w.2.length)) :=
         yCount_cons cs f θ ϑ (w.1, w.2.length) (W.map fun w => (w.1, w.2.length))
       have e2 : ((((w :: W).map Prod.snd).flatten).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum =
           (w.2.map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum +
             (((W.map Prod.snd).flatten).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum :=
         dsscCond_sum_map_append_aux (fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0) w.2
           ((W.map Prod.snd).flatten)
       rw [e1, e2, hw, ih])

/-- **Thm-DSSC (i)'s use of (C), with (R).** Under (C) and (R) (ThmExact's `hR` for the round's cells `cs`), the count
over the records (`yCount`, ThmExact's `seqCount`) is the number of validation points of the root box whose label lies
in `A_{θ,ϑ}` (`InSet`; PathRefine's `thm_dssc_i` identifies it with `f_ϑ < f_θ` there): each point is counted once. -/
theorem count_points {cs : List Label} (f : ι → Label → ℝ) (θ ϑ : ι) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} {recs : List (Label × ℕ)} (hC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) :
    yCount cs f θ ϑ recs = ((pts.filter inBox).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum := by
  obtain ⟨W, rfl, hP, hA⟩ := hC
  have h1 := yCount_witness cs f θ ϑ lab W
    (fun w hw => hR (w.1, w.2.length) (List.mem_map.mpr ⟨w, hw, rfl⟩)) hA
  have h2 : (((W.map Prod.snd).flatten).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum =
      ((pts.filter inBox).map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum := by
    first
    | exact (hP.map fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0).sum_eq
    | exact dsscCond_perm_sum_aux
        (dsscCond_perm_map_aux (fun x => if InSet cs f θ ϑ (lab x) then (1 : ℕ) else 0) hP)
  exact h1.trans h2

/-! ### The records of Thm-DSSC (iii) -/

/-- The depth-`D` validation labels have depth `D` and their distinct labels form an antichain. -/
theorem depth_records {D : ℕ} {pts : List X} {inBox : X → Bool} {lab : X → Label}
    (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) :
    (∀ r ∈ (pts.filter inBox).map (fun x => (lab x, 1)), r.1.length ≤ D) ∧
      ∀ a ∈ (pts.filter inBox).map (fun x => (lab x, 1)), ∀ b ∈ (pts.filter inBox).map (fun x => (lab x, 1)),
        AncOrSelf a.1 b.1 → a.1 = b.1 := by
  refine ⟨fun r hr => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact Nat.le_of_eq (hlab x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact eq_of_ancOrSelf_of_length_le hab (Nat.le_of_eq ((hlab y hy).trans (hlab x hx).symm))

/-- Their pushforward to the leaves of `S` has depth at most `D`, and distinct leaves are not nested. -/
theorem leaf_records {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, g (lab x) ∈ leavesOf S ∧ AncOrSelf (g (lab x)) (lab x)) :
    (∀ r ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)), r.1.length ≤ D) ∧
      ∀ a ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)),
        ∀ b ∈ (pts.filter inBox).map (fun x => (g (lab x), 1)), AncOrSelf a.1 b.1 → a.1 = b.1 := by
  refine ⟨fun r hr => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact Nat.le_trans (hg x hx).2.1 (Nat.le_of_eq (hlab x hx))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact leafOf_unique hS ((mem_leavesOf hS).mp (hg x hx).1) ((mem_leavesOf hS).mp (hg y hy).1) hab.2
      (truncate_of_le (Nat.le_refl _))

/-- **Thm-DSSC (iii), (C) and (S).** Let every depth-`D` validation label lie at or below a leaf `g (lab x)` of a paving
`S` (`s*`, or `π*_D` when (G) fails), and let the records be the depth-`D` labels or their pushforward to the leaves of
`S` (also the first round's records), spread over each round's partitions once each. Then (C) holds; every record
lies at or below a leaf of `S` (so (R) holds for every round, PathRefine's `thm_dssc_iii_R`); and after one sort per
partition, ThmExact's `hperm` and `hS` hold. -/
theorem thm_dssc_iii {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D) (g : Label → Label)
    (hg : ∀ x ∈ pts.filter inBox, g (lab x) ∈ leavesOf S ∧ AncOrSelf (g (lab x)) (lab x))
    {recs : List (Label × ℕ)} (hrecs : recs = (pts.filter inBox).map (fun x => (lab x, 1)) ∨
      recs = (pts.filter inBox).map (fun x => (g (lab x), 1)))
    (parts : R → List (List (Label × ℕ))) (hperm : ∀ Θ, (parts Θ).flatten.Perm recs) :
    CondC pts inBox lab recs ∧ (∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) ∧
      (∀ Θ, ((parts Θ).map (sortRecs D)).flatten.Perm recs) ∧
      ∀ Θ, ∀ p ∈ (parts Θ).map (sortRecs D), Sorted (p.map (·.1)) := by
  have key : CondC pts inBox lab recs ∧ (∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) ∧
      (∀ r ∈ recs, r.1.length ≤ D) ∧ ∀ a ∈ recs, ∀ b ∈ recs, AncOrSelf a.1 b.1 → a.1 = b.1 := by
    rcases hrecs with rfl | rfl
    · refine ⟨condC_depth pts inBox lab, fun r hr => ?_, depth_records hlab⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact ⟨g (lab x), (hg x hx).1, (hg x hx).2⟩
    · refine ⟨condC_leaves pts inBox lab g (fun x hx => (hg x hx).2), fun r hr => ?_, leaf_records hS hlab g hg⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact ⟨g (lab x), (hg x hx).1, ancOrSelf_refl _⟩
  obtain ⟨hC, hL, hD, hA⟩ := key
  exact ⟨hC, hL, thm_dssc_iii_S D parts recs hperm hD hA⟩

/-- **Thm-DSSC (iii), (R) in ThmExact's shape (cited).** Records at or below the leaves of `S` strictly contain no cell
of a round whose cells no leaf of `S` strictly contains: ThmExact's `hR`, by PathRefine's `condR_of_onLeaves`. Every
round's cells are such, with or without skipping and MinimiseLeaves (Lem-PathRefine (i), (iii): PathRefine's
`lem_pathRefine_i`, `lem_pathRefine_iii_keep`, composed in `thm_dssc_iii_R`). -/
theorem hR_of_records {S : Finset Label} {recs : List (Label × ℕ)}
    (hL : ∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) (cells : R → List Label)
    (hcells : ∀ Θ, ∀ c ∈ cells Θ, OnLeaves S c) : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x :=
  fun Θ r hr x hx => ProveDog.DecisionTheory.L1MDE.PathRefine.condR_of_onLeaves (hL r hr) (hcells Θ x hx)

end

end ProveDog.DecisionTheory.L1MDE.DSSCConditions

#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.sortRecs_perm
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.sorted_of_key
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.sortRecs_sorted
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.flatten_sort_perm
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.thm_dssc_iii_S
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.flatten_singletons
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.condC_depth
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.condC_map
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.condC_leaves
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.sum_ind
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.yCount_witness
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.count_points
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.depth_records
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.leaf_records
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.thm_dssc_iii
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCConditions.hR_of_records
