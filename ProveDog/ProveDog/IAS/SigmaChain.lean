/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SigmaChain
public import Mathlib.Order.Basic

/-!
# The sigma-chain (Dfn-SigmaChain): the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.SigmaChain (the three layers: definitions, statements, proofs). Of the three layers,
this is the proof layer. The definitions (`Stamped`, `stampFrom`, `commonsLe`, `commonsChain`, `eventsOf`) live in the
Defs layer, `ProveDogDefs.ProveDog.IAS.SigmaChain`, and the theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.IAS.SigmaChain`, which this module
never imports. It imports the Defs layer and the Statements layer's one Mathlib file. No earlier release module is
cited.

The law that checks Dfn-SigmaChain's definition, the claim
its Status makes (bb-v1.2.2 l.2235-2236): "This order keeps each Xi^(v,c) in its own order when timestamps do not
decrease along each agent's chain." There is no v4.32 source; the proof is new. Every hypothesis is the statement's own.

THE PROOF. Write `L` for the merge sort's input (every listed agent's chain, stamped by `stampFrom b 1`) and `c` for
`stampFrom a 1 (xi a)`, the chain of `a` stamped. `eventsOf a` is the events of the filter by emitter `a`
(`eventsOf_eq_aux`), and the events of `c` are `xi a` (`map_ev_stampFrom_aux`), so it suffices that the filter `M` of the
merge sort of `L` by emitter `a` is `c` (`filter_mergeSort_aux`). Both lists are pairwise in the irreflexive relation
"`commonsLe` holds and the two differ" and have the same members, and on those members the relation is asymmetric, so
they are equal (`eq_of_mem_iff_aux`, the uniqueness of a strictly sorted list, as Pavings' proof module has it):
- `M` is sorted by `commonsLe`: core's merge sort sorts along a total preorder (`mergeSort_sorted_aux`), and `commonsLe`
  is one, the lexicographic order on the key (timestamp, emitter, position) (`lex_total_aux`, `lex_trans_aux`, through
  `commonsLe_iff_aux`); a filter keeps it (`pairwise_filter_aux`).
- `M` is duplicate-free: `L` is, since the agents are (the statement's `hnd`) and the events of one stamped chain differ
  in position (`flatMap_nodup_aux`, `stampFrom_nodup_aux`); the merge sort is a permutation of `L` (core's
  `List.mergeSort_perm`), which keeps that (`perm_pairwise_ne_aux`).
- `c` is sorted by `commonsLe`: positions increase along it and, by the statement's `hmono`, timestamps do not decrease
  (`stampFrom_sorted_aux`); it is duplicate-free (`stampFrom_nodup_aux`).
- The members agree: a member of `L` lies in the stamped chain of a listed agent, which is its emitter; emitter `a`
  makes that chain `c`, and `a` is listed (the statement's `ha`) (`mem_flatMap_aux`, `mem_stampFrom_aux`).
- On `c`, `commonsLe` both ways forces equal positions (`lex_antisymm_aux`), and a position fixes the stamped event
  (`stampFrom_pos_inj_aux`).

The private helpers (suffix `_aux`) re-prove the list facts the built release modules re-prove, in Pavings' and
PathRefine's forms (membership in a cons, an append, a flat map, a filter; `Pairwise` along a cons, a conjunction, a
filter, an append; the uniqueness of a strictly sorted list), and the facts of `stampFrom`, `commonsLe` and `eventsOf`.
Outside names: Lean core's `List.mergeSort_perm`, `List.pairwise_mergeSort` (else its older name
`List.sorted_mergeSort`), `List.Perm.mem_iff`, `List.Perm.symm`, `List.Mem.head`, `List.Mem.tail`, `List.Pairwise.nil`,
`List.Pairwise.cons`, `List.nil_append`, `List.cons_append`, `List.map_cons`, `List.nodup_cons`, `Nat.le_total`,
`Nat.le_refl`, `Nat.le_trans`, `decide_eq_true`, `of_decide_eq_true`, `Bool.or_eq_true`, `Bool.and_eq_true`,
`decide_eq_true_eq`, `congrArg`, `absurd`; Mathlib's (Order.Basic) `lt_trichotomy`, `lt_trans`, `lt_irrefl`,
`lt_or_eq_of_le`, `lt_of_le_of_lt`. Tactics are Lean core's only.

Steps that may differ at the pin are written `first | <step> | <alternative>`, each alternative closing its goal on its
own: `filter_nil_aux`, `flatMap_nil_aux`, `flatMap_cons_aux`, `stampFrom_nil_aux`, `stampFrom_cons_aux` (`rfl` against
`simp`); `filter_cons_pos_aux` and `filter_cons_neg_aux` (core's `List.filter_cons_of_pos` / `_of_neg` against `simp`,
`List.filter_cons` with `if_pos` / `if_neg`, and `simp only [List.filter]`); `pairwise_cons_iff_aux` (the order of the
constructor's two fields); `nodup_cons_aux` (core's `List.nodup_cons` as a term, by `rw`, and through `Pairwise`);
`perm_pairwise_ne_aux` (core's `List.Perm.nodup_iff`, against `List.Nodup.perm`, against an induction on `List.Perm`);
`mergeSort_sorted_aux` (`List.pairwise_mergeSort` with and without `(le := le)` or `(l := L)`, against
`List.sorted_mergeSort`); `lt_or_eq_aux` (`lt_or_eq_of_le` against `lt_trichotomy`); `commonsLe_iff_aux` (`unfold` with a
`rw` chain of the Bool lemmas, against `simp only`, against `simp`); `commonsLe_total_aux` (`decide` against `cases`,
against `simp`, on `(!true) = true`); `map_ev_stampFrom_aux` (`rfl` against `simp` on the empty map); `eventsOf_eq_aux`
(`rfl` against `simp [eventsOf]` on the empty list); `eventsOf_cons_pos_aux` and `eventsOf_cons_neg_aux` (`simp [h]`
against `if_pos` / `if_neg`; core's `List.filterMap_cons_some` / `_none` with implicit, then explicit, arguments,
against `simp only [List.filterMap]`, against `rw [List.filterMap_cons]`, against `simp`); `filter_mergeSort_aux`
(`List.mergeSort_perm` with its arguments as `_ _`, given, and `..`); and the theorem's unfolding of `commonsChain`
(`rfl` against `unfold`). A `rw` whose goal the rewrite may already close ends with `all_goals`.

Labels such as Dfn-SigmaChain refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.SigmaChain

variable {Ev Agent Time : Type*} [LinearOrder Agent] [LinearOrder Time]

/-! ### Helpers (private): lists, re-proved -/

/-- Membership in a cons (core's `List.mem_cons`). -/
private theorem mem_cons_iff_aux {α : Type*} {x y : α} {l : List α} : x ∈ y :: l ↔ x = y ∨ x ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h' => exact Or.inr h'
  · rintro (h | h)
    · rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ h

private theorem not_mem_nil_aux {α : Type*} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

private theorem mem_append_iff_aux {α : Type*} (x : α) :
    ∀ (l₁ l₂ : List α), x ∈ l₁ ++ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
  | [], l₂ => by
    rw [List.nil_append]
    constructor
    · exact fun h => Or.inr h
    · rintro (h | h)
      · exact (not_mem_nil_aux h).elim
      · exact h
  | y :: l₁, l₂ => by
    rw [List.cons_append, mem_cons_iff_aux, mem_cons_iff_aux, mem_append_iff_aux x l₁ l₂]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private theorem flatMap_nil_aux {α β : Type*} (f : α → List β) : ([] : List α).flatMap f = [] := by
  first
  | rfl
  | (simp; done)

private theorem flatMap_cons_aux {α β : Type*} (f : α → List β) (x : α) (xs : List α) :
    (x :: xs).flatMap f = f x ++ xs.flatMap f := by
  first
  | rfl
  | (simp; done)

private theorem mem_flatMap_aux {α β : Type*} (f : α → List β) (v : β) : ∀ l : List α,
    v ∈ l.flatMap f ↔ ∃ x, x ∈ l ∧ v ∈ f x
  | [] => by
    rw [flatMap_nil_aux]
    constructor
    · intro h
      exact (not_mem_nil_aux h).elim
    · rintro ⟨x, hx, -⟩
      exact (not_mem_nil_aux hx).elim
  | y :: l => by
    rw [flatMap_cons_aux, mem_append_iff_aux, mem_flatMap_aux f v l]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨y, List.Mem.head _, h⟩
      · exact ⟨x, List.Mem.tail _ hx, h⟩
    · rintro ⟨x, hx, h⟩
      rcases mem_cons_iff_aux.mp hx with hxy | hx'
      · rw [hxy] at h
        exact Or.inl h
      · exact Or.inr ⟨x, hx', h⟩

private theorem filter_nil_aux {α : Type*} (q : α → Bool) : ([] : List α).filter q = [] := by
  first
  | rfl
  | (simp; done)

/-- `filter` on a cons whose head passes the test (core's `List.filter_cons_of_pos`). -/
private theorem filter_cons_pos_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : q a = true) :
    (a :: l).filter q = a :: l.filter q := by
  first
  | exact List.filter_cons_of_pos h
  | (simp [h]; done)
  | (rw [List.filter_cons, if_pos h]; done)
  | (simp only [List.filter, h]; done)

/-- `filter` on a cons whose head fails the test (core's `List.filter_cons_of_neg`). -/
private theorem filter_cons_neg_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : ¬ q a = true) :
    (a :: l).filter q = l.filter q := by
  have h' : q a = false := by
    cases hq : q a
    · rfl
    · exact absurd hq h
  first
  | exact List.filter_cons_of_neg h
  | (simp [h']; done)
  | (rw [List.filter_cons, if_neg h]; done)
  | (simp only [List.filter, h']; done)

private theorem mem_filter_aux {α : Type*} (q : α → Bool) (x : α) :
    ∀ l : List α, x ∈ l.filter q ↔ x ∈ l ∧ q x = true
  | [] => by
    rw [filter_nil_aux]
    constructor
    · intro h
      exact (not_mem_nil_aux h).elim
    · rintro ⟨h, -⟩
      exact (not_mem_nil_aux h).elim
  | y :: l => by
    by_cases hy : q y = true
    · rw [filter_cons_pos_aux q y l hy, mem_cons_iff_aux, mem_cons_iff_aux, mem_filter_aux q x l]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · refine ⟨Or.inl h, ?_⟩
          rw [h]
          exact hy
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h2⟩
    · rw [filter_cons_neg_aux q y l hy, mem_cons_iff_aux, mem_filter_aux q x l]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · rw [h] at h2
          exact absurd h2 hy
        · exact ⟨h, h2⟩

/-- `Pairwise` on a cons (the constructor's two fields, in either order of the pin). -/
private theorem pairwise_cons_iff_aux {α : Type*} {R : α → α → Prop} {a : α} {l : List α} :
    (a :: l).Pairwise R ↔ (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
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

/-- Two `Pairwise` facts make one of the conjunction. -/
private theorem pairwise_and_aux {α : Type*} {R S : α → α → Prop} :
    ∀ l : List α, l.Pairwise R → l.Pairwise S → l.Pairwise (fun a b => R a b ∧ S a b)
  | [], _, _ => List.Pairwise.nil
  | x :: l, hR, hS => by
    obtain ⟨r1, r2⟩ := pairwise_cons_iff_aux.mp hR
    obtain ⟨s1, s2⟩ := pairwise_cons_iff_aux.mp hS
    exact pairwise_cons_iff_aux.mpr ⟨fun b hb => ⟨r1 b hb, s1 b hb⟩, pairwise_and_aux l r2 s2⟩

/-- A filter keeps `Pairwise`. -/
private theorem pairwise_filter_aux {α : Type*} {R : α → α → Prop} (q : α → Bool) :
    ∀ l : List α, l.Pairwise R → (l.filter q).Pairwise R
  | [], _ => by
    rw [filter_nil_aux]
    exact List.Pairwise.nil
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    by_cases hq : q x = true
    · rw [filter_cons_pos_aux q x l hq]
      exact pairwise_cons_iff_aux.mpr
        ⟨fun b hb => h1 b ((mem_filter_aux q b l).mp hb).1, pairwise_filter_aux q l h2⟩
    · rw [filter_cons_neg_aux q x l hq]
      exact pairwise_filter_aux q l h2

/-- `Pairwise` along an append, from each part and every cross pair. -/
private theorem pairwise_append_aux {α : Type*} {R : α → α → Prop} :
    ∀ l₁ l₂ : List α, l₁.Pairwise R → l₂.Pairwise R → (∀ x ∈ l₁, ∀ y ∈ l₂, R x y) → (l₁ ++ l₂).Pairwise R
  | [], l₂, _, h₂, _ => by
    rw [List.nil_append]
    exact h₂
  | x :: l₁, l₂, h₁, h₂, h => by
    obtain ⟨a1, a2⟩ := pairwise_cons_iff_aux.mp h₁
    rw [List.cons_append]
    refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_,
      pairwise_append_aux l₁ l₂ a2 h₂ (fun u hu v hv => h u (List.Mem.tail _ hu) v hv)⟩
    rcases (mem_append_iff_aux y l₁ l₂).mp hy with hy' | hy'
    · exact a1 y hy'
    · exact h x (List.Mem.head _) y hy'

/-- Two lists pairwise in an irreflexive relation, asymmetric on the first's members, with the same members, are
equal (the uniqueness of a strictly sorted list, as Pavings' proof module has it). -/
private theorem eq_of_mem_iff_aux {α : Type*} {R : α → α → Prop} (hirr : ∀ x : α, ¬ R x x) :
    ∀ l₁ l₂ : List α, l₁.Pairwise R → l₂.Pairwise R →
      (∀ x y : α, x ∈ l₁ → y ∈ l₁ → R x y → R y x → False) → (∀ x : α, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, hm => (not_mem_nil_aux ((hm y).mpr (List.Mem.head _))).elim
  | x :: _, [], _, _, _, hm => (not_mem_nil_aux ((hm x).mp (List.Mem.head _))).elim
  | x :: t₁, y :: t₂, h₁, h₂, has, hm => by
    obtain ⟨a1, a2⟩ := pairwise_cons_iff_aux.mp h₁
    obtain ⟨b1, b2⟩ := pairwise_cons_iff_aux.mp h₂
    have hxy : x = y := by
      by_cases hxy : x = y
      · exact hxy
      · exfalso
        have hx : R y x := by
          rcases mem_cons_iff_aux.mp ((hm x).mp (List.Mem.head _)) with h | h
          · exact absurd h hxy
          · exact b1 x h
        have hy : R x y := by
          rcases mem_cons_iff_aux.mp ((hm y).mpr (List.Mem.head _)) with h | h
          · exact absurd h.symm hxy
          · exact a1 y h
        exact has x y (List.Mem.head _) ((hm y).mpr (List.Mem.head _)) hy hx
    subst hxy
    have ht : t₁ = t₂ := by
      refine eq_of_mem_iff_aux hirr t₁ t₂ a2 b2
        (fun u v hu hv => has u v (List.Mem.tail _ hu) (List.Mem.tail _ hv)) (fun z => ?_)
      constructor
      · intro hz
        rcases mem_cons_iff_aux.mp ((hm z).mp (List.Mem.tail _ hz)) with h | h
        · rw [h] at hz
          exact absurd (a1 x hz) (hirr x)
        · exact h
      · intro hz
        rcases mem_cons_iff_aux.mp ((hm z).mpr (List.Mem.tail _ hz)) with h | h
        · rw [h] at hz
          exact absurd (b1 x hz) (hirr x)
        · exact h
    rw [ht]

/-- A duplicate-free cons: its head is not in its tail, and its tail is duplicate-free (core's `List.nodup_cons`). -/
private theorem nodup_cons_aux {α : Type*} {b : α} {l : List α} (h : (b :: l).Nodup) : b ∉ l ∧ l.Nodup := by
  first
  | exact List.nodup_cons.mp h
  | (rw [List.nodup_cons] at h
     exact h)
  | (obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
     exact ⟨fun hb => h1 b hb rfl, h2⟩)

/-- A permutation keeps a list duplicate-free (core's `List.Perm.nodup_iff`, else `List.Nodup.perm`, else an induction
on the permutation). -/
private theorem perm_pairwise_ne_aux {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (h : l₁.Pairwise (fun x y => x ≠ y)) : l₂.Pairwise (fun x y => x ≠ y) := by
  first
  | exact hp.nodup_iff.mp h
  | exact List.Nodup.perm h hp
  | (revert h
     induction hp with
     | nil => exact fun _ => List.Pairwise.nil
     | cons x hp' ih =>
       intro h
       obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
       exact pairwise_cons_iff_aux.mpr ⟨fun y hy => h1 y (hp'.mem_iff.mpr hy), ih h2⟩
     | swap x y l =>
       intro h
       obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
       obtain ⟨h3, h4⟩ := pairwise_cons_iff_aux.mp h2
       refine pairwise_cons_iff_aux.mpr ⟨fun z hz => ?_, pairwise_cons_iff_aux.mpr ⟨fun z hz => ?_, h4⟩⟩
       · rcases mem_cons_iff_aux.mp hz with hz' | hz'
         · rw [hz']
           exact fun hxy => h1 x (List.Mem.head _) hxy.symm
         · exact h3 z hz'
       · exact h1 z (List.Mem.tail _ hz)
     | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h))

/-- Core's merge sort sorts along a total preorder (`List.pairwise_mergeSort`, earlier `List.sorted_mergeSort`; the
form of Pavings' proof module). -/
private theorem mergeSort_sorted_aux {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b : α, (!le a b) = true → le b a = true) (L : List α) :
    (L.mergeSort le).Pairwise (fun a b => le a b = true) := by
  have htot : ∀ a b : α, (le a b || le b a) = true := by
    intro a b
    cases h : le a b
    · exact htotal a b (by rw [h]; all_goals rfl)
    · rfl
  first
  | exact List.pairwise_mergeSort htrans htot L
  | exact List.pairwise_mergeSort (le := le) htrans htot L
  | exact List.pairwise_mergeSort (l := L) htrans htot
  | exact List.sorted_mergeSort htrans htotal L
  | exact List.sorted_mergeSort htrans htot L

/-! ### Helpers (private): the lexicographic key -/

/-- `a ≤ b` gives `a < b` or `a = b` (Mathlib's `lt_or_eq_of_le`, kept first, as PQThreshold's proof module). -/
private theorem lt_or_eq_aux {T : Type*} [LinearOrder T] {a b : T} (h : a ≤ b) : a < b ∨ a = b := by
  first
  | exact lt_or_eq_of_le h
  | (rcases lt_trichotomy a b with h' | h' | h'
     · exact Or.inl h'
     · exact Or.inr h'
     · exact absurd (lt_of_le_of_lt h h') (lt_irrefl a))

/-- The lexicographic order on (timestamp, emitter, position) is transitive. -/
private theorem lex_trans_aux {T A : Type*} [LinearOrder T] [LinearOrder A] {t1 t2 t3 : T} {e1 e2 e3 : A}
    {p1 p2 p3 : Nat}
    (h1 : t1 < t2 ∨ (t1 = t2 ∧ (e1 < e2 ∨ (e1 = e2 ∧ p1 ≤ p2))))
    (h2 : t2 < t3 ∨ (t2 = t3 ∧ (e2 < e3 ∨ (e2 = e3 ∧ p2 ≤ p3)))) :
    t1 < t3 ∨ (t1 = t3 ∧ (e1 < e3 ∨ (e1 = e3 ∧ p1 ≤ p3))) := by
  rcases h1 with h1 | ⟨rfl, h1⟩
  · rcases h2 with h2 | ⟨rfl, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl h2
    · refine Or.inr ⟨rfl, ?_⟩
      rcases h1 with h1 | ⟨rfl, h1⟩
      · rcases h2 with h2 | ⟨rfl, _⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl h1
      · rcases h2 with h2 | ⟨rfl, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, Nat.le_trans h1 h2⟩

/-- The lexicographic order on (timestamp, emitter, position) is total. -/
private theorem lex_total_aux {T A : Type*} [LinearOrder T] [LinearOrder A] (t1 t2 : T) (e1 e2 : A)
    (p1 p2 : Nat) :
    (t1 < t2 ∨ (t1 = t2 ∧ (e1 < e2 ∨ (e1 = e2 ∧ p1 ≤ p2)))) ∨
      (t2 < t1 ∨ (t2 = t1 ∧ (e2 < e1 ∨ (e2 = e1 ∧ p2 ≤ p1)))) := by
  rcases lt_trichotomy t1 t2 with ht | ht | ht
  · exact Or.inl (Or.inl ht)
  · rcases lt_trichotomy e1 e2 with he | he | he
    · exact Or.inl (Or.inr ⟨ht, Or.inl he⟩)
    · rcases Nat.le_total p1 p2 with hp | hp
      · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨he, hp⟩⟩)
      · exact Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨he.symm, hp⟩⟩)
    · exact Or.inr (Or.inr ⟨ht.symm, Or.inl he⟩)
  · exact Or.inr (Or.inl ht)

/-- Two keys each below the other have the same position. -/
private theorem lex_antisymm_aux {T A : Type*} [LinearOrder T] [LinearOrder A] {t1 t2 : T} {e1 e2 : A}
    {p1 p2 : Nat}
    (h1 : t1 < t2 ∨ (t1 = t2 ∧ (e1 < e2 ∨ (e1 = e2 ∧ p1 ≤ p2))))
    (h2 : t2 < t1 ∨ (t2 = t1 ∧ (e2 < e1 ∨ (e2 = e1 ∧ p2 ≤ p1)))) : p1 = p2 := by
  rcases h1 with h1 | ⟨ht, h1⟩
  · rcases h2 with h2 | ⟨ht, _⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl t1)
    · rw [ht] at h1
      exact absurd h1 (lt_irrefl t1)
  · rcases h2 with h2 | ⟨_, h2⟩
    · rw [ht] at h2
      exact absurd h2 (lt_irrefl t2)
    · rcases h1 with h1 | ⟨he, h1⟩
      · rcases h2 with h2 | ⟨he, _⟩
        · exact absurd (lt_trans h1 h2) (lt_irrefl e1)
        · rw [he] at h1
          exact absurd h1 (lt_irrefl e1)
      · rcases h2 with h2 | ⟨_, h2⟩
        · rw [he] at h2
          exact absurd h2 (lt_irrefl e2)
        · omega

/-! ### Helpers (private): `stampFrom` -/

private theorem stampFrom_nil_aux {A E : Type*} (a : A) (n : Nat) : stampFrom a n ([] : List E) = [] := by
  first
  | rfl
  | (simp [stampFrom]; done)

private theorem stampFrom_cons_aux {A E : Type*} (a : A) (n : Nat) (e : E) (es : List E) :
    stampFrom a n (e :: es) = Stamped.mk a n e :: stampFrom a (n + 1) es := by
  first
  | rfl
  | (simp [stampFrom]; done)

/-- A member of a stamped chain carries the chain's owner, a position at least the start, and one of its events. -/
private theorem mem_stampFrom_aux {A E : Type*} (a : A) :
    ∀ (n : Nat) (es : List E) (x : Stamped A E), x ∈ stampFrom a n es →
      x.emitter = a ∧ n ≤ x.pos ∧ x.ev ∈ es
  | _, [], _, hx => by
    rw [stampFrom_nil_aux] at hx
    exact (not_mem_nil_aux hx).elim
  | n, e :: es, x, hx => by
    rw [stampFrom_cons_aux] at hx
    rcases mem_cons_iff_aux.mp hx with hx' | hx'
    · rw [hx']
      exact ⟨rfl, Nat.le_refl n, List.Mem.head _⟩
    · obtain ⟨h1, h2, h3⟩ := mem_stampFrom_aux a (n + 1) es x hx'
      exact ⟨h1, by omega, List.Mem.tail _ h3⟩

/-- The events of a stamped chain differ (their positions do). -/
private theorem stampFrom_nodup_aux {A E : Type*} (a : A) :
    ∀ (n : Nat) (es : List E), (stampFrom a n es).Pairwise (fun x y => x ≠ y)
  | _, [] => by
    rw [stampFrom_nil_aux]
    exact List.Pairwise.nil
  | n, e :: es => by
    rw [stampFrom_cons_aux]
    refine pairwise_cons_iff_aux.mpr ⟨fun y hy hxy => ?_, stampFrom_nodup_aux a (n + 1) es⟩
    have h1 : n = y.pos := congrArg Stamped.pos hxy
    have h2 := (mem_stampFrom_aux a (n + 1) es y hy).2.1
    omega

/-- In a stamped chain, a position fixes the stamped event. -/
private theorem stampFrom_pos_inj_aux {A E : Type*} (a : A) :
    ∀ (n : Nat) (es : List E) (x y : Stamped A E), x ∈ stampFrom a n es → y ∈ stampFrom a n es →
      x.pos = y.pos → x = y
  | _, [], _, _, hx, _, _ => by
    rw [stampFrom_nil_aux] at hx
    exact (not_mem_nil_aux hx).elim
  | n, e :: es, x, y, hx, hy, hxy => by
    rw [stampFrom_cons_aux] at hx hy
    rcases mem_cons_iff_aux.mp hx with hx' | hx'
    · rcases mem_cons_iff_aux.mp hy with hy' | hy'
      · exact hx'.trans hy'.symm
      · have h1 : n = y.pos := (congrArg Stamped.pos hx').symm.trans hxy
        have h2 := (mem_stampFrom_aux a (n + 1) es y hy').2.1
        exact absurd h1 (by omega)
    · rcases mem_cons_iff_aux.mp hy with hy' | hy'
      · have h1 : x.pos = n := hxy.trans (congrArg Stamped.pos hy')
        have h2 := (mem_stampFrom_aux a (n + 1) es x hx').2.1
        exact absurd h1 (by omega)
      · exact stampFrom_pos_inj_aux a (n + 1) es x y hx' hy' hxy

/-- The events of a stamped chain are the chain. -/
private theorem map_ev_stampFrom_aux {A E : Type*} (a : A) :
    ∀ (n : Nat) (es : List E), (stampFrom a n es).map Stamped.ev = es
  | _, [] => by
    rw [stampFrom_nil_aux]
    all_goals (first | rfl | (simp; done))
  | n, e :: es => by
    rw [stampFrom_cons_aux, List.map_cons, map_ev_stampFrom_aux a (n + 1) es]
    all_goals rfl

/-- The stamped chains of a duplicate-free list of agents, joined, are duplicate-free. -/
private theorem flatMap_nodup_aux {A E : Type*} (xi : A → List E) : ∀ bs : List A, bs.Nodup →
    (bs.flatMap fun b => stampFrom b 1 (xi b)).Pairwise (fun x y => x ≠ y)
  | [], _ => by
    rw [flatMap_nil_aux]
    exact List.Pairwise.nil
  | b :: bs, hnd => by
    obtain ⟨hb, hbs⟩ := nodup_cons_aux hnd
    rw [flatMap_cons_aux]
    refine pairwise_append_aux _ _ (stampFrom_nodup_aux b 1 (xi b)) (flatMap_nodup_aux xi bs hbs) ?_
    intro x hx y hy hxy
    obtain ⟨c, hc, hyc⟩ := (mem_flatMap_aux _ y bs).mp hy
    have h1 : x.emitter = b := (mem_stampFrom_aux b 1 (xi b) x hx).1
    have h2 : y.emitter = c := (mem_stampFrom_aux c 1 (xi c) y hyc).1
    apply hb
    rw [← h1, hxy, h2]
    exact hc

/-! ### Helpers (private): `commonsLe`, `eventsOf` and the merge sort -/

/-- `commonsLe` is the lexicographic order on (timestamp, emitter, position). -/
private theorem commonsLe_iff_aux (ts : Ev → Time) (x y : Stamped Agent Ev) :
    commonsLe ts x y = true ↔
      (ts x.ev < ts y.ev ∨
        (ts x.ev = ts y.ev ∧ (x.emitter < y.emitter ∨ (x.emitter = y.emitter ∧ x.pos ≤ y.pos)))) := by
  first
  | (unfold commonsLe
     rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
       decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
     done)
  | (simp only [commonsLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; done)
  | (simp [commonsLe]; done)

private theorem commonsLe_trans_aux (ts : Ev → Time) (x y z : Stamped Agent Ev)
    (h1 : commonsLe ts x y = true) (h2 : commonsLe ts y z = true) : commonsLe ts x z = true :=
  (commonsLe_iff_aux ts x z).2
    (lex_trans_aux ((commonsLe_iff_aux ts x y).1 h1) ((commonsLe_iff_aux ts y z).1 h2))

private theorem commonsLe_total_aux (ts : Ev → Time) (x y : Stamped Agent Ev)
    (h : (!commonsLe ts x y) = true) : commonsLe ts y x = true := by
  have hn : ¬ commonsLe ts x y = true := by
    intro h'
    rw [h'] at h
    first
    | exact absurd h (by decide)
    | cases h
    | (simp at h; done)
  rcases lex_total_aux (ts x.ev) (ts y.ev) x.emitter y.emitter x.pos y.pos with h1 | h1
  · exact absurd ((commonsLe_iff_aux ts x y).2 h1) hn
  · exact (commonsLe_iff_aux ts y x).2 h1

/-- A stamped chain whose timestamps do not decrease is sorted by `commonsLe`. -/
private theorem stampFrom_sorted_aux (ts : Ev → Time) (a : Agent) :
    ∀ (n : Nat) (es : List Ev), es.Pairwise (fun e e' => ts e ≤ ts e') →
      (stampFrom a n es).Pairwise (fun x y => commonsLe ts x y = true)
  | _, [], _ => by
    rw [stampFrom_nil_aux]
    exact List.Pairwise.nil
  | n, e :: es, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    rw [stampFrom_cons_aux]
    refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, stampFrom_sorted_aux ts a (n + 1) es h2⟩
    obtain ⟨hye, hyp, hyev⟩ := mem_stampFrom_aux a (n + 1) es y hy
    have hn : n ≤ y.pos := by omega
    refine (commonsLe_iff_aux ts (Stamped.mk a n e) y).2 ?_
    rcases lt_or_eq_aux (h1 y.ev hyev) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inr ⟨hye.symm, hn⟩⟩

private theorem eventsOf_cons_pos_aux (a : Agent) (x : Stamped Agent Ev) (l : List (Stamped Agent Ev))
    (h : x.emitter = a) : eventsOf a (x :: l) = x.ev :: eventsOf a l := by
  have hf : (if x.emitter = a then some x.ev else none) = some x.ev := by
    first
    | (simp [h]; done)
    | exact if_pos h
  show List.filterMap (fun s : Stamped Agent Ev => if s.emitter = a then some s.ev else none) (x :: l) =
    x.ev :: List.filterMap (fun s : Stamped Agent Ev => if s.emitter = a then some s.ev else none) l
  first
  | exact List.filterMap_cons_some hf
  | exact List.filterMap_cons_some _ _ _ hf
  | (simp only [List.filterMap, hf]; done)
  | (rw [List.filterMap_cons, hf]; done)
  | (rw [List.filterMap_cons, hf]; rfl)
  | (simp [hf]; done)

private theorem eventsOf_cons_neg_aux (a : Agent) (x : Stamped Agent Ev) (l : List (Stamped Agent Ev))
    (h : ¬ x.emitter = a) : eventsOf a (x :: l) = eventsOf a l := by
  have hf : (if x.emitter = a then some x.ev else none) = none := by
    first
    | (simp [h]; done)
    | exact if_neg h
  show List.filterMap (fun s : Stamped Agent Ev => if s.emitter = a then some s.ev else none) (x :: l) =
    List.filterMap (fun s : Stamped Agent Ev => if s.emitter = a then some s.ev else none) l
  first
  | exact List.filterMap_cons_none hf
  | exact List.filterMap_cons_none _ _ _ hf
  | (simp only [List.filterMap, hf]; done)
  | (rw [List.filterMap_cons, hf]; done)
  | (rw [List.filterMap_cons, hf]; rfl)
  | (simp [hf]; done)

/-- The events one emitter contributes are the events of the filter by that emitter. -/
private theorem eventsOf_eq_aux (a : Agent) : ∀ l : List (Stamped Agent Ev),
    eventsOf a l = (l.filter (fun s => decide (s.emitter = a))).map Stamped.ev
  | [] => by
    first
    | rfl
    | (simp [eventsOf]; done)
  | x :: l => by
    by_cases h : x.emitter = a
    · rw [eventsOf_cons_pos_aux a x l h,
        filter_cons_pos_aux (fun s : Stamped Agent Ev => decide (s.emitter = a)) x l (decide_eq_true h),
        List.map_cons, eventsOf_eq_aux a l]
    · rw [eventsOf_cons_neg_aux a x l h,
        filter_cons_neg_aux (fun s : Stamped Agent Ev => decide (s.emitter = a)) x l
          (fun hq => h (of_decide_eq_true hq)),
        eventsOf_eq_aux a l]

/-- The filter by emitter `a` of the merge sort of a duplicate-free `L` is `c`, when `c` is strictly sorted by
`commonsLe`, has the members of `L` emitted by `a`, and `commonsLe` is antisymmetric on it. -/
private theorem filter_mergeSort_aux (ts : Ev → Time) (a : Agent) (L c : List (Stamped Agent Ev))
    (hL : L.Pairwise (fun x y => x ≠ y))
    (hmem : ∀ x, x ∈ c ↔ (x ∈ L ∧ x.emitter = a))
    (hc : c.Pairwise (fun x y => commonsLe ts x y = true ∧ x ≠ y))
    (hanti : ∀ x ∈ c, ∀ y ∈ c, commonsLe ts x y = true → commonsLe ts y x = true → x = y) :
    (L.mergeSort (commonsLe ts)).filter (fun s => decide (s.emitter = a)) = c := by
  have hperm : (L.mergeSort (commonsLe ts)).Perm L := by
    first
    | exact List.mergeSort_perm _ _
    | exact List.mergeSort_perm L (commonsLe ts)
    | exact List.mergeSort_perm ..
  have hS : (L.mergeSort (commonsLe ts)).Pairwise (fun x y => commonsLe ts x y = true) :=
    mergeSort_sorted_aux (commonsLe ts) (commonsLe_trans_aux ts) (commonsLe_total_aux ts) L
  have hN : (L.mergeSort (commonsLe ts)).Pairwise (fun x y => x ≠ y) :=
    perm_pairwise_ne_aux hperm.symm hL
  have hM : ((L.mergeSort (commonsLe ts)).filter (fun s => decide (s.emitter = a))).Pairwise
      (fun x y => commonsLe ts x y = true ∧ x ≠ y) :=
    pairwise_filter_aux _ _ (pairwise_and_aux _ hS hN)
  have hmemM : ∀ x, x ∈ (L.mergeSort (commonsLe ts)).filter (fun s => decide (s.emitter = a)) ↔ x ∈ c := by
    intro x
    rw [mem_filter_aux, hperm.mem_iff, hmem x]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, of_decide_eq_true h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, decide_eq_true h2⟩
  refine eq_of_mem_iff_aux (R := fun x y => commonsLe ts x y = true ∧ x ≠ y) (fun x h => h.2 rfl) _ _ hM hc
    ?_ hmemM
  intro x y hx hy hxy hyx
  exact hxy.2 (hanti x ((hmemM x).mp hx) y ((hmemM y).mp hy) hxy.1 hyx.1)

/-! ### The law -/

/-- **The commons order keeps each agent's order (Dfn-SigmaChain, its Status).** For a duplicate-free list of agents,
and a listed agent whose chain has timestamps that do not decrease along it, the events that agent contributes to
the commons sigma-chain are its own chain, in its own order. -/
theorem commonsChain_keeps_agent_order (ts : Ev → Time) (agents : List Agent) (xi : Agent → List Ev)
    (hnd : agents.Nodup) {a : Agent} (ha : a ∈ agents)
    (hmono : (xi a).Pairwise (fun e e' => ts e ≤ ts e')) :
    eventsOf a (commonsChain ts agents xi) = xi a := by
  -- the merge sort's input: every listed agent's chain, stamped
  have hchain : commonsChain ts agents xi =
      (agents.flatMap fun b => stampFrom b 1 (xi b)).mergeSort (commonsLe ts) := by
    first
    | rfl
    | (unfold commonsChain; rfl)
  -- it is duplicate-free
  have hL : (agents.flatMap fun b => stampFrom b 1 (xi b)).Pairwise (fun x y => x ≠ y) :=
    flatMap_nodup_aux xi agents hnd
  -- its members emitted by `a` are the members of `a`'s stamped chain
  have hmem : ∀ x, x ∈ stampFrom a 1 (xi a) ↔
      (x ∈ (agents.flatMap fun b => stampFrom b 1 (xi b)) ∧ x.emitter = a) := by
    intro x
    rw [mem_flatMap_aux]
    constructor
    · intro hx
      exact ⟨⟨a, ha, hx⟩, (mem_stampFrom_aux a 1 (xi a) x hx).1⟩
    · rintro ⟨⟨b, hb, hx⟩, hxa⟩
      have hba : b = a := (mem_stampFrom_aux b 1 (xi b) x hx).1.symm.trans hxa
      rw [← hba]
      exact hx
  -- `a`'s stamped chain is strictly sorted by `commonsLe` (here `hmono` is used)
  have hc : (stampFrom a 1 (xi a)).Pairwise (fun x y => commonsLe ts x y = true ∧ x ≠ y) :=
    pairwise_and_aux _ (stampFrom_sorted_aux ts a 1 (xi a) hmono) (stampFrom_nodup_aux a 1 (xi a))
  -- on it, `commonsLe` both ways is equality
  have hanti : ∀ x ∈ stampFrom a 1 (xi a), ∀ y ∈ stampFrom a 1 (xi a),
      commonsLe ts x y = true → commonsLe ts y x = true → x = y := by
    intro x hx y hy hxy hyx
    exact stampFrom_pos_inj_aux a 1 (xi a) x y hx hy
      (lex_antisymm_aux ((commonsLe_iff_aux ts x y).1 hxy) ((commonsLe_iff_aux ts y x).1 hyx))
  rw [hchain, eventsOf_eq_aux,
    filter_mergeSort_aux ts a (agents.flatMap fun b => stampFrom b 1 (xi b)) (stampFrom a 1 (xi a)) hL hmem hc
      hanti]
  all_goals exact map_ev_stampFrom_aux a 1 (xi a)

end ProveDog.IAS.SigmaChain

#print axioms ProveDog.IAS.SigmaChain.commonsChain_keeps_agent_order
