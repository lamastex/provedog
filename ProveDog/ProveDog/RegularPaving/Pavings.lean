/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.RegularPaving.Numbers
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountTables
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# L1 of the L1MDE spines, regular pavings as heap-code antichains: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Pavings. Of the
three layers (definitions, statements, proofs), this is the proof layer. The computable pavings (layer C: `lrKey`,
`sortLR`, `turnsLe`, `preLe`, `strictLeftOf`, `strictAncestors`, `codeSet`, `internalOf`, `Antichain`, `sortAntichain`,
`Paving`, `mkPaving`, `rootPaving`, `pavingOf`, `pavingLeaves`, `pavingUnion`, `rpUnion`, `valueAt`, `mrpOperate`,
`minimalCompletion`, `refines`, `searchWithin`, `subtreeAt`, `subtreeAtEvals`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Pavings`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Pavings`, which this module
never imports. It imports the Defs layers the Statements layer imports (and CountTables', for `truncateTo`), the proof
modules of Numbers (`codeDepth_enc`, `codeTurns_enc`, `isAncestorOrSelf_enc`, `valid_enc`, `childCode_enc`), Labels
(`enc_injective`, `dec_enc`, `enc_dec`, `bit_le_one`, `enc_pos`, `ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_iff`,
`ancOrSelf_iff_suffix`, `ancOrSelf_comparable`, `eq_of_ancOrSelf_of_length_le`, `truncate_truncate`, `lo_lt_hi`,
`strictLeft_iff_block`, `block_subset_of_ancOrSelf`, `strictLeft_same_depth`, `strictLeft_not_nested`,
`not_nested_total`, `leftRight_asymm`, `leftRight_trans`, `pairwise_or_of_mem`), CountTables (`truncateTo_enc`) and
ThresholdPaving (`mem_children`, `root_mem`, `mem_leavesOf`, `truncate_length_cons`), all cited under their Statements
names, never re-proved, and narrow Mathlib (the Statements' files; `Data.Rat.Floor`, `Tactic.Linarith` and
`Tactic.NormNum`, as Numbers' proof module imports them). Union's and SparseUnion's proof modules are not imported:
their definitions (`Antichain`, `Refines`, `UpVal`, `OpVal`, `InCl`, `Disj`, `IsMax`, `IsGap`, `Below`) are read
directly. Union's `union_monoid`, `refines_order` and `prop_union` are what `paving_eq_iff` and `pavingUnion_enc` carry
to C (the Statements' header); no proof here needs them.

How the proofs go:
- The left-right order (B3). `lrKey` of `enc p` is `lo D p / 2^D - 1` (rational arithmetic), so on non-nested labels
  the key order is the block order of Labels' `strictLeft_iff_block`. `strictLeftOf` is CountTables' `truncateTo` on
  encodings, so Labels' `IsStrictLeftOf` itself. `preLe` is the lexicographic order `turnsLe` on the root-first turns
  (Numbers' `codeTurns_enc`): a prefix (an ancestor, Labels' `ancOrSelf_iff_suffix`) comes first, and two non-nested
  labels fork at a first turn `x ≠ y` below a common node `j`, so they are ordered as `x :: j` and `y :: j`.
- Sorting (B2, B3). Core's `List.mergeSort` is a permutation (`List.mergeSort_perm`) and sorted for a total preorder
  (`List.pairwise_mergeSort`); `turnsLe` is one (reflexive, transitive, total, antisymmetric, proved here). On distinct
  non-nested labels a sorted list is strictly left-right sorted. In a `preLe`-sorted list of valid codes a node's
  descendants follow it (a lexicographic interval property), so the adjacent test of `firstNested` finds every nested
  pair. Two lists pairwise in an irreflexive asymmetric relation with the same members are equal (the uniqueness of the
  canonical forms).
- Pavings (B2, B3, B8). `codeSet` is strictly ascending and holds its input; `internalOk` on every node of a set of
  encodings is ancestor-closure (each node below the root has its parent, so every truncation by Labels' `drop`
  recursion); `strictAncestors` of `enc x` lists the `drop (k + 1) x`, the strict ancestors (`IsAncestorOf`). The leaves
  follow ThresholdPaving's `leavesOf` case by case (`mem_children`, `root_mem`) and form an antichain (a leaf below a
  leaf's parent would be internal).
- The sparse union (B3). The leaves at or below an element of `N` of the paving whose internal nodes are the strict
  ancestors of `N` are exactly `cl(N)` (Dfn-Closure, proved here for every finite `N`: the deepest element of `N` above
  a leaf is the gap's `a`). `valueAt` is a value of `f↑` by induction on the stored list, and `f↑` is functional on an
  antichain support (two supports above one cell are nested), which gives `mrpOperate`.
- Lem-Order (c) (B6). `searchWithin` returns the first index of a monotone predicate, by induction on the range; the
  first search's predicate is monotone by Labels' `leftRight_trans`, the second's on the first's tail because no label is
  a strict ancestor of `u`. Each search makes at most `k + 1` evaluations on a range of at most `2^k` indices, and
  Mathlib's `Nat.le_pow_clog` gives `N ≤ 2^⌈log₂ N⌉`.

The private helpers (suffix `_aux`) re-prove the list facts the built release modules re-prove (membership in a cons,
an append, a filter, a flat map; `Pairwise` along a cons, an implication, a conjunction, a map, a filter; `List.any`),
the `turnsLe` order, the label facts of the fork above, and the C bookkeeping of the definitions. Steps that may differ
at the pin are written `first | <step> | <alternative>`: the `if`/`dite` reductions (`simp [h]`, else core's
`if_pos`/`dif_pos`), `List.pairwise_mergeSort` (else its older name `List.sorted_mergeSort`), `List.Perm.nodup_iff`
(else `List.Nodup.perm`), `List.Pairwise.filter`, the rational division lemmas of `lrKey`
(`div_lt_div_iff_of_pos_right`, else `div_lt_div_right`), `List.range_succ_eq_map`, `Nat.le_pow_clog` (else
`Nat.clog_le_iff_le_pow`) and the `getD`/`getElem` reductions (`rfl`, else `simp`). Every hypothesis is the
statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Pavings

/-! ### Helpers (private): lists, re-proved -/

private theorem mem_cons_iff_aux {α : Type} {x y : α} {l : List α} : x ∈ y :: l ↔ x = y ∨ x ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h' => exact Or.inr h'
  · rintro (h | h)
    · rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ h

private theorem not_mem_nil_aux {α : Type} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

private theorem filter_cons_pos_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : Q a = true) :
    (a :: l).filter Q = a :: l.filter Q := by
  first
  | (simp [h]; done)
  | (rw [List.filter, h])
  | (simp only [List.filter, h])

private theorem filter_cons_neg_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : ¬ Q a = true) :
    (a :: l).filter Q = l.filter Q := by
  have h' : Q a = false := by
    cases hq : Q a
    · rfl
    · exact absurd hq h
  first
  | (simp [h']; done)
  | (rw [List.filter, h'])
  | (simp only [List.filter, h'])

private theorem mem_filter_aux {α : Type} (Q : α → Bool) (x : α) :
    ∀ l : List α, x ∈ l.filter Q ↔ x ∈ l ∧ Q x = true
  | [] => by
    constructor
    · intro h
      have h' : x ∈ ([] : List α) := h
      exact (not_mem_nil_aux h').elim
    · rintro ⟨h, -⟩
      exact (not_mem_nil_aux h).elim
  | y :: l => by
    by_cases hy : Q y = true
    · rw [filter_cons_pos_aux Q y l hy, mem_cons_iff_aux, mem_cons_iff_aux, mem_filter_aux Q x l]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · refine ⟨Or.inl h, ?_⟩
          rw [h]
          exact hy
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h2⟩
    · rw [filter_cons_neg_aux Q y l hy, mem_cons_iff_aux, mem_filter_aux Q x l]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · rw [h] at h2
          exact absurd h2 hy
        · exact ⟨h, h2⟩

private theorem mem_append_iff_aux {α : Type} (x : α) : ∀ (l₁ l₂ : List α), x ∈ l₁ ++ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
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

private theorem flatMap_cons_aux {α β : Type} (f : α → List β) (x : α) (xs : List α) :
    (x :: xs).flatMap f = f x ++ xs.flatMap f := by
  first
  | rfl
  | simp

private theorem mem_flatMap_aux {α β : Type} (f : α → List β) (v : β) : ∀ l : List α,
    v ∈ l.flatMap f ↔ ∃ x, x ∈ l ∧ v ∈ f x
  | [] => by
    constructor
    · intro h
      first
      | (have h' : v ∈ ([] : List β) := h
         exact (not_mem_nil_aux h').elim)
      | simp at h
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

/-- `Pairwise` on a cons (the constructor's two fields, in either order of the pin). -/
private theorem pairwise_cons_iff_aux {α : Type} {R : α → α → Prop} {a : α} {l : List α} :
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

/-- `Pairwise` along a weaker relation. -/
private theorem pairwise_imp_aux {α : Type} {R S : α → α → Prop} (H : ∀ a b : α, R a b → S a b) :
    ∀ l : List α, l.Pairwise R → l.Pairwise S
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    exact pairwise_cons_iff_aux.mpr ⟨fun b hb => H a b (h1 b hb), pairwise_imp_aux H l h2⟩

/-- `Pairwise` along a relation weaker on the list's members. -/
private theorem pairwise_imp_mem_aux {α : Type} {R S : α → α → Prop} :
    ∀ l : List α, (∀ a b : α, a ∈ l → b ∈ l → R a b → S a b) → l.Pairwise R → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | x :: l, H, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    refine pairwise_cons_iff_aux.mpr ⟨fun b hb => H x b (List.Mem.head _) (List.Mem.tail _ hb) (h1 b hb), ?_⟩
    exact pairwise_imp_mem_aux l (fun a b ha hb hr => H a b (List.Mem.tail _ ha) (List.Mem.tail _ hb) hr) h2

/-- Two `Pairwise` facts make one of the conjunction. -/
private theorem pairwise_and_aux {α : Type} {R S : α → α → Prop} :
    ∀ l : List α, l.Pairwise R → l.Pairwise S → l.Pairwise (fun a b => R a b ∧ S a b)
  | [], _, _ => List.Pairwise.nil
  | x :: l, hR, hS => by
    obtain ⟨r1, r2⟩ := pairwise_cons_iff_aux.mp hR
    obtain ⟨s1, s2⟩ := pairwise_cons_iff_aux.mp hS
    exact pairwise_cons_iff_aux.mpr ⟨fun b hb => ⟨r1 b hb, s1 b hb⟩, pairwise_and_aux l r2 s2⟩

/-- In a pairwise-related list, two distinct members are related one way or the other. -/
private theorem pairwise_mem_or_aux {α : Type} {R : α → α → Prop} :
    ∀ l : List α, l.Pairwise R → ∀ a b : α, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => (not_mem_nil_aux ha).elim
  | x :: l, h, a, b, ha, hb, hab => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    rcases mem_cons_iff_aux.mp ha with ha' | ha'
    · rcases mem_cons_iff_aux.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']
        exact Or.inl (h1 b hb')
    · rcases mem_cons_iff_aux.mp hb with hb' | hb'
      · rw [hb']
        exact Or.inr (h1 a ha')
      · exact pairwise_mem_or_aux l h2 a b ha' hb' hab

/-- A filter keeps `Pairwise`. -/
private theorem pairwise_filter_aux {α : Type} {R : α → α → Prop} (q : α → Bool) :
    ∀ l : List α, l.Pairwise R → (l.filter q).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    by_cases hq : q x = true
    · rw [filter_cons_pos_aux q x l hq]
      exact pairwise_cons_iff_aux.mpr
        ⟨fun b hb => h1 b ((mem_filter_aux q b l).mp hb).1, pairwise_filter_aux q l h2⟩
    · rw [filter_cons_neg_aux q x l hq]
      exact pairwise_filter_aux q l h2

/-- `Pairwise` along a map. -/
private theorem pairwise_map_aux {α β : Type} (f : α → β) {R : β → β → Prop} :
    ∀ l : List α, (l.map f).Pairwise R ↔ l.Pairwise (fun a b => R (f a) (f b))
  | [] => ⟨fun _ => List.Pairwise.nil, fun _ => List.Pairwise.nil⟩
  | x :: l => by
    rw [List.map_cons, pairwise_cons_iff_aux, pairwise_cons_iff_aux, pairwise_map_aux f l]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => h1 (f b) (List.mem_map.mpr ⟨b, hb, rfl⟩), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun c hc => ?_, h2⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact h1 b hb

/-- Two lists pairwise in an irreflexive relation, asymmetric on the first's members, with the same members, are
equal (the uniqueness of the canonical forms). -/
private theorem eq_of_mem_iff_aux {α : Type} {R : α → α → Prop} (hirr : ∀ x : α, ¬ R x x) :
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

/-! ### Helpers (private): `List.any`, `decide` and `if` -/

private theorem any_true_of_mem_aux {α : Type} (p : α → Bool) {x : α} (hp : p x = true) :
    ∀ l : List α, x ∈ l → l.any p = true
  | [], hx => (not_mem_nil_aux hx).elim
  | y :: l, hx => by
    show (p y || l.any p) = true
    rcases mem_cons_iff_aux.mp hx with hxy | hx'
    · rw [← hxy, hp]
      all_goals rfl
    · rw [any_true_of_mem_aux p hp l hx']
      all_goals (first | (cases p y <;> rfl) | exact Bool.or_true _ | simp)

private theorem any_false_aux {α : Type} (p : α → Bool) : ∀ l : List α, (∀ x ∈ l, p x = false) → l.any p = false
  | [], _ => rfl
  | y :: l, h => by
    show (p y || l.any p) = false
    rw [h y (List.Mem.head _), any_false_aux p l (fun x hx => h x (List.Mem.tail _ hx))]
    all_goals rfl

private theorem exists_of_any_true_aux {α : Type} (p : α → Bool) :
    ∀ l : List α, l.any p = true → ∃ x ∈ l, p x = true
  | [], h => by
    have h' : false = true := h
    cases h'
  | y :: l, h => by
    have h2 : (p y || l.any p) = true := h
    cases hy : p y
    · rw [hy] at h2
      obtain ⟨x, hx, hpx⟩ := exists_of_any_true_aux p l h2
      exact ⟨x, List.Mem.tail _ hx, hpx⟩
    · exact ⟨y, List.Mem.head _, hy⟩

private theorem any_iff_aux {α : Type} (p : α → Bool) (l : List α) : l.any p = true ↔ ∃ x ∈ l, p x = true :=
  ⟨exists_of_any_true_aux p l, fun ⟨_, hx, hpx⟩ => any_true_of_mem_aux p hpx l hx⟩

private theorem any_false_iff_aux {α : Type} (p : α → Bool) (l : List α) :
    l.any p = false ↔ ∀ x ∈ l, p x = false := by
  constructor
  · intro h x hx
    cases hpx : p x
    · rfl
    · rw [any_true_of_mem_aux p hpx l hx] at h
      cases h
  · exact any_false_aux p l

private theorem not_true_aux (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> decide

private theorem decide_false_aux {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by
  cases hd : decide p
  · rfl
  · rw [decide_eq_true_eq] at hd
    exact absurd hd h

private theorem decide_congr_aux {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_false_aux hp, decide_false_aux (fun hq => hp (h.mpr hq))]

private theorem ite_pos_aux {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  first
  | (simp [h]; done)
  | exact if_pos h

private theorem ite_neg_aux {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  first
  | (simp [h]; done)
  | exact if_neg h

/-! ### Helpers (private): heap codes and their labels -/

/-- A heap code is its value. -/
private theorem heapCode_ext_aux {a b : Numbers.HeapCode} (h : a.val = b.val) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have h' : a = b := h
  rw [h']

/-- A valid heap code is the encoding of its decoding (Labels' `enc_dec`). -/
private theorem code_eq_enc_dec_aux {v : Numbers.HeapCode} (hv : v.Valid) :
    v = Numbers.HeapCode.mk (Labels.enc (Labels.dec v.val)) := by
  obtain ⟨n⟩ := v
  have hn : 1 ≤ n := hv
  show Numbers.HeapCode.mk n = Numbers.HeapCode.mk (Labels.enc (Labels.dec n))
  rw [Labels.enc_dec n hn]

/-- Numbers' `codeDepth_enc`, with Labels' `depth` read as the length. -/
private theorem codeDepth_enc_aux (p : Labels.Label) :
    Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc p)) = p.length :=
  Numbers.codeDepth_enc p

/-- One label, one code (Labels' `enc_injective`). -/
private theorem enc_inj_aux {a b : Labels.Label}
    (h : Numbers.HeapCode.mk (Labels.enc a) = Numbers.HeapCode.mk (Labels.enc b)) : a = b :=
  Labels.enc_injective (congrArg Numbers.HeapCode.val h)

/-- The decoding of an encoding (Labels' `dec_enc`). -/
private theorem dec_mk_enc_aux (p : Labels.Label) : Labels.dec (Numbers.HeapCode.mk (Labels.enc p)).val = p :=
  Labels.dec_enc p

/-- Numbers' `isAncestorOrSelf_enc`, read as an equivalence. -/
private theorem isAnc_enc_iff_aux (a b : Labels.Label) :
    Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = true ↔
      Labels.AncOrSelf a b := by
  rw [Numbers.isAncestorOrSelf_enc, decide_eq_true_eq]

/-- Every code is at or above itself. -/
private theorem isAnc_self_aux (x : Numbers.HeapCode) : Numbers.isAncestorOrSelf x x = true := by
  first
  | (unfold Numbers.isAncestorOrSelf
     rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
     exact ⟨Nat.le_refl _, rfl⟩)
  | simp [Numbers.isAncestorOrSelf]

/-! ### Helpers (private): the lexicographic order `turnsLe` -/

private theorem turnsLe_nil_aux (ys : List Bool) : turnsLe [] ys = true := by
  cases ys <;> rfl

private theorem turnsLe_same_aux (x : Bool) (xs ys : List Bool) : turnsLe (x :: xs) (x :: ys) = turnsLe xs ys := by
  cases x <;> rfl

private theorem turnsLe_diff_aux {x y : Bool} (h : x ≠ y) (xs ys : List Bool) : turnsLe (x :: xs) (y :: ys) = y := by
  cases x <;> cases y <;> first | rfl | exact absurd rfl h

private theorem turnsLe_append_aux : ∀ xs t : List Bool, turnsLe xs (xs ++ t) = true
  | [], t => turnsLe_nil_aux t
  | x :: xs, t => by
    rw [List.cons_append, turnsLe_same_aux]
    exact turnsLe_append_aux xs t

private theorem turnsLe_common_aux : ∀ c xs ys : List Bool, turnsLe (c ++ xs) (c ++ ys) = turnsLe xs ys
  | [], _, _ => rfl
  | x :: c, xs, ys => by
    rw [List.cons_append, List.cons_append, turnsLe_same_aux]
    exact turnsLe_common_aux c xs ys

private theorem turnsLe_antisymm_aux : ∀ xs ys : List Bool, turnsLe xs ys = true → turnsLe ys xs = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by
    have h' : false = true := h
    cases h'
  | _ :: _, [], h, _ => by
    have h' : false = true := h
    cases h'
  | x :: xs, y :: ys, h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      rw [turnsLe_same_aux] at h1 h2
      rw [turnsLe_antisymm_aux xs ys h1 h2]
    · rw [turnsLe_diff_aux hxy] at h1
      rw [turnsLe_diff_aux (Ne.symm hxy)] at h2
      exact absurd (h2.trans h1.symm) hxy

private theorem turnsLe_trans_aux : ∀ xs ys zs : List Bool,
    turnsLe xs ys = true → turnsLe ys zs = true → turnsLe xs zs = true
  | [], _, _, _, _ => turnsLe_nil_aux _
  | _ :: _, [], _, h, _ => by
    have h' : false = true := h
    cases h'
  | _ :: _, _ :: _, [], _, h => by
    have h' : false = true := h
    cases h'
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      by_cases hyz : x = z
      · subst hyz
        rw [turnsLe_same_aux] at h1 h2 ⊢
        exact turnsLe_trans_aux xs ys zs h1 h2
      · rw [turnsLe_diff_aux hyz] at h2 ⊢
        exact h2
    · rw [turnsLe_diff_aux hxy] at h1
      by_cases hyz : y = z
      · subst hyz
        rw [turnsLe_diff_aux hxy]
        exact h1
      · rw [turnsLe_diff_aux hyz] at h2
        exact absurd (h1.trans h2.symm) hyz

private theorem turnsLe_total_aux : ∀ xs ys : List Bool, turnsLe xs ys = false → turnsLe ys xs = true
  | [], ys, h => by
    rw [turnsLe_nil_aux] at h
    cases h
  | _ :: _, [], _ => turnsLe_nil_aux _
  | x :: xs, y :: ys, h => by
    by_cases hxy : x = y
    · subst hxy
      rw [turnsLe_same_aux] at h ⊢
      exact turnsLe_total_aux xs ys h
    · rw [turnsLe_diff_aux hxy] at h
      rw [turnsLe_diff_aux (Ne.symm hxy)]
      cases x <;> cases y <;> first | rfl | exact absurd rfl hxy | exact absurd h (by decide)

/-- The lexicographic interval property: between a prefix of `zs` and `zs`, every list has that prefix. -/
private theorem turnsLe_interval_aux : ∀ xs ys zs : List Bool, turnsLe xs ys = true → turnsLe ys zs = true →
    (∃ t, xs ++ t = zs) → ∃ t, xs ++ t = ys
  | [], ys, _, _, _, _ => ⟨ys, rfl⟩
  | _ :: _, [], _, h, _, _ => by
    have h' : false = true := h
    cases h'
  | x :: xs, y :: ys, zs, h1, h2, ⟨t, ht⟩ => by
    rw [← ht, List.cons_append] at h2
    by_cases hxy : x = y
    · subst hxy
      rw [turnsLe_same_aux] at h1 h2
      obtain ⟨t', ht'⟩ := turnsLe_interval_aux xs ys (xs ++ t) h1 h2 ⟨t, rfl⟩
      exact ⟨t', by rw [List.cons_append, ht']⟩
    · rw [turnsLe_diff_aux hxy] at h1
      rw [turnsLe_diff_aux (Ne.symm hxy)] at h2
      exact absurd (h2.trans h1.symm) hxy

/-! ### Helpers (private): ancestry as a prefix of the root-first turns, and the fork of two labels -/

/-- `AncOrSelf` is the prefix relation on the reversed (root-first) labels (Labels' `ancOrSelf_iff_suffix`). -/
private theorem ancOrSelf_iff_rev_aux (a b : Labels.Label) :
    Labels.AncOrSelf a b ↔ ∃ t, a.reverse ++ t = b.reverse := by
  rw [Labels.ancOrSelf_iff_suffix]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (show ∃ t, t ++ a = b from h)
    refine ⟨t.reverse, ?_⟩
    rw [← ht, List.reverse_append]
  · rintro ⟨t, ht⟩
    have h2 := congrArg List.reverse ht
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse] at h2
    exact (show ∃ s, s ++ a = b from ⟨t.reverse, h2⟩)

/-- Two lists neither a prefix of the other fork: a common prefix, then two different entries. -/
private theorem fork_aux : ∀ ra rb : List Bool, ¬ (∃ t, ra ++ t = rb) → ¬ (∃ t, rb ++ t = ra) →
    ∃ (c : List Bool) (x y : Bool) (P Q : List Bool), x ≠ y ∧ ra = c ++ x :: P ∧ rb = c ++ y :: Q
  | [], rb, h1, _ => (h1 ⟨rb, rfl⟩).elim
  | x :: ra, [], _, h2 => (h2 ⟨x :: ra, rfl⟩).elim
  | x :: ra, y :: rb, h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨c, x', y', P, Q, hne, hP, hQ⟩ := fork_aux ra rb
        (fun ⟨t, ht⟩ => h1 ⟨t, by rw [List.cons_append, ht]⟩)
        (fun ⟨t, ht⟩ => h2 ⟨t, by rw [List.cons_append, ht]⟩)
      exact ⟨x :: c, x', y', P, Q, hne, by rw [hP, List.cons_append], by rw [hQ, List.cons_append]⟩
    · exact ⟨[], x, y, ra, rb, hxy, rfl, rfl⟩

/-- A fork read back on the label: the node `x :: c.reverse` is at or above it. -/
private theorem ancOrSelf_of_rev_aux {a : Labels.Label} {c P : List Bool} {x : Bool}
    (h : a.reverse = c ++ x :: P) : Labels.AncOrSelf (x :: c.reverse) a := by
  apply (ancOrSelf_iff_rev_aux _ _).mpr
  refine ⟨P, ?_⟩
  first
  | (rw [h, List.reverse_cons, List.reverse_reverse, List.append_assoc, List.singleton_append]; done)
  | simp [h]

/-- Below two cells in left-right order, every pair of cells is in that order (Labels' `strictLeft_iff_block`,
`block_subset_of_ancOrSelf`). -/
private theorem strictLeft_of_anc_aux {u v a b : Labels.Label} (h : Labels.IsStrictLeftOf u v)
    (hua : Labels.AncOrSelf u a) (hvb : Labels.AncOrSelf v b) : Labels.IsStrictLeftOf a b := by
  have hua' : u.length ≤ a.length ∧ Labels.truncate u.length a = u := hua
  have hvb' : v.length ≤ b.length ∧ Labels.truncate v.length b = v := hvb
  have ha : a.length ≤ a.length + b.length := Nat.le_add_right _ _
  have hb : b.length ≤ a.length + b.length := Nat.le_add_left _ _
  have h1 := (Labels.strictLeft_iff_block (show u.length ≤ a.length + b.length by omega)
    (show v.length ≤ a.length + b.length by omega)).mp h
  obtain ⟨h2, h3⟩ := Labels.block_subset_of_ancOrSelf ha hua
  obtain ⟨h4, h5⟩ := Labels.block_subset_of_ancOrSelf hb hvb
  apply (Labels.strictLeft_iff_block ha hb).mpr
  omega

/-- Two labels below the two children of one node are ordered as the children. -/
private theorem strictLeft_fork_aux {x y : Bool} (hxy : x ≠ y) {j a b : Labels.Label}
    (ha : Labels.AncOrSelf (x :: j) a) (hb : Labels.AncOrSelf (y :: j) b) :
    Labels.IsStrictLeftOf a b ↔ y = true := by
  have hft : Labels.IsStrictLeftOf (false :: j) (true :: j) :=
    (Labels.strictLeft_same_depth (a := false :: j) (b := true :: j) rfl).mpr
      (show 2 * Labels.enc j + 0 < 2 * Labels.enc j + 1 by omega)
  cases x <;> cases y
  · exact absurd rfl hxy
  · exact ⟨fun _ => rfl, fun _ => strictLeft_of_anc_aux hft ha hb⟩
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    exact absurd h (Labels.leftRight_asymm (strictLeft_of_anc_aux hft hb ha))
  · exact absurd rfl hxy

/-- `preLe` on encodings is `turnsLe` on the reversed labels (Numbers' `codeTurns_enc`). -/
private theorem preLe_turns_aux (p q : Labels.Label) :
    preLe (Numbers.HeapCode.mk (Labels.enc p)) (Numbers.HeapCode.mk (Labels.enc q)) = turnsLe p.reverse q.reverse := by
  show turnsLe (Numbers.codeTurns (Numbers.HeapCode.mk (Labels.enc p)))
    (Numbers.codeTurns (Numbers.HeapCode.mk (Labels.enc q))) = turnsLe p.reverse q.reverse
  rw [Numbers.codeTurns_enc, Numbers.codeTurns_enc]

/-- Division by a positive natural number keeps the strict order of natural numbers, read in `ℚ`. -/
private theorem nat_div_lt_aux (x y c : ℕ) (hc : 0 < c) :
    ((x : ℚ) / (c : ℚ) < (y : ℚ) / (c : ℚ)) ↔ x < y := by
  have hc' : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  first
  | (rw [div_lt_div_iff_of_pos_right hc', Nat.cast_lt]; done)
  | (rw [div_lt_div_right hc', Nat.cast_lt]; done)
  | (constructor
     · intro h
       have h2 := mul_lt_mul_of_pos_right h hc'
       rw [div_mul_cancel₀ _ (ne_of_gt hc'), div_mul_cancel₀ _ (ne_of_gt hc')] at h2
       exact_mod_cast h2
     · intro h
       exact div_lt_div_of_pos_right (by exact_mod_cast h) hc')

/-! ### The left-right order (Lem-Order (a), (b); Prop-Block) -/

/-- **B3, C = F: `lrKey` is the cell's lower end.** At any depth `D` at or below `p`, the key of the encoding of `p` is the
start `lo D p` of `p`'s dyadic block, scaled into `[0,1)`: `lo D p / 2^D - 1`. -/
theorem lrKey_enc (p : Labels.Label) {D : ℕ} (hD : p.length ≤ D) :
    lrKey (Numbers.HeapCode.mk (Labels.enc p)) = ((Labels.lo D p : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hD
  have hlo : Labels.lo (p.length + m) p = Labels.enc p * 2 ^ m := by
    show Labels.enc p * 2 ^ (p.length + m - p.length) = Labels.enc p * 2 ^ m
    rw [Nat.add_sub_cancel_left]
  have h2k : (2 : ℚ) ^ p.length ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  show ((((Labels.enc p : ℕ) : ℤ) - 2 ^ Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc p)) : ℤ) : ℚ) /
      ((2 ^ Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc p)) : ℕ) : ℚ) =
    ((Labels.lo (p.length + m) p : ℕ) : ℚ) / ((2 ^ (p.length + m) : ℕ) : ℚ) - 1
  rw [codeDepth_enc_aux, hlo]
  push_cast
  first
  | (rw [pow_add, mul_div_mul_right _ _ h2m, sub_div, div_self h2k]; done)
  | (simp only [pow_add, mul_div_mul_right _ _ h2m, sub_div, div_self h2k]; done)
  | (rw [pow_add, eq_sub_iff_add_eq, div_add_one h2k, sub_add_cancel, mul_div_mul_right _ _ h2m])

/-- **B3, C = F: the key orders disjoint cells** (Lem-Order (a)): on two labels neither of which is at or below the
other, the key of `a` is below that of `b` exactly when `a` is strictly left of `b`. -/
theorem lrKey_lt_iff {a b : Labels.Label} (hab : ¬ Labels.AncOrSelf a b) (hba : ¬ Labels.AncOrSelf b a) :
    lrKey (Numbers.HeapCode.mk (Labels.enc a)) < lrKey (Numbers.HeapCode.mk (Labels.enc b)) ↔
      Labels.IsStrictLeftOf a b := by
  have ha : a.length ≤ a.length + b.length := Nat.le_add_right _ _
  have hb : b.length ≤ a.length + b.length := Nat.le_add_left _ _
  rw [lrKey_enc a ha, lrKey_enc b hb, sub_lt_sub_iff_right, nat_div_lt_aux _ _ _ (Nat.two_pow_pos _)]
  constructor
  · intro h
    rcases Labels.not_nested_total hab hba with h1 | h1
    · exact h1
    · have h2 := (Labels.strictLeft_iff_block hb ha).mp h1
      have h3 := Labels.lo_lt_hi (a.length + b.length) b
      exfalso
      omega
  · intro h
    have h2 := (Labels.strictLeft_iff_block ha hb).mp h
    have h3 := Labels.lo_lt_hi (a.length + b.length) a
    omega

/-- Core's merge sort is a permutation (`List.mergeSort_perm`). -/
private theorem sortLR_perm_aux (L : List Numbers.HeapCode) : (sortLR L).Perm L :=
  List.mergeSort_perm _ _

/-- `sortLR` keeps the members. -/
private theorem mem_sortLR_aux (x : Numbers.HeapCode) (L : List Numbers.HeapCode) : x ∈ sortLR L ↔ x ∈ L :=
  (sortLR_perm_aux L).mem_iff

/-- Core's merge sort sorts along a total preorder (`List.pairwise_mergeSort`, earlier `List.sorted_mergeSort`). -/
private theorem mergeSort_sorted_aux (le : Numbers.HeapCode → Numbers.HeapCode → Bool)
    (htrans : ∀ a b c : Numbers.HeapCode, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b : Numbers.HeapCode, (!le a b) = true → le b a = true) (L : List Numbers.HeapCode) :
    (L.mergeSort le).Pairwise (fun a b => le a b = true) := by
  have htot : ∀ a b : Numbers.HeapCode, (le a b || le b a) = true := by
    intro a b
    cases h : le a b
    · exact htotal a b (by rw [h]; all_goals rfl)
    · rfl
  first
  | exact List.pairwise_mergeSort htrans htot L
  | exact List.pairwise_mergeSort (le := le) htrans htot L
  | exact List.sorted_mergeSort htrans htotal L

/-- `sortLR` sorts by the key. -/
private theorem sortLR_sorted_aux (L : List Numbers.HeapCode) :
    (sortLR L).Pairwise (fun a b => lrKey a ≤ lrKey b) := by
  have h := mergeSort_sorted_aux (fun (a b : Numbers.HeapCode) => decide (lrKey a ≤ lrKey b))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b h => decide_eq_true ((le_total (lrKey a) (lrKey b)).resolve_left
      (of_decide_eq_false ((not_true_aux _).mp h)))) L
  exact pairwise_imp_aux (R := fun (a b : Numbers.HeapCode) => decide (lrKey a ≤ lrKey b) = true)
    (fun a b hab => of_decide_eq_true hab) _ h

/-- `sortLR` of distinct encodings of pairwise non-nested labels is strictly left-right sorted (Lem-Order (b)). -/
private theorem sortLR_strict_aux (L : List Numbers.HeapCode) (hnd : L.Pairwise fun x y => x ≠ y)
    (henc : ∀ x ∈ L, ∃ p : Labels.Label, x = Numbers.HeapCode.mk (Labels.enc p))
    (hnn : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ Labels.AncOrSelf (Labels.dec x.val) (Labels.dec y.val)) :
    (sortLR L).Pairwise fun x y => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  have hperm := sortLR_perm_aux L
  have hndS : (sortLR L).Pairwise fun x y => x ≠ y := by
    first
    | exact hperm.nodup_iff.mpr hnd
    | exact List.Nodup.perm hnd hperm.symm
  refine pairwise_imp_mem_aux _ (fun x y hx hy hxy => ?_) (pairwise_and_aux _ (sortLR_sorted_aux L) hndS)
  have hx' : x ∈ L := hperm.mem_iff.mp hx
  have hy' : y ∈ L := hperm.mem_iff.mp hy
  have hne : x ≠ y := hxy.2
  have hle : lrKey x ≤ lrKey y := hxy.1
  obtain ⟨p, rfl⟩ := henc x hx'
  obtain ⟨q, rfl⟩ := henc y hy'
  have hpq := hnn _ hx' _ hy' hne
  have hqp := hnn _ hy' _ hx' (Ne.symm hne)
  rw [dec_mk_enc_aux, dec_mk_enc_aux] at hpq hqp ⊢
  rcases Labels.not_nested_total hpq hqp with h | h
  · exact h
  · exact absurd hle (not_le.mpr ((lrKey_lt_iff hqp hpq).mpr h))

/-- **B3, C = F: `sortLR` sorts an antichain** (Lem-Order (b): on an antichain the order is a lawful total order): on
labels pairwise not nested, `sortLR` of their encodings is a permutation of them, strictly left-right sorted. -/
theorem sortLR_enc (ls : List Labels.Label)
    (hls : ls.Pairwise fun (a b : Labels.Label) => ¬ Labels.AncOrSelf a b ∧ ¬ Labels.AncOrSelf b a) :
    (sortLR (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).Perm
        (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ∧
      (sortLR (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).Pairwise
        fun (x y : Numbers.HeapCode) => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  refine ⟨sortLR_perm_aux _, sortLR_strict_aux _ ?_ ?_ ?_⟩
  · refine (pairwise_map_aux (fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ls).mpr ?_
    exact pairwise_imp_aux
      (R := fun (a b : Labels.Label) => ¬ Labels.AncOrSelf a b ∧ ¬ Labels.AncOrSelf b a)
      (S := fun (a b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a) ≠ Numbers.HeapCode.mk (Labels.enc b))
      (fun a b h heq => h.1 (by rw [enc_inj_aux heq]; exact Labels.ancOrSelf_refl b)) ls hls
  · intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨p, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    have hpq : p ≠ q := fun h => hxy (by rw [h])
    rw [dec_mk_enc_aux, dec_mk_enc_aux]
    rcases Labels.pairwise_or_of_mem ls hls p q hp hq hpq with h | h
    · exact h.1
    · exact h.2

/-- **B3, C = F: the code's `isStrictLeftOf`.** `strictLeftOf` of two encodings decides Labels' `IsStrictLeftOf`. -/
theorem strictLeftOf_enc (a b : Labels.Label) :
    strictLeftOf (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) =
      decide (Labels.IsStrictLeftOf a b) := by
  unfold strictLeftOf
  rw [codeDepth_enc_aux, codeDepth_enc_aux, CountTables.truncateTo_enc, CountTables.truncateTo_enc]
  all_goals (first | rfl | exact decide_congr_aux Iff.rfl)

/-- **B3, C = F: the preorder order** (the Haskell's `comparePre`; Prop-Block (iv)): an ancestor-or-self comes first,
and on two labels neither of which is at or below the other, `a` comes first exactly when it is strictly left of `b`. -/
theorem preLe_enc (a b : Labels.Label) :
    (Labels.AncOrSelf a b → preLe (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = true) ∧
      (¬ Labels.AncOrSelf a b → ¬ Labels.AncOrSelf b a →
        (preLe (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = true ↔
          Labels.IsStrictLeftOf a b)) := by
  rw [preLe_turns_aux]
  refine ⟨fun h => ?_, fun hab hba => ?_⟩
  · obtain ⟨t, ht⟩ := (ancOrSelf_iff_rev_aux a b).mp h
    rw [← ht]
    exact turnsLe_append_aux _ _
  · have h1 : ¬ ∃ t, a.reverse ++ t = b.reverse := fun h => hab ((ancOrSelf_iff_rev_aux a b).mpr h)
    have h2 : ¬ ∃ t, b.reverse ++ t = a.reverse := fun h => hba ((ancOrSelf_iff_rev_aux b a).mpr h)
    obtain ⟨c, x, y, P, Q, hxy, hP, hQ⟩ := fork_aux a.reverse b.reverse h1 h2
    rw [hP, hQ, turnsLe_common_aux, turnsLe_diff_aux hxy]
    exact (strictLeft_fork_aux hxy (ancOrSelf_of_rev_aux hP) (ancOrSelf_of_rev_aux hQ)).symm

/-! ### Helpers (private): strict ancestors and sets of codes -/

private theorem strictAncestorsGo_le_aux {x : ℕ} (h : x ≤ 1) : strictAncestorsGo x = [] := by
  rw [strictAncestorsGo]
  first
  | (simp [h]; done)
  | exact dif_pos h

private theorem strictAncestorsGo_gt_aux {x : ℕ} (h : ¬ x ≤ 1) :
    strictAncestorsGo x = Numbers.HeapCode.mk (x / 2) :: strictAncestorsGo (x / 2) := by
  rw [strictAncestorsGo]
  first
  | (simp [h]; done)
  | exact dif_neg h

private theorem range_succ_map_aux {β : Type} (f : ℕ → β) (n : ℕ) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun k => f (k + 1)) := by
  first
  | (rw [List.range_succ_eq_map, List.map_cons, List.map_map]; done)
  | (rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl)
  | simp [List.range_succ_eq_map]

/-- The strict ancestors of `x` are its `drop (k + 1)`, `k < |x|` (Labels' `IsAncestorOf`). -/
private theorem mem_ancestors_iff_aux (x v : Labels.Label) :
    (∃ k, k < x.length ∧ v = Labels.ancestor (k + 1) x) ↔ Labels.IsAncestorOf v x := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hlen : (Labels.ancestor (k + 1) x).length = x.length - (k + 1) := by
      first
      | exact List.length_drop
      | exact List.length_drop _ _
      | simp [Labels.ancestor]
    refine ⟨by omega, ?_⟩
    show x.drop (x.length - (Labels.ancestor (k + 1) x).length) = Labels.ancestor (k + 1) x
    rw [hlen, show x.length - (x.length - (k + 1)) = k + 1 by omega]
    all_goals rfl
  · rintro ⟨hlt, htr⟩
    refine ⟨x.length - v.length - 1, by omega, ?_⟩
    have h1 : x.length - v.length - 1 + 1 = x.length - v.length := by omega
    show v = x.drop (x.length - v.length - 1 + 1)
    rw [h1]
    exact htr.symm

private theorem codeSetInsert_cons_aux (c d : Numbers.HeapCode) (ds : List Numbers.HeapCode) :
    codeSetInsert c (d :: ds) =
      if c.val < d.val then c :: d :: ds else if c.val = d.val then d :: ds else d :: codeSetInsert c ds := by
  first
  | rfl
  | simp only [codeSetInsert]

private theorem mem_codeSetInsert_aux (c x : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    x ∈ codeSetInsert c L ↔ x = c ∨ x ∈ L
  | [] => by
    show x ∈ [c] ↔ x = c ∨ x ∈ ([] : List Numbers.HeapCode)
    exact mem_cons_iff_aux
  | d :: ds => by
    rw [codeSetInsert_cons_aux]
    by_cases h1 : c.val < d.val
    · rw [ite_pos_aux h1, mem_cons_iff_aux]
    · rw [ite_neg_aux h1]
      by_cases h2 : c.val = d.val
      · rw [ite_pos_aux h2]
        have hcd : c = d := heapCode_ext_aux h2
        constructor
        · intro h
          exact Or.inr h
        · rintro (h | h)
          · rw [h, hcd]
            exact List.Mem.head _
          · exact h
      · rw [ite_neg_aux h2, mem_cons_iff_aux, mem_cons_iff_aux, mem_codeSetInsert_aux c x ds]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-- `codeSet` (`S.fromList`) holds exactly its input's codes. -/
private theorem mem_codeSet_aux (x : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    x ∈ codeSet L ↔ x ∈ L
  | [] => Iff.rfl
  | c :: cs => by
    show x ∈ codeSetInsert c (codeSet cs) ↔ x ∈ c :: cs
    rw [mem_codeSetInsert_aux, mem_codeSet_aux x cs, mem_cons_iff_aux]

private theorem codeSetInsert_sorted_aux (c : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    L.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) →
      (codeSetInsert c L).Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
  | [], _ => by
    show [c].Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
    exact pairwise_cons_iff_aux.mpr ⟨fun y hy => (not_mem_nil_aux hy).elim, List.Pairwise.nil⟩
  | d :: ds, hp => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hp
    rw [codeSetInsert_cons_aux]
    by_cases hlt : c.val < d.val
    · rw [ite_pos_aux hlt]
      refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, hp⟩
      show c.val < y.val
      rcases mem_cons_iff_aux.mp hy with h | h
      · rw [h]
        exact hlt
      · have h3 : d.val < y.val := h1 y h
        omega
    · rw [ite_neg_aux hlt]
      by_cases heq : c.val = d.val
      · rw [ite_pos_aux heq]
        exact hp
      · rw [ite_neg_aux heq]
        refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, codeSetInsert_sorted_aux c ds h2⟩
        show d.val < y.val
        rcases (mem_codeSetInsert_aux c y ds).mp hy with h | h
        · rw [h]
          omega
        · exact h1 y h

/-- `codeSet` is strictly ascending. -/
private theorem codeSet_sorted_aux : ∀ L : List Numbers.HeapCode,
    (codeSet L).Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
  | [] => List.Pairwise.nil
  | c :: cs => codeSetInsert_sorted_aux c (codeSet cs) (codeSet_sorted_aux cs)

/-- On a strictly ascending list, `codeSet` is the identity. -/
private theorem codeSet_of_sorted_aux : ∀ L : List Numbers.HeapCode,
    L.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) → codeSet L = L
  | [], _ => rfl
  | c :: cs, hp => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hp
    show codeSetInsert c (codeSet cs) = c :: cs
    rw [codeSet_of_sorted_aux cs h2]
    cases cs with
    | nil => rfl
    | cons d ds =>
      rw [codeSetInsert_cons_aux, ite_pos_aux (h1 d (List.Mem.head _))]

/-- `memCodes` (`S.member`) is membership. -/
private theorem memCodes_iff_aux (c : Numbers.HeapCode) (s : List Numbers.HeapCode) :
    memCodes c s = true ↔ c ∈ s := by
  constructor
  · intro h
    obtain ⟨d, hd, hdc⟩ := exists_of_any_true_aux (fun (d : Numbers.HeapCode) => d.val == c.val) s h
    have hdc' : d.val = c.val := beq_iff_eq.mp hdc
    rw [← heapCode_ext_aux hdc']
    exact hd
  · intro h
    exact any_true_of_mem_aux (fun (d : Numbers.HeapCode) => d.val == c.val) (beq_iff_eq.mpr rfl) s h

/-! ### Strict ancestors and internal nodes (Lem-Internal (v)) -/

/-- **B3, C = F: the strict ancestors.** The strict ancestors of the encoding of `x` are the encodings of Labels'
`ancestor (k + 1) x`, `k < |x|`: the parent first, the root last. -/
theorem strictAncestors_enc (x : Labels.Label) :
    strictAncestors (Numbers.HeapCode.mk (Labels.enc x)) =
      (List.range x.length).map fun (k : ℕ) => Numbers.HeapCode.mk (Labels.enc (Labels.ancestor (k + 1) x)) := by
  show strictAncestorsGo (Labels.enc x) = _
  induction x with
  | nil =>
    rw [strictAncestorsGo_le_aux (show Labels.enc [] ≤ 1 from Nat.le_refl 1)]
    all_goals rfl
  | cons b p ih =>
    have hp := Labels.enc_pos p
    have he : Labels.enc (b :: p) = 2 * Labels.enc p + Labels.bit b := rfl
    have hb : Labels.bit b ≤ 1 := Labels.bit_le_one b
    have hgt : ¬ Labels.enc (b :: p) ≤ 1 := by omega
    have hdiv : Labels.enc (b :: p) / 2 = Labels.enc p := by omega
    rw [strictAncestorsGo_gt_aux hgt, hdiv, ih, List.length_cons, range_succ_map_aux]
    all_goals rfl

/-- **B3, C = F: the internal nodes** (Lem-Internal (v): `I(s)` is the set of strict ancestors of the leaves): a code is
in `internalOf` of the encodings of `ls` exactly when it encodes a strict ancestor (Labels' `IsAncestorOf`) of a label of
`ls`. -/
theorem internalOf_enc (ls : List Labels.Label) (c : Numbers.HeapCode) :
    c ∈ internalOf (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ↔
      ∃ v : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc v) ∧ ∃ x ∈ ls, Labels.IsAncestorOf v x := by
  unfold internalOf
  rw [mem_codeSet_aux, mem_flatMap_aux]
  constructor
  · rintro ⟨y, hy, hc⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [strictAncestors_enc] at hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact ⟨Labels.ancestor (k + 1) x, rfl, x, hx, (mem_ancestors_iff_aux x _).mp ⟨k, List.mem_range.mp hk, rfl⟩⟩
  · rintro ⟨v, rfl, x, hx, hv⟩
    obtain ⟨k, hk, rfl⟩ := (mem_ancestors_iff_aux x v).mpr hv
    refine ⟨Numbers.HeapCode.mk (Labels.enc x), List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [strictAncestors_enc]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

/-! ### Helpers (private): the preorder sort and `firstNested` -/

private theorem pairwise_true_aux {α : Type} : ∀ l : List α, l.Pairwise (fun _ _ => True)
  | [] => List.Pairwise.nil
  | _ :: l => pairwise_cons_iff_aux.mpr ⟨fun _ _ => trivial, pairwise_true_aux l⟩

/-- `isAncestorOrSelf` of two encodings is `false` off `AncOrSelf`. -/
private theorem isAnc_enc_false_aux {a b : Labels.Label} (h : ¬ Labels.AncOrSelf a b) :
    Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = false := by
  rw [Numbers.isAncestorOrSelf_enc]
  exact decide_false_aux h

/-- A code at or above another, written `false`, is a different code. -/
private theorem ne_of_isAnc_false_aux {x y : Numbers.HeapCode} (h : Numbers.isAncestorOrSelf x y = false) : x ≠ y := by
  intro hxy
  rw [hxy, isAnc_self_aux] at h
  cases h

/-- On valid codes `preLe` is antisymmetric (`turnsLe_antisymm_aux`, Numbers' `codeTurns_enc`). -/
private theorem preLe_antisymm_aux {x y : Numbers.HeapCode} (hx : x.Valid) (hy : y.Valid)
    (h1 : preLe x y = true) (h2 : preLe y x = true) : x = y := by
  obtain ⟨p, rfl⟩ : ∃ p : Labels.Label, x = Numbers.HeapCode.mk (Labels.enc p) := ⟨_, code_eq_enc_dec_aux hx⟩
  obtain ⟨q, rfl⟩ : ∃ q : Labels.Label, y = Numbers.HeapCode.mk (Labels.enc q) := ⟨_, code_eq_enc_dec_aux hy⟩
  rw [preLe_turns_aux] at h1 h2
  have h4 := turnsLe_antisymm_aux _ _ h1 h2
  have h6 := congrArg List.reverse h4
  rw [List.reverse_reverse, List.reverse_reverse] at h6
  rw [h6]

/-- The preorder sort sorts (core's merge sort, `turnsLe` a total preorder). -/
private theorem sortPre_sorted_aux (cs : List Numbers.HeapCode) :
    (cs.mergeSort preLe).Pairwise (fun a b => preLe a b = true) :=
  mergeSort_sorted_aux preLe (fun _ _ _ h1 h2 => turnsLe_trans_aux _ _ _ h1 h2)
    (fun _ _ h => turnsLe_total_aux _ _ ((not_true_aux _).mp h)) cs

private theorem firstNested_cons_cons_aux (a b : Numbers.HeapCode) (r : List Numbers.HeapCode) :
    firstNested (a :: b :: r) =
      if Numbers.isAncestorOrSelf a b = true then some (a, b) else firstNested (b :: r) := by
  first
  | rfl
  | simp [firstNested]

/-- A refused pair is an adjacent pair of the list, nested. -/
private theorem firstNested_some_aux {p q : Numbers.HeapCode} {R : Numbers.HeapCode → Numbers.HeapCode → Prop} :
    ∀ L : List Numbers.HeapCode, firstNested L = some (p, q) → L.Pairwise R →
      R p q ∧ Numbers.isAncestorOrSelf p q = true ∧ p ∈ L ∧ q ∈ L
  | [], h, _ => by
    have h' : (none : Option (Numbers.HeapCode × Numbers.HeapCode)) = some (p, q) := h
    cases h'
  | [_], h, _ => by
    have h' : (none : Option (Numbers.HeapCode × Numbers.HeapCode)) = some (p, q) := h
    cases h'
  | a :: b :: r, h, hR => by
    rw [firstNested_cons_cons_aux] at h
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hR
    by_cases hab : Numbers.isAncestorOrSelf a b = true
    · rw [ite_pos_aux hab] at h
      injection h with h'
      injection h' with ha hb
      rw [← ha, ← hb]
      exact ⟨h1 b (List.Mem.head _), hab, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    · rw [ite_neg_aux hab] at h
      obtain ⟨hr, hpq, hp, hq⟩ := firstNested_some_aux (b :: r) h h2
      exact ⟨hr, hpq, List.Mem.tail _ hp, List.Mem.tail _ hq⟩

/-- A list with no nested ordered pair has no nested adjacent pair. -/
private theorem firstNested_of_pairwise_aux : ∀ L : List Numbers.HeapCode,
    L.Pairwise (fun x y => Numbers.isAncestorOrSelf x y = false) → firstNested L = none
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, h => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    have hab : ¬ Numbers.isAncestorOrSelf a b = true := by
      rw [h1 b (List.Mem.head _)]
      decide
    rw [firstNested_cons_cons_aux, ite_neg_aux hab]
    exact firstNested_of_pairwise_aux (b :: r) h2

/-- In a `preLe`-sorted list of valid codes with no nested adjacent pair, no two entries are nested: a node's
descendants follow it (the lexicographic interval property, `turnsLe_interval_aux`). -/
private theorem nonNested_of_sorted_aux : ∀ L : List Numbers.HeapCode, (∀ x ∈ L, x.Valid) →
    L.Pairwise (fun x y => preLe x y = true) → firstNested L = none →
    L.Pairwise (fun x y => Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false)
  | [], _, _, _ => List.Pairwise.nil
  | [_], _, _, _ => pairwise_cons_iff_aux.mpr ⟨fun _ hb => (not_mem_nil_aux hb).elim, List.Pairwise.nil⟩
  | a :: b :: r, hv, hs, hf => by
    obtain ⟨hs1, hs2⟩ := pairwise_cons_iff_aux.mp hs
    rw [firstNested_cons_cons_aux] at hf
    have hab : ¬ Numbers.isAncestorOrSelf a b = true := fun h => by
      rw [ite_pos_aux h] at hf
      cases hf
    rw [ite_neg_aux hab] at hf
    have ih := nonNested_of_sorted_aux (b :: r) (fun x hx => hv x (List.Mem.tail _ hx)) hs2 hf
    refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, ih⟩
    have hby : preLe b y = true ∨ y = b := by
      rcases mem_cons_iff_aux.mp hy with h | h
      · exact Or.inr h
      · exact Or.inl ((pairwise_cons_iff_aux.mp hs2).1 y h)
    have hay : preLe a y = true := hs1 y hy
    have hab' : preLe a b = true := hs1 b (List.Mem.head _)
    have hvy : y.Valid := hv y (List.Mem.tail _ hy)
    obtain ⟨pa, rfl⟩ : ∃ p : Labels.Label, a = Numbers.HeapCode.mk (Labels.enc p) :=
      ⟨_, code_eq_enc_dec_aux (hv a (List.Mem.head _))⟩
    obtain ⟨pb, rfl⟩ : ∃ p : Labels.Label, b = Numbers.HeapCode.mk (Labels.enc p) :=
      ⟨_, code_eq_enc_dec_aux (hv b (List.Mem.tail _ (List.Mem.head _)))⟩
    obtain ⟨py, rfl⟩ : ∃ p : Labels.Label, y = Numbers.HeapCode.mk (Labels.enc p) :=
      ⟨_, code_eq_enc_dec_aux hvy⟩
    rw [isAnc_enc_iff_aux] at hab
    rw [preLe_turns_aux] at hay hab'
    have c1 : ¬ Labels.AncOrSelf pa py := by
      intro h
      apply hab
      rcases hby with h2 | h2
      · rw [preLe_turns_aux] at h2
        exact (ancOrSelf_iff_rev_aux pa pb).mpr
          (turnsLe_interval_aux _ _ _ hab' h2 ((ancOrSelf_iff_rev_aux pa py).mp h))
      · rw [← enc_inj_aux h2]
        exact h
    refine ⟨isAnc_enc_false_aux c1, isAnc_enc_false_aux (fun h => c1 ?_)⟩
    have h3 : turnsLe py.reverse pa.reverse = true := by
      obtain ⟨t, ht⟩ := (ancOrSelf_iff_rev_aux py pa).mp h
      rw [← ht]
      exact turnsLe_append_aux _ _
    have h4 : pa.reverse = py.reverse := turnsLe_antisymm_aux _ _ hay h3
    have h5 := congrArg List.reverse h4
    rw [List.reverse_reverse, List.reverse_reverse] at h5
    rw [h5]
    exact Labels.ancOrSelf_refl py

private theorem sortAntichain_none_aux {cs : List Numbers.HeapCode}
    (hf : firstNested (cs.mergeSort preLe) = none) :
    sortAntichain cs = Except.ok (Antichain.mk (cs.mergeSort preLe)) := by
  first
  | (unfold sortAntichain; rw [hf]; done)
  | (unfold sortAntichain; rw [hf]; rfl)
  | (simp only [sortAntichain, hf]; done)
  | simp [sortAntichain, hf]

private theorem sortAntichain_some_aux {cs : List Numbers.HeapCode} {ab : Numbers.HeapCode × Numbers.HeapCode}
    (hf : firstNested (cs.mergeSort preLe) = some ab) : sortAntichain cs = Except.error ab := by
  first
  | (unfold sortAntichain; rw [hf]; done)
  | (unfold sortAntichain; rw [hf]; rfl)
  | (simp only [sortAntichain, hf]; done)
  | simp [sortAntichain, hf]

/-! ### Antichains: the smart constructor `sortAntichain` -/

/-- **B2: `sortAntichain`'s output is canonical**: on valid codes, an accepted list comes back canonical, a permutation
of itself. -/
theorem sortAntichain_spec {cs : List Numbers.HeapCode} (hv : ∀ c ∈ cs, c.Valid) {a : Antichain}
    (h : sortAntichain cs = Except.ok a) : a.Canonical ∧ a.cells.Perm cs := by
  cases hf : firstNested (cs.mergeSort preLe) with
  | some ab =>
    rw [sortAntichain_some_aux hf] at h
    cases h
  | none =>
    rw [sortAntichain_none_aux hf] at h
    injection h with h'
    subst h'
    have hperm : (cs.mergeSort preLe).Perm cs := List.mergeSort_perm _ _
    have hvS : ∀ c ∈ cs.mergeSort preLe, c.Valid := fun c hc => hv c (hperm.mem_iff.mp hc)
    refine ⟨⟨hvS, ?_⟩, hperm⟩
    exact pairwise_and_aux _ (sortPre_sorted_aux cs) (nonNested_of_sorted_aux _ hvS (sortPre_sorted_aux cs) hf)

/-- **B2**: `sortAntichain` fixes a canonical antichain. -/
theorem sortAntichain_of_canonical {a : Antichain} (ha : a.Canonical) : sortAntichain a.cells = Except.ok a := by
  obtain ⟨hv, hp⟩ := ha
  have hperm : (a.cells.mergeSort preLe).Perm a.cells := List.mergeSort_perm _ _
  have hS := sortPre_sorted_aux a.cells
  have hpC : a.cells.Pairwise fun x y => preLe x y = true ∧ x ≠ y :=
    pairwise_imp_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧
        Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false)
      (S := fun (x y : Numbers.HeapCode) => preLe x y = true ∧ x ≠ y)
      (fun x y h => ⟨h.1, ne_of_isAnc_false_aux h.2.1⟩) _ hp
  have hnd : a.cells.Pairwise fun x y => x ≠ y :=
    pairwise_imp_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧ x ≠ y) (fun x y h => h.2) _ hpC
  have hndS : (a.cells.mergeSort preLe).Pairwise fun x y => x ≠ y := by
    first
    | exact hperm.nodup_iff.mpr hnd
    | exact List.Nodup.perm hnd hperm.symm
  have hmS : ∀ x ∈ a.cells.mergeSort preLe, x.Valid := fun x hx => hv x (hperm.mem_iff.mp hx)
  have heq : a.cells.mergeSort preLe = a.cells :=
    eq_of_mem_iff_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧ x ≠ y) (fun x h => h.2 rfl) _ _
      (pairwise_and_aux _ hS hndS) hpC
      (fun x y hx hy h1 h2 => h1.2 (preLe_antisymm_aux (hmS x hx) (hmS y hy) h1.1 h2.1))
      (fun x => hperm.mem_iff)
  have hf : firstNested (a.cells.mergeSort preLe) = none := by
    rw [heq]
    exact firstNested_of_pairwise_aux _
      (pairwise_imp_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧
        Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false) (fun x y h => h.2.1) _ hp)
  rw [sortAntichain_none_aux hf, heq]
  all_goals (cases a; rfl)

/-- **B2: one canonical antichain per set of cells.** -/
theorem antichain_eq_iff {a b : Antichain} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ ∀ c : Numbers.HeapCode, c ∈ a.cells ↔ c ∈ b.cells := by
  constructor
  · intro h c
    rw [h]
  · intro h
    obtain ⟨hva, hpa⟩ := ha
    obtain ⟨_, hpb⟩ := hb
    have hl : a.cells = b.cells :=
      eq_of_mem_iff_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧
          Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false)
        (fun x hx => by
          have hx' : preLe x x = true ∧ Numbers.isAncestorOrSelf x x = false ∧
              Numbers.isAncestorOrSelf x x = false := hx
          exact ne_of_isAnc_false_aux hx'.2.1 rfl) _ _ hpa hpb
        (fun x y hx hy h1 h2 => by
          have h1' : preLe x y = true ∧ Numbers.isAncestorOrSelf x y = false ∧
              Numbers.isAncestorOrSelf y x = false := h1
          have h2' : preLe y x = true ∧ Numbers.isAncestorOrSelf y x = false ∧
              Numbers.isAncestorOrSelf x y = false := h2
          exact ne_of_isAnc_false_aux h1'.2.1 (preLe_antisymm_aux (hva x hx) (hva y hy) h1'.1 h2'.1)) h
    cases a
    cases b
    exact congrArg Antichain.mk hl

/-- **B5: `sortAntichain`'s refusal**: a refused pair `(a, b)` is two entries of the input, `a` at or above `b`. -/
theorem sortAntichain_error {cs : List Numbers.HeapCode} {a b : Numbers.HeapCode}
    (h : sortAntichain cs = Except.error (a, b)) : a ∈ cs ∧ b ∈ cs ∧ Numbers.isAncestorOrSelf a b = true := by
  have hperm : (cs.mergeSort preLe).Perm cs := List.mergeSort_perm _ _
  cases hf : firstNested (cs.mergeSort preLe) with
  | none =>
    rw [sortAntichain_none_aux hf] at h
    cases h
  | some ab =>
    rw [sortAntichain_some_aux hf] at h
    injection h with h'
    rw [h'] at hf
    obtain ⟨-, hab, ha, hb⟩ := firstNested_some_aux (R := fun _ _ => True) _ hf (pairwise_true_aux _)
    exact ⟨hperm.mem_iff.mp ha, hperm.mem_iff.mp hb, hab⟩

/-- **B8 and B3, C = F: `sortAntichain` accepts exactly the antichains.** On the encodings of `ls` it succeeds exactly
when the labels are distinct and form an antichain (Union's `Antichain`), and its cells are then strictly left-right
sorted (Lem-Order (b)). -/
theorem sortAntichain_enc (ls : List Labels.Label) :
    ((∃ a : Antichain,
        sortAntichain (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = Except.ok a) ↔
        ls.Nodup ∧ ProveDog.RegularPaving.Union.Antichain ls.toFinset) ∧
      ∀ a : Antichain,
        sortAntichain (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = Except.ok a →
          a.cells.Pairwise fun (x y : Numbers.HeapCode) =>
            Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  have henc : ∀ x ∈ ls.map (fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)),
      ∃ p ∈ ls, x = Numbers.HeapCode.mk (Labels.enc p) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨p, hp, rfl⟩
  have hvL : ∀ c ∈ ls.map (fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)), c.Valid := by
    intro c hc
    obtain ⟨p, _, rfl⟩ := henc c hc
    exact Numbers.valid_enc p
  refine ⟨⟨fun hex => ?_, fun hcond => ?_⟩, fun a h => ?_⟩
  · obtain ⟨a, h⟩ := hex
    obtain ⟨⟨_, hp⟩, hperm⟩ := sortAntichain_spec hvL h
    have hpC : a.cells.Pairwise fun x y => x ≠ y :=
      pairwise_imp_aux (R := fun (x y : Numbers.HeapCode) => preLe x y = true ∧
          Numbers.isAncestorOrSelf x y = false ∧ Numbers.isAncestorOrSelf y x = false)
        (fun x y h => ne_of_isAnc_false_aux h.2.1) _ hp
    have hndL : (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).Pairwise
        fun x y => x ≠ y := by
      first
      | exact hperm.nodup_iff.mp hpC
      | exact List.Nodup.perm hpC hperm
    refine ⟨?_, ?_⟩
    · have h2 := (pairwise_map_aux (fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ls).mp hndL
      exact pairwise_imp_aux (R := fun (x y : Labels.Label) => Numbers.HeapCode.mk (Labels.enc x) ≠
        Numbers.HeapCode.mk (Labels.enc y)) (S := fun (x y : Labels.Label) => x ≠ y)
        (fun x y h hxy => h (by rw [hxy])) ls h2
    · intro x hx y hy hxy
      have hx2 : x ∈ ls := List.mem_toFinset.mp hx
      have hy2 : y ∈ ls := List.mem_toFinset.mp hy
      by_cases hne : x = y
      · exact hne
      · exfalso
        have hx' : Numbers.HeapCode.mk (Labels.enc x) ∈ a.cells :=
          hperm.mem_iff.mpr (List.mem_map.mpr ⟨x, hx2, rfl⟩)
        have hy' : Numbers.HeapCode.mk (Labels.enc y) ∈ a.cells :=
          hperm.mem_iff.mpr (List.mem_map.mpr ⟨y, hy2, rfl⟩)
        have hcne : Numbers.HeapCode.mk (Labels.enc x) ≠ Numbers.HeapCode.mk (Labels.enc y) :=
          fun h => hne (enc_inj_aux h)
        have hxyT := (isAnc_enc_iff_aux x y).mpr hxy
        have h' : Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc x))
            (Numbers.HeapCode.mk (Labels.enc y)) = false := by
          rcases pairwise_mem_or_aux _ hp _ _ hx' hy' hcne with h | h
          · exact h.2.1
          · exact h.2.2
        rw [hxyT] at h'
        cases h'
  · obtain ⟨hnd, hac⟩ := hcond
    cases hf : firstNested ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).mergeSort preLe) with
    | none => exact ⟨_, sortAntichain_none_aux hf⟩
    | some ab =>
      exfalso
      obtain ⟨p, q⟩ := ab
      have hperm : ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).mergeSort preLe).Perm
          (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) := List.mergeSort_perm _ _
      have hndL : (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).Pairwise
          fun x y => x ≠ y :=
        (pairwise_map_aux (fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ls).mpr
          (pairwise_imp_aux (R := fun (x y : Labels.Label) => x ≠ y)
            (S := fun (x y : Labels.Label) => Numbers.HeapCode.mk (Labels.enc x) ≠ Numbers.HeapCode.mk (Labels.enc y))
            (fun x y h heq => h (enc_inj_aux heq)) ls hnd)
      have hndS : ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).mergeSort preLe).Pairwise
          fun x y => x ≠ y := by
        first
        | exact hperm.nodup_iff.mpr hndL
        | exact List.Nodup.perm hndL hperm.symm
      obtain ⟨hpq, hanc, hp, hq⟩ := firstNested_some_aux _ hf hndS
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hp)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hq)
      rw [isAnc_enc_iff_aux] at hanc
      exact hpq (by rw [hac x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hanc])
  · obtain ⟨⟨_, hp⟩, hperm⟩ := sortAntichain_spec hvL h
    refine pairwise_imp_mem_aux _ (fun x y hx hy hxy => ?_) hp
    obtain ⟨p, -, rfl⟩ := henc x (hperm.mem_iff.mp hx)
    obtain ⟨q, -, rfl⟩ := henc y (hperm.mem_iff.mp hy)
    have h1 : preLe (Numbers.HeapCode.mk (Labels.enc p)) (Numbers.HeapCode.mk (Labels.enc q)) = true := hxy.1
    have h2 : Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc p))
        (Numbers.HeapCode.mk (Labels.enc q)) = false := hxy.2.1
    have h3 : Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc q))
        (Numbers.HeapCode.mk (Labels.enc p)) = false := hxy.2.2
    have hpq : ¬ Labels.AncOrSelf p q := fun h => by
      rw [(isAnc_enc_iff_aux p q).mpr h] at h2
      cases h2
    have hqp : ¬ Labels.AncOrSelf q p := fun h => by
      rw [(isAnc_enc_iff_aux q p).mpr h] at h3
      cases h3
    show Labels.IsStrictLeftOf (Labels.dec (Numbers.HeapCode.mk (Labels.enc p)).val)
      (Labels.dec (Numbers.HeapCode.mk (Labels.enc q)).val)
    rw [dec_mk_enc_aux, dec_mk_enc_aux]
    exact ((preLe_enc p q).2 hpq hqp).mp h1

/-! ### Helpers (private): pavings by their internal nodes -/

/-- `internalOk` (`mkPaving`'s `ok`): the root, or a child of a node of the set. -/
private theorem internalOk_iff_aux (s : List Numbers.HeapCode) (c : Numbers.HeapCode) :
    internalOk s c = true ↔ c.val = 1 ∨ (1 < c.val ∧ Numbers.HeapCode.mk (c.val / 2) ∈ s) := by
  show (c.val == 1 || (decide (1 < c.val) && memCodes (Numbers.HeapCode.mk (c.val / 2)) s)) = true ↔ _
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, memCodes_iff_aux]

/-- A node passing `internalOk` is a valid code. -/
private theorem valid_of_ok_aux {s : List Numbers.HeapCode} {c : Numbers.HeapCode} (h : internalOk s c = true) :
    c.Valid := by
  show 1 ≤ c.val
  rcases (internalOk_iff_aux s c).mp h with h1 | ⟨h1, _⟩
  · omega
  · omega

private theorem not_false_aux (b : Bool) : (!b) = false ↔ b = true := by
  cases b <;> decide

/-- A set of encodings each passing `internalOk` is ancestor-closed (Lem-Internal (i)): a node below the root has its
parent, so every `drop`. -/
private theorem ancClosed_of_ok_aux {s : List Numbers.HeapCode} {P : Labels.Label → Prop}
    (hs : ∀ c ∈ s, internalOk s c = true)
    (hP : ∀ l : Labels.Label, P l ↔ Numbers.HeapCode.mk (Labels.enc l) ∈ s) : ThresholdPaving.AncClosed P := by
  have hpar : ∀ (b : Bool) (w : Labels.Label), P (b :: w) → P w := by
    intro b w h
    have h1 := (internalOk_iff_aux s _).mp (hs _ ((hP _).mp h))
    have he : Labels.enc (b :: w) = 2 * Labels.enc w + Labels.bit b := rfl
    have hw := Labels.enc_pos w
    have hb := Labels.bit_le_one b
    rcases h1 with h1 | ⟨_, h1⟩
    · exfalso
      have h2 : Labels.enc (b :: w) = 1 := h1
      omega
    · apply (hP w).mpr
      have h3 : Labels.enc (b :: w) / 2 = Labels.enc w := by omega
      have h4 : Numbers.HeapCode.mk (Labels.enc w) =
          Numbers.HeapCode.mk ((Numbers.HeapCode.mk (Labels.enc (b :: w))).val / 2) := by
        show Numbers.HeapCode.mk (Labels.enc w) = Numbers.HeapCode.mk (Labels.enc (b :: w) / 2)
        rw [h3]
      rw [h4]
      exact h1
  have hdrop : ∀ (n : ℕ) (u : Labels.Label), P u → P (u.drop n) := by
    intro n
    induction n with
    | zero =>
      intro u h
      exact h
    | succ n ih =>
      intro u h
      cases u with
      | nil => exact h
      | cons b w => exact ih w (hpar b w h)
  intro k u h
  exact hdrop _ u h

/-- An ancestor-closed set of encodings passes `internalOk` at each node. -/
private theorem ok_of_ancClosed_aux {s : List Numbers.HeapCode} {P : Labels.Label → Prop}
    (hA : ThresholdPaving.AncClosed P)
    (hP : ∀ c : Numbers.HeapCode, c ∈ s ↔ ∃ l, P l ∧ c = Numbers.HeapCode.mk (Labels.enc l)) :
    ∀ c ∈ s, internalOk s c = true := by
  intro c hc
  obtain ⟨l, hl, rfl⟩ := (hP c).mp hc
  apply (internalOk_iff_aux s _).mpr
  cases l with
  | nil => exact Or.inl rfl
  | cons b w =>
    have hw0 := Labels.enc_pos w
    have hb := Labels.bit_le_one b
    refine Or.inr ⟨show 1 < 2 * Labels.enc w + Labels.bit b by omega, ?_⟩
    have hw : P w := by
      have h1 := hA w.length (b :: w) hl
      rwa [ThresholdPaving.truncate_length_cons] at h1
    have h3 : Numbers.HeapCode.mk ((Numbers.HeapCode.mk (Labels.enc (b :: w))).val / 2) =
        Numbers.HeapCode.mk (Labels.enc w) := by
      show Numbers.HeapCode.mk ((2 * Labels.enc w + Labels.bit b) / 2) = Numbers.HeapCode.mk (Labels.enc w)
      rw [show (2 * Labels.enc w + Labels.bit b) / 2 = Labels.enc w by omega]
    rw [h3]
    exact (hP _).mpr ⟨w, hw, rfl⟩

/-- The children of a strictly ascending list of codes, in order, ascend strictly. -/
private theorem childCode_val_aux (v : Numbers.HeapCode) (b : Bool) :
    2 * v.val ≤ (Numbers.childCode v b).val ∧ (Numbers.childCode v b).val ≤ 2 * v.val + 1 := by
  cases b
  · show 2 * v.val ≤ 2 * v.val + 0 ∧ 2 * v.val + 0 ≤ 2 * v.val + 1
    omega
  · show 2 * v.val ≤ 2 * v.val + 1 ∧ 2 * v.val + 1 ≤ 2 * v.val + 1
    omega

private theorem children_sorted_aux : ∀ s : List Numbers.HeapCode,
    s.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) →
    (s.flatMap fun (u : Numbers.HeapCode) => [Numbers.childCode u false, Numbers.childCode u true]).Pairwise
      (fun (x y : Numbers.HeapCode) => x.val < y.val)
  | [], _ => List.Pairwise.nil
  | u :: s, hs => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hs
    have ih := children_sorted_aux s h2
    have hrest : ∀ y ∈ s.flatMap (fun (v : Numbers.HeapCode) => [Numbers.childCode v false, Numbers.childCode v true]),
        2 * u.val + 1 < y.val := by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := (mem_flatMap_aux _ y s).mp hy
      have huv : u.val < v.val := h1 v hv
      rcases mem_cons_iff_aux.mp hyv with h | h
      · rw [h]
        have := childCode_val_aux v false
        omega
      · rcases mem_cons_iff_aux.mp h with h' | h'
        · rw [h']
          have := childCode_val_aux v true
          omega
        · exact (not_mem_nil_aux h').elim
    rw [flatMap_cons_aux, List.cons_append, List.cons_append, List.nil_append]
    have hc1 := childCode_val_aux u true
    refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, ih⟩⟩
    · show (Numbers.childCode u false).val < y.val
      rcases mem_cons_iff_aux.mp hy with h | h
      · rw [h]
        show 2 * u.val + 0 < 2 * u.val + 1
        omega
      · have := hrest y h
        have := childCode_val_aux u false
        omega
    · show (Numbers.childCode u true).val < y.val
      have := hrest y hy
      omega

private theorem pavingLeaves_nil_aux : pavingLeaves (Paving.mk []) = [Numbers.rootCode] := by
  first
  | rfl
  | simp [pavingLeaves]

private theorem pavingLeaves_cons_aux (x : Numbers.HeapCode) (xs : List Numbers.HeapCode) :
    pavingLeaves (Paving.mk (x :: xs)) =
      sortLR
        (((x :: xs).flatMap fun (u : Numbers.HeapCode) => [Numbers.childCode u false, Numbers.childCode u true]).filter
          fun (c : Numbers.HeapCode) => !(memCodes c (x :: xs))) := by
  first
  | rfl
  | simp [pavingLeaves]

/-- The leaves of a paving with internal nodes: the children of the internal nodes that are not internal. -/
private theorem mem_pavingLeaves_cons_aux (x : Numbers.HeapCode) (xs : List Numbers.HeapCode) (c : Numbers.HeapCode) :
    c ∈ pavingLeaves (Paving.mk (x :: xs)) ↔
      (∃ u ∈ x :: xs, ∃ b : Bool, c = Numbers.childCode u b) ∧ c ∉ x :: xs := by
  rw [pavingLeaves_cons_aux, mem_sortLR_aux, mem_filter_aux, mem_flatMap_aux]
  constructor
  · rintro ⟨⟨u, hu, hc⟩, hq⟩
    refine ⟨⟨u, hu, ?_⟩, ?_⟩
    · rcases mem_cons_iff_aux.mp hc with h | h
      · exact ⟨false, h⟩
      · rcases mem_cons_iff_aux.mp h with h' | h'
        · exact ⟨true, h'⟩
        · exact (not_mem_nil_aux h').elim
    · intro hmem
      have h1 : memCodes c (x :: xs) = true := (memCodes_iff_aux c _).mpr hmem
      have h2 : (!(memCodes c (x :: xs))) = true := hq
      rw [h1] at h2
      exact absurd h2 (by decide)
  · rintro ⟨⟨u, hu, b, hc⟩, hnot⟩
    refine ⟨⟨u, hu, ?_⟩, ?_⟩
    · cases b
      · rw [hc]
        exact List.Mem.head _
      · rw [hc]
        exact List.Mem.tail _ (List.Mem.head _)
    · have h1 : memCodes c (x :: xs) = false := by
        cases h : memCodes c (x :: xs)
        · rfl
        · exact absurd ((memCodes_iff_aux c _).mp h) hnot
      show (!(memCodes c (x :: xs))) = true
      rw [h1]
      all_goals rfl

/-- C = F for the leaves, for any list of codes encoding an ancestor-closed finite set (ThresholdPaving's `leavesOf`, by
its two cases; `mem_children`, `root_mem`). -/
private theorem leaves_enc_aux {i : List Numbers.HeapCode} {I : Finset Labels.Label}
    (hI : ThresholdPaving.AncClosed (· ∈ I))
    (hiI : ∀ c : Numbers.HeapCode, c ∈ i ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l)) (c : Numbers.HeapCode) :
    c ∈ pavingLeaves (Paving.mk i) ↔ ∃ l ∈ ThresholdPaving.leavesOf I, c = Numbers.HeapCode.mk (Labels.enc l) := by
  cases i with
  | nil =>
    have hI0 : ([] : Labels.Label) ∉ I := fun h0 => not_mem_nil_aux ((hiI _).mpr ⟨[], h0, rfl⟩)
    have hL : ThresholdPaving.leavesOf I = {[]} := by
      unfold ThresholdPaving.leavesOf
      rw [ite_neg_aux hI0]
    rw [pavingLeaves_nil_aux, hL]
    constructor
    · intro h
      rcases mem_cons_iff_aux.mp h with h' | h'
      · exact ⟨[], Finset.mem_singleton.2 rfl, h'⟩
      · exact (not_mem_nil_aux h').elim
    · rintro ⟨l, hl, rfl⟩
      rw [Finset.mem_singleton.1 hl]
      exact List.Mem.head _
  | cons x xs =>
    obtain ⟨l0, hl0, _⟩ := (hiI x).mp (List.Mem.head _)
    have hroot : ([] : Labels.Label) ∈ I := ThresholdPaving.root_mem hI hl0
    have hL : ThresholdPaving.leavesOf I = ThresholdPaving.children I \ I := by
      unfold ThresholdPaving.leavesOf
      rw [ite_pos_aux hroot]
    rw [mem_pavingLeaves_cons_aux, hL]
    constructor
    · rintro ⟨⟨u, hu, b, rfl⟩, hnot⟩
      obtain ⟨w, hw, rfl⟩ := (hiI u).mp hu
      refine ⟨b :: w, ?_, Numbers.childCode_enc w b⟩
      rw [Finset.mem_sdiff, ThresholdPaving.mem_children]
      refine ⟨⟨b, w, hw, rfl⟩, fun hbw => hnot ?_⟩
      rw [Numbers.childCode_enc]
      exact (hiI _).mpr ⟨b :: w, hbw, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rw [Finset.mem_sdiff, ThresholdPaving.mem_children] at hl
      obtain ⟨⟨b, w, hw, rfl⟩, hnot⟩ := hl
      refine ⟨⟨Numbers.HeapCode.mk (Labels.enc w), (hiI _).mpr ⟨w, hw, rfl⟩, b, (Numbers.childCode_enc w b).symm⟩, ?_⟩
      intro hmem
      obtain ⟨l', hl', hl'e⟩ := (hiI _).mp hmem
      have hl'' : b :: w = l' := enc_inj_aux hl'e
      rw [hl''] at hnot
      exact hnot hl'

/-- The leaves of an ancestor-closed set are an antichain: a leaf strictly above another lies at or above its parent,
an internal node, so it would be internal (`AncClosed`). -/
private theorem leaves_antichain_aux {I : Finset Labels.Label} (hI : ThresholdPaving.AncClosed (· ∈ I))
    {l₁ l₂ : Labels.Label} (h₁ : l₁ ∈ ThresholdPaving.leavesOf I) (h₂ : l₂ ∈ ThresholdPaving.leavesOf I)
    (h : Labels.AncOrSelf l₁ l₂) : l₁ = l₂ := by
  have L1 := (ThresholdPaving.mem_leavesOf hI).mp h₁
  have L2 := (ThresholdPaving.mem_leavesOf hI).mp h₂
  have h' : l₁.length ≤ l₂.length ∧ Labels.truncate l₁.length l₂ = l₁ := h
  by_cases heq : l₁ = l₂
  · exact heq
  · exfalso
    cases l₂ with
    | nil => exact heq (Labels.eq_of_ancOrSelf_of_length_le h (Nat.zero_le _))
    | cons b w =>
      have hlt : l₁.length ≤ w.length := by
        have hl2 : (b :: w).length = w.length + 1 := rfl
        by_cases hle : (b :: w).length ≤ l₁.length
        · exact absurd (Labels.eq_of_ancOrSelf_of_length_le h hle) heq
        · omega
      have hw : w ∈ I := by
        rcases L2.2 with h0 | hp
        · cases h0
        · exact hp
      have htr : Labels.truncate l₁.length w = l₁ := by
        have e1 := Labels.truncate_truncate l₁.length w.length (b :: w)
        rw [ThresholdPaving.truncate_length_cons, Nat.min_eq_left hlt] at e1
        rw [e1]
        exact h'.2
      apply L1.1
      show l₁ ∈ I
      rw [← htr]
      exact hI l₁.length w hw

private theorem mkPaving_eq_aux (i : List Numbers.HeapCode) :
    mkPaving i = if (codeSet i).any (fun (c : Numbers.HeapCode) => !(internalOk (codeSet i) c)) then none
      else some (Paving.mk (codeSet i)) := rfl

/-- A list of valid codes encodes a finite set of labels (its decodings). -/
private theorem exists_finset_aux {s : List Numbers.HeapCode} (hv : ∀ c ∈ s, c.Valid) :
    ∃ I : Finset Labels.Label, ∀ c : Numbers.HeapCode, c ∈ s ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l) := by
  refine ⟨(s.map fun (c : Numbers.HeapCode) => Labels.dec c.val).toFinset, fun c => ⟨fun hc => ?_, ?_⟩⟩
  · exact ⟨Labels.dec c.val, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), code_eq_enc_dec_aux (hv c hc)⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    rw [← he, ← code_eq_enc_dec_aux (hv c' hc')]
    exact hc'

/-! ### Pavings: the smart constructor `mkPaving`, the leaves and the union (Lem-Internal, Prop-Union) -/

/-- **B2: `mkPaving`'s output is canonical**, and holds the input's codes. -/
theorem mkPaving_spec {i : List Numbers.HeapCode} {p : Paving} (h : mkPaving i = some p) :
    p.Canonical ∧ ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ c ∈ i := by
  rw [mkPaving_eq_aux] at h
  cases hb : (codeSet i).any (fun (c : Numbers.HeapCode) => !(internalOk (codeSet i) c)) with
  | true =>
    rw [hb, ite_pos_aux (show true = true from rfl)] at h
    cases h
  | false =>
    rw [hb, ite_neg_aux (show ¬ (false = true) by decide)] at h
    injection h with h'
    subst h'
    refine ⟨⟨codeSet_sorted_aux i, fun c hc => ?_⟩, fun c => mem_codeSet_aux c i⟩
    exact (not_false_aux _).mp ((any_false_iff_aux _ _).mp hb c hc)

/-- **B2**: `mkPaving` fixes a canonical paving. -/
theorem mkPaving_of_canonical {p : Paving} (hp : p.Canonical) : mkPaving p.splits = some p := by
  obtain ⟨s⟩ := p
  have hs1 : s.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) := hp.1
  have hs2 : ∀ c ∈ s, internalOk s c = true := hp.2
  have hs : codeSet s = s := codeSet_of_sorted_aux s hs1
  have hb : s.any (fun (c : Numbers.HeapCode) => !(internalOk s c)) = false :=
    any_false_aux _ s (fun c hc => (not_false_aux _).mpr (hs2 c hc))
  show mkPaving s = some (Paving.mk s)
  rw [mkPaving_eq_aux, hs, hb, ite_neg_aux (show ¬ (false = true) by decide)]

/-- **B2: one canonical paving per set of internal nodes.** With `pavingUnion_enc` it carries Union's `union_monoid`
(Prop-Union's commutative monoid, `rootPaving` its identity) to the canonical pavings. -/
theorem paving_eq_iff {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) :
    p = q ↔ ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ c ∈ q.splits := by
  constructor
  · intro h c
    rw [h]
  · intro h
    have hl : p.splits = q.splits :=
      eq_of_mem_iff_aux (R := fun (x y : Numbers.HeapCode) => x.val < y.val) (fun x hx => Nat.lt_irrefl _ hx) _ _
        hp.1 hq.1 (fun x y _ _ h1 h2 => Nat.lt_irrefl _ (Nat.lt_trans h1 h2)) h
    cases p
    cases q
    exact congrArg Paving.mk hl

/-- **B8, C = F: `mkPaving` accepts exactly the ancestor-closed sets** (Lem-Internal (i): a finite set of nodes is the
internal-node set of a paving exactly when it is closed under taking ancestors, ThresholdPaving's `AncClosed`). -/
theorem mkPaving_enc (I : List Labels.Label) :
    (∃ p : Paving, mkPaving (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = some p) ↔
      ThresholdPaving.AncClosed (· ∈ I.toFinset) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨hp, hmem⟩ := mkPaving_spec h
    refine ancClosed_of_ok_aux hp.2 (fun l => ?_)
    show l ∈ I.toFinset ↔ Numbers.HeapCode.mk (Labels.enc l) ∈ p.splits
    rw [hmem, List.mem_toFinset]
    constructor
    · intro hl
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    · intro hl
      obtain ⟨l', hl', he⟩ := List.mem_map.mp hl
      rw [← enc_inj_aux he]
      exact hl'
  · intro hA
    have hok : ∀ c ∈ codeSet (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)),
        internalOk (codeSet (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))) c = true := by
      refine ok_of_ancClosed_aux hA (fun c => ?_)
      rw [mem_codeSet_aux]
      constructor
      · intro hc
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
        exact ⟨l, List.mem_toFinset.mpr hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩
    have hb : (codeSet (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).any
        (fun (c : Numbers.HeapCode) =>
          !(internalOk (codeSet (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))) c)) = false :=
      any_false_aux _ _ (fun c hc => (not_false_aux _).mpr (hok c hc))
    refine ⟨Paving.mk (codeSet (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))), ?_⟩
    rw [mkPaving_eq_aux, hb, ite_neg_aux (show ¬ (false = true) by decide)]

/-- **B6, B2: the root paving** (Prop-Union's identity `s₀`): canonical, and its one leaf is the root (as Union's
`union_monoid` has `leavesOf ∅ = {[]}`). -/
theorem rootPaving_spec :
    rootPaving.Canonical ∧ pavingLeaves rootPaving = [Numbers.HeapCode.mk (Labels.enc [])] := by
  refine ⟨⟨List.Pairwise.nil, fun c hc => (not_mem_nil_aux hc).elim⟩, ?_⟩
  exact pavingLeaves_nil_aux

/-- `strictAncestorsGo` lists the root or, with each node, its parent. -/
private theorem strictAncestorsGo_parent_aux : ∀ (n x : ℕ), x ≤ n → ∀ c ∈ strictAncestorsGo x,
    c.val = 1 ∨ (1 < c.val ∧ Numbers.HeapCode.mk (c.val / 2) ∈ strictAncestorsGo x)
  | 0, x, hx, c, hc => by
    rw [strictAncestorsGo_le_aux (show x ≤ 1 by omega)] at hc
    exact (not_mem_nil_aux hc).elim
  | n + 1, x, hx, c, hc => by
    by_cases h1 : x ≤ 1
    · rw [strictAncestorsGo_le_aux h1] at hc
      exact (not_mem_nil_aux hc).elim
    · rw [strictAncestorsGo_gt_aux h1] at hc ⊢
      rcases mem_cons_iff_aux.mp hc with h | h
      · rw [h]
        by_cases h2 : x / 2 ≤ 1
        · exact Or.inl (show x / 2 = 1 by omega)
        · refine Or.inr ⟨show 1 < x / 2 by omega, ?_⟩
          rw [strictAncestorsGo_gt_aux h2]
          exact List.Mem.tail _ (List.Mem.head _)
      · rcases strictAncestorsGo_parent_aux n (x / 2) (show x / 2 ≤ n by omega) c h with h3 | ⟨h3, h4⟩
        · exact Or.inl h3
        · exact Or.inr ⟨h3, List.Mem.tail _ h4⟩

/-- **B2**: `pavingOf` returns a canonical paving, on any codes. -/
theorem pavingOf_canonical (ls : List Numbers.HeapCode) : (pavingOf ls).Canonical := by
  refine ⟨codeSet_sorted_aux _, fun c hc => ?_⟩
  have hc' : c ∈ ls.flatMap strictAncestors := (mem_codeSet_aux c _).mp hc
  obtain ⟨y, hy, hcy⟩ := (mem_flatMap_aux _ c ls).mp hc'
  apply (internalOk_iff_aux _ c).mpr
  rcases strictAncestorsGo_parent_aux y.val y.val (Nat.le_refl _) c hcy with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, (mem_codeSet_aux _ _).mpr ((mem_flatMap_aux _ _ ls).mpr ⟨y, hy, h2⟩)⟩

/-- **B3, C = F: the leaves.** For a canonical paving whose internal nodes encode the finite set `I`, `pavingLeaves` holds
exactly the encodings of ThresholdPaving's `leavesOf I`, strictly left-right sorted (the left-to-right order of the
leaves, sec-catalan). -/
theorem pavingLeaves_enc {p : Paving} (hp : p.Canonical) {I : Finset Labels.Label}
    (hI : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l)) :
    (∀ c : Numbers.HeapCode,
        c ∈ pavingLeaves p ↔ ∃ l ∈ ThresholdPaving.leavesOf I, c = Numbers.HeapCode.mk (Labels.enc l)) ∧
      (pavingLeaves p).Pairwise fun (x y : Numbers.HeapCode) =>
        Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  have hA : ThresholdPaving.AncClosed (· ∈ I) := by
    refine ancClosed_of_ok_aux hp.2 (fun l => ?_)
    show l ∈ I ↔ Numbers.HeapCode.mk (Labels.enc l) ∈ p.splits
    constructor
    · intro h
      exact (hI _).mpr ⟨l, h, rfl⟩
    · intro h
      obtain ⟨l', hl', he⟩ := (hI _).mp h
      rw [enc_inj_aux he]
      exact hl'
  obtain ⟨s⟩ := p
  have hmem : ∀ c : Numbers.HeapCode,
      c ∈ pavingLeaves (Paving.mk s) ↔ ∃ l ∈ ThresholdPaving.leavesOf I, c = Numbers.HeapCode.mk (Labels.enc l) :=
    leaves_enc_aux hA hI
  refine ⟨hmem, ?_⟩
  cases s with
  | nil =>
    rw [pavingLeaves_nil_aux]
    exact pairwise_cons_iff_aux.mpr ⟨fun _ h => (not_mem_nil_aux h).elim, List.Pairwise.nil⟩
  | cons x xs =>
    have hmem' := hmem
    rw [pavingLeaves_cons_aux] at hmem' ⊢
    refine sortLR_strict_aux _ ?_ ?_ ?_
    · have h1 := pairwise_filter_aux (fun (c : Numbers.HeapCode) => !(memCodes c (x :: xs))) _
        (children_sorted_aux (x :: xs) hp.1)
      exact pairwise_imp_aux (R := fun (a b : Numbers.HeapCode) => a.val < b.val)
        (S := fun (a b : Numbers.HeapCode) => a ≠ b)
        (fun a b h hab => by rw [hab] at h; exact Nat.lt_irrefl _ h) _ h1
    · intro c hc
      obtain ⟨l, -, rfl⟩ := (hmem' c).mp ((mem_sortLR_aux c _).mpr hc)
      exact ⟨l, rfl⟩
    · intro c hc d hd hcd
      obtain ⟨l₁, hl₁, rfl⟩ := (hmem' c).mp ((mem_sortLR_aux c _).mpr hc)
      obtain ⟨l₂, hl₂, rfl⟩ := (hmem' d).mp ((mem_sortLR_aux d _).mpr hd)
      rw [dec_mk_enc_aux, dec_mk_enc_aux]
      intro h
      exact hcd (by rw [leaves_antichain_aux hA hl₁ hl₂ h])

/-- **B2**: `pavingUnion` keeps pavings canonical. -/
theorem pavingUnion_canonical {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) : (pavingUnion p q).Canonical := by
  refine ⟨codeSet_sorted_aux _, fun c hc => ?_⟩
  have hc' : c ∈ p.splits ++ q.splits := (mem_codeSet_aux c _).mp hc
  apply (internalOk_iff_aux _ c).mpr
  have key : ∀ s : List Numbers.HeapCode, (∀ d ∈ s, internalOk s d = true) → c ∈ s →
      (∀ d ∈ s, d ∈ p.splits ++ q.splits) →
      c.val = 1 ∨ (1 < c.val ∧ Numbers.HeapCode.mk (c.val / 2) ∈ (pavingUnion p q).splits) := by
    intro s hs hcs hsub
    rcases (internalOk_iff_aux s c).mp (hs c hcs) with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, (mem_codeSet_aux _ _).mpr (hsub _ h2)⟩
  rcases (mem_append_iff_aux c _ _).mp hc' with h | h
  · exact key p.splits hp.2 h (fun d hd => (mem_append_iff_aux d _ _).mpr (Or.inl hd))
  · exact key q.splits hq.2 h (fun d hd => (mem_append_iff_aux d _ _).mpr (Or.inr hd))

/-- **B3, C = F: the union of pavings** (Prop-Union: `I(s⁽¹⁾ ∪ s⁽²⁾) = I(s⁽¹⁾) ∪ I(s⁽²⁾)`): when the internal nodes of
`p` and `q` encode `I₁` and `I₂`, those of `pavingUnion p q` encode `I₁ ∪ I₂`. -/
theorem pavingUnion_enc {p q : Paving} {I₁ I₂ : Finset Labels.Label}
    (h₁ : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I₁, c = Numbers.HeapCode.mk (Labels.enc l))
    (h₂ : ∀ c : Numbers.HeapCode, c ∈ q.splits ↔ ∃ l ∈ I₂, c = Numbers.HeapCode.mk (Labels.enc l))
    (c : Numbers.HeapCode) :
    c ∈ (pavingUnion p q).splits ↔ ∃ l ∈ I₁ ∪ I₂, c = Numbers.HeapCode.mk (Labels.enc l) := by
  show c ∈ codeSet (p.splits ++ q.splits) ↔ _
  rw [mem_codeSet_aux, mem_append_iff_aux, h₁, h₂]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨l, Finset.mem_union.mpr (Or.inl hl), rfl⟩
    · exact ⟨l, Finset.mem_union.mpr (Or.inr hl), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    rcases Finset.mem_union.mp hl with h | h
    · exact Or.inl ⟨l, h, rfl⟩
    · exact Or.inr ⟨l, h, rfl⟩

/-! ### Helpers (private): strict ancestors, `Below`, and the sparse closure -/

private theorem anc_of_isAnc_aux {a b : Labels.Label} (h : Labels.IsAncestorOf a b) : Labels.AncOrSelf a b :=
  ⟨Nat.le_of_lt h.1, h.2⟩

private theorem isAnc_of_anc_ne_aux {a b : Labels.Label} (h : Labels.AncOrSelf a b) (hne : a ≠ b) :
    Labels.IsAncestorOf a b :=
  ((Labels.ancOrSelf_iff a b).mp h).resolve_left hne

private theorem below_of_isAnc_aux {a b : Labels.Label} (h : Labels.IsAncestorOf a b) : SparseUnion.Below a b :=
  ⟨anc_of_isAnc_aux h, fun he => by
    rw [he] at h
    exact Nat.lt_irrefl _ h.1⟩

private theorem isAnc_trans_left_aux {a b c : Labels.Label} (hab : Labels.AncOrSelf a b)
    (hbc : Labels.IsAncestorOf b c) : Labels.IsAncestorOf a c := by
  have h1 : a.length ≤ b.length := hab.1
  have h2 : b.length < c.length := hbc.1
  have h3 : Labels.AncOrSelf a c := Labels.ancOrSelf_trans hab (anc_of_isAnc_aux hbc)
  exact ⟨by omega, h3.2⟩

private theorem isAnc_parent_aux (b : Bool) (w : Labels.Label) : Labels.IsAncestorOf w (b :: w) :=
  ⟨Nat.lt_succ_self _, ThresholdPaving.truncate_length_cons b w⟩

/-- A node at or above `b :: w`, other than it, is at or above `w`. -/
private theorem anc_parent_aux {a w : Labels.Label} {b : Bool} (h : Labels.AncOrSelf a (b :: w))
    (hne : a ≠ b :: w) : Labels.AncOrSelf a w := by
  have h' : a.length ≤ (b :: w).length ∧ Labels.truncate a.length (b :: w) = a := h
  have hlt : a.length ≤ w.length := by
    have hl2 : (b :: w).length = w.length + 1 := rfl
    by_cases hle : (b :: w).length ≤ a.length
    · exact absurd (Labels.eq_of_ancOrSelf_of_length_le h hle) hne
    · omega
  have e1 := Labels.truncate_truncate a.length w.length (b :: w)
  rw [ThresholdPaving.truncate_length_cons, Nat.min_eq_left hlt] at e1
  exact ⟨hlt, e1.trans h'.2⟩

/-- Among the elements of a list at or above `g`, a deepest one. -/
private theorem exists_deepest_aux (g : Labels.Label) : ∀ L : List Labels.Label,
    (∃ a ∈ L, Labels.AncOrSelf a g) →
      ∃ a ∈ L, Labels.AncOrSelf a g ∧ ∀ n ∈ L, Labels.AncOrSelf n g → n.length ≤ a.length
  | [], ⟨_, h, _⟩ => (not_mem_nil_aux h).elim
  | x :: L, ⟨a0, ha0, hag0⟩ => by
    by_cases hL : ∃ a ∈ L, Labels.AncOrSelf a g
    · obtain ⟨a, ha, hag, hdeep⟩ := exists_deepest_aux g L hL
      by_cases hx : Labels.AncOrSelf x g ∧ a.length ≤ x.length
      · refine ⟨x, List.Mem.head _, hx.1, fun n hn hng => ?_⟩
        rcases mem_cons_iff_aux.mp hn with h | h
        · exact Nat.le_of_eq (congrArg List.length h)
        · have := hdeep n h hng
          omega
      · refine ⟨a, List.Mem.tail _ ha, hag, fun n hn hng => ?_⟩
        rcases mem_cons_iff_aux.mp hn with h | h
        · rw [h] at hng ⊢
          have : ¬ a.length ≤ x.length := fun hle => hx ⟨hng, hle⟩
          omega
        · exact hdeep n h hng
    · have hx : Labels.AncOrSelf x g := by
        rcases mem_cons_iff_aux.mp ha0 with h | h
        · rw [← h]
          exact hag0
        · exact (hL ⟨a0, h, hag0⟩).elim
      refine ⟨x, List.Mem.head _, hx, fun n hn hng => ?_⟩
      rcases mem_cons_iff_aux.mp hn with h | h
      · exact Nat.le_of_eq (congrArg List.length h)
      · exact (hL ⟨n, h, hng⟩).elim

/-- Dfn-Closure for every finite `N` (no antichain hypothesis): the leaves at or below an element of `N` of the tree whose
internal nodes are the strict ancestors of `N` are exactly the cells of `cl(N)` (SparseUnion's `InCl`). -/
private theorem leafOf_iff_inCl_aux (L : List Labels.Label) (N : Finset Labels.Label)
    (hN : ∀ n : Labels.Label, n ∈ N ↔ n ∈ L) (g : Labels.Label) :
    (ThresholdPaving.LeafOf (fun (v : Labels.Label) => ∃ n ∈ L, Labels.IsAncestorOf v n) g ∧
        ∃ a ∈ L, Labels.AncOrSelf a g) ↔ SparseUnion.InCl N g := by
  constructor
  · rintro ⟨⟨hnP, hpar⟩, a0, ha0, hag0⟩
    by_cases hgL : g ∈ L
    · exact Or.inl ⟨(hN g).mpr hgL, fun n hn hb => hnP ⟨n, (hN n).mp hn, isAnc_of_anc_ne_aux hb.1 hb.2⟩⟩
    · obtain ⟨a, ha, hag, hdeep⟩ := exists_deepest_aux g L ⟨a0, ha0, hag0⟩
      have hane : a ≠ g := fun h => hgL (by rw [← h]; exact ha)
      cases g with
      | nil => exact absurd (Labels.eq_of_ancOrSelf_of_length_le hag (Nat.zero_le _)) hane
      | cons b w =>
        have hPw : ∃ n ∈ L, Labels.IsAncestorOf w n := by
          rcases hpar with h | h
          · cases h
          · exact h
        obtain ⟨n0, hn0, hwn0⟩ := hPw
        have haw : Labels.AncOrSelf a w := anc_parent_aux hag hane
        have han0 : Labels.IsAncestorOf a n0 := isAnc_trans_left_aux haw hwn0
        refine Or.inr ⟨a, (hN a).mpr ha, ?_, ⟨hag, hane⟩, ?_,
          Or.inr ⟨n0, (hN n0).mpr hn0, below_of_isAnc_aux han0, fun hd => hd.1 (anc_of_isAnc_aux hwn0)⟩⟩
        · rintro ⟨_, hm⟩
          exact hm n0 ((hN n0).mpr hn0) (below_of_isAnc_aux han0)
        · intro n hn hb
          have hnL := (hN n).mp hn
          refine ⟨fun hgn => ?_, fun hng => ?_⟩
          · by_cases hge : b :: w = n
            · exact hgL (by rw [hge]; exact hnL)
            · exact hnP ⟨n, hnL, isAnc_of_anc_ne_aux hgn hge⟩
          · have h1 := hdeep n hnL hng
            have h2 : a.length < n.length := (isAnc_of_anc_ne_aux hb.1 hb.2).1
            omega
  · rintro (⟨hg, hmax⟩ | ⟨a, ha, hnmax, hbelow, hdisj, hpar⟩)
    · refine ⟨⟨fun h => ?_, ?_⟩, g, (hN g).mp hg, Labels.ancOrSelf_refl g⟩
      · obtain ⟨n, hn, hgn⟩ := h
        exact hmax n ((hN n).mpr hn) (below_of_isAnc_aux hgn)
      · cases g with
        | nil => exact Or.inl rfl
        | cons b w => exact Or.inr ⟨b :: w, (hN _).mp hg, isAnc_parent_aux b w⟩
    · have hgnil : g ≠ [] := by
        intro h0
        rw [h0] at hbelow
        exact hbelow.2 (Labels.eq_of_ancOrSelf_of_length_le hbelow.1 (Nat.zero_le _))
      refine ⟨⟨fun h => ?_, ?_⟩, a, (hN a).mp ha, hbelow.1⟩
      · obtain ⟨n, hn, hgn⟩ := h
        have han : Labels.IsAncestorOf a n := isAnc_trans_left_aux hbelow.1 hgn
        exact (hdisj n ((hN n).mpr hn) (below_of_isAnc_aux han)).1 (anc_of_isAnc_aux hgn)
      · cases g with
        | nil => exact absurd rfl hgnil
        | cons b w =>
          refine Or.inr ?_
          show ∃ n ∈ L, Labels.IsAncestorOf w n
          have hnot : ∀ n ∈ N, SparseUnion.Below a n → ¬ Labels.AncOrSelf n w := by
            intro n hn hb hnw
            exact (hdisj n hn hb).2 (Labels.ancOrSelf_trans hnw (anc_of_isAnc_aux (isAnc_parent_aux b w)))
          rcases hpar with h | ⟨n, hn, hb, hnd⟩
          · have hw : w = a := h
            by_cases hex : ∃ n ∈ N, SparseUnion.Below a n
            · obtain ⟨n, hn, hb⟩ := hex
              exact ⟨n, (hN n).mp hn, by rw [hw]; exact isAnc_of_anc_ne_aux hb.1 hb.2⟩
            · exact (hnmax ⟨ha, fun n hn hb => hex ⟨n, hn, hb⟩⟩).elim
          · by_cases hwn : Labels.AncOrSelf w n
            · by_cases hwe : w = n
              · exact (hnot n hn hb (by rw [hwe]; exact Labels.ancOrSelf_refl n)).elim
              · exact ⟨n, (hN n).mp hn, isAnc_of_anc_ne_aux hwn hwe⟩
            · by_cases hnw : Labels.AncOrSelf n w
              · exact (hnot n hn hb hnw).elim
              · exact (hnd ⟨hwn, hnw⟩).elim

/-- The strict ancestors of the labels of a list, as a finite set. -/
private def ancFinset_aux (L : List Labels.Label) : Finset Labels.Label :=
  (L.flatMap fun (x : Labels.Label) => (List.range x.length).map fun (k : ℕ) => Labels.ancestor (k + 1) x).toFinset

private theorem mem_ancFinset_aux (L : List Labels.Label) (v : Labels.Label) :
    v ∈ ancFinset_aux L ↔ ∃ x ∈ L, Labels.IsAncestorOf v x := by
  unfold ancFinset_aux
  rw [List.mem_toFinset, mem_flatMap_aux]
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact ⟨x, hx, (mem_ancestors_iff_aux x _).mp ⟨k, List.mem_range.mp hk, rfl⟩⟩
  · rintro ⟨x, hx, hv⟩
    obtain ⟨k, hk, rfl⟩ := (mem_ancestors_iff_aux x v).mpr hv
    exact ⟨x, hx, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩

/-- The internal nodes of `pavingOf` of encodings encode the strict ancestors (`internalOf_enc`). -/
private theorem pavingOf_enc_aux (L : List Labels.Label) (c : Numbers.HeapCode) :
    c ∈ (pavingOf (L.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).splits ↔
      ∃ l ∈ ancFinset_aux L, c = Numbers.HeapCode.mk (Labels.enc l) := by
  show c ∈ internalOf (L.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ↔ _
  rw [internalOf_enc]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v, (mem_ancFinset_aux L v).mpr hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, rfl, (mem_ancFinset_aux L v).mp hv⟩

/-- A canonical paving's internal nodes, encoding `I`, make `I` ancestor-closed. -/
private theorem ancClosed_of_canonical_aux {p : Paving} (hp : p.Canonical) {I : Finset Labels.Label}
    (hI : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l)) :
    ThresholdPaving.AncClosed (· ∈ I) := by
  refine ancClosed_of_ok_aux hp.2 (fun l => ?_)
  show l ∈ I ↔ Numbers.HeapCode.mk (Labels.enc l) ∈ p.splits
  constructor
  · intro h
    exact (hI _).mpr ⟨l, h, rfl⟩
  · intro h
    obtain ⟨l', hl', he⟩ := (hI _).mp h
    rw [enc_inj_aux he]
    exact hl'

/-- The leaves of a set read as `LeafOf` of an equivalent predicate. -/
private theorem leafOf_congr_aux {P Q : Labels.Label → Prop} (h : ∀ v, P v ↔ Q v) (g : Labels.Label) :
    ThresholdPaving.LeafOf P g ↔ ThresholdPaving.LeafOf Q g := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hq => h1 ((h g).mpr hq), h2.imp_right (fun hp => (h _).mp hp)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hp => h1 ((h g).mp hp), h2.imp_right (fun hq => (h _).mpr hq)⟩

private theorem memN_aux (A B : List Labels.Label) (n : Labels.Label) :
    n ∈ A.toFinset ∪ B.toFinset ↔ n ∈ A ++ B := by
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, mem_append_iff_aux]

/-- The paving `rpUnion` reads: the union of the pavings of the two supports, canonical, its internal nodes the strict
ancestors of `A ++ B`. -/
private theorem rpUnion_paving_aux (A B : List Labels.Label) :
    (pavingUnion (pavingOf (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a)))
        (pavingOf (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)))).Canonical ∧
      ∀ c : Numbers.HeapCode,
        c ∈ (pavingUnion (pavingOf (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a)))
          (pavingOf (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)))).splits ↔
          ∃ l ∈ ancFinset_aux A ∪ ancFinset_aux B, c = Numbers.HeapCode.mk (Labels.enc l) :=
  ⟨pavingUnion_canonical (pavingOf_canonical _) (pavingOf_canonical _),
    pavingUnion_enc (pavingOf_enc_aux A) (pavingOf_enc_aux B)⟩

/-- `rpUnion` of encodings: the leaves of that paving at or below an element of `A ++ B`. -/
private theorem mem_rpUnion_aux (A B : List Labels.Label) (c : Numbers.HeapCode) :
    c ∈ rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
        (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) ↔
      ∃ l : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc l) ∧
        ThresholdPaving.LeafOf (fun (v : Labels.Label) => ∃ n ∈ A ++ B, Labels.IsAncestorOf v n) l ∧
          ∃ a ∈ A ++ B, Labels.AncOrSelf a l := by
  obtain ⟨hcan, hI⟩ := rpUnion_paving_aux A B
  obtain ⟨hmem, -⟩ := pavingLeaves_enc hcan hI
  have hA := ancClosed_of_canonical_aux hcan hI
  have hP : ∀ v : Labels.Label,
      v ∈ ancFinset_aux A ∪ ancFinset_aux B ↔ ∃ n ∈ A ++ B, Labels.IsAncestorOf v n := by
    intro v
    rw [Finset.mem_union, mem_ancFinset_aux, mem_ancFinset_aux]
    constructor
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact ⟨n, (mem_append_iff_aux n A B).mpr (Or.inl hn), h⟩
      · exact ⟨n, (mem_append_iff_aux n A B).mpr (Or.inr hn), h⟩
    · rintro ⟨n, hn, h⟩
      rcases (mem_append_iff_aux n A B).mp hn with hn' | hn'
      · exact Or.inl ⟨n, hn', h⟩
      · exact Or.inr ⟨n, hn', h⟩
  unfold rpUnion
  rw [mem_filter_aux, hmem]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hany⟩
    refine ⟨l, rfl, (leafOf_congr_aux hP l).mp ((ThresholdPaving.mem_leavesOf hA).mp hl), ?_⟩
    obtain ⟨x, hx, hxl⟩ := exists_of_any_true_aux _ _ hany
    rcases (mem_append_iff_aux x _ _).mp hx with hx' | hx'
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
      exact ⟨a, (mem_append_iff_aux a A B).mpr (Or.inl ha), (isAnc_enc_iff_aux a l).mp hxl⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
      exact ⟨a, (mem_append_iff_aux a A B).mpr (Or.inr ha), (isAnc_enc_iff_aux a l).mp hxl⟩
  · rintro ⟨l, rfl, hleaf, a, ha, hal⟩
    refine ⟨⟨l, (ThresholdPaving.mem_leavesOf hA).mpr ((leafOf_congr_aux hP l).mpr hleaf), rfl⟩, ?_⟩
    have hma : Numbers.HeapCode.mk (Labels.enc a) ∈
        (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a)) ++
          (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) := by
      rcases (mem_append_iff_aux a A B).mp ha with h | h
      · exact (mem_append_iff_aux _ _ _).mpr (Or.inl (List.mem_map.mpr ⟨a, h, rfl⟩))
      · exact (mem_append_iff_aux _ _ _).mpr (Or.inr (List.mem_map.mpr ⟨a, h, rfl⟩))
    exact any_true_of_mem_aux
      (fun (x : Numbers.HeapCode) => Numbers.isAncestorOrSelf x (Numbers.HeapCode.mk (Labels.enc l)))
      ((isAnc_enc_iff_aux a l).mpr hal) _ hma

/-! ### The sparse union, the operation, the completion and refinement (Prop-SparseUnion, Dfn-Operate) -/

/-- **B3, C = F: the sparse union is the sparse closure** (Dfn-Closure and Prop-SparseUnion: `U(A, B) = cl(A ∪ B)`,
emitted in left-right order as in (iii)): `rpUnion` of the encodings of `A` and `B` holds exactly the encodings of the
cells of SparseUnion's `cl(A ∪ B)` (`InCl`), strictly left-right sorted. No antichain hypothesis: for every finite set
`N`, the leaves at or below an element of `N` of the paving whose internal nodes are the strict ancestors of `N` are
`cl(N)`. -/
theorem rpUnion_enc (A B : List Labels.Label) :
    (∀ c : Numbers.HeapCode,
        c ∈ rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
            (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) ↔
          ∃ l : Labels.Label,
            c = Numbers.HeapCode.mk (Labels.enc l) ∧ SparseUnion.InCl (A.toFinset ∪ B.toFinset) l) ∧
      (rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
          (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b))).Pairwise
        fun (x y : Numbers.HeapCode) => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  refine ⟨fun c => ?_, ?_⟩
  · rw [mem_rpUnion_aux]
    constructor
    · rintro ⟨l, rfl, h1, h2⟩
      exact ⟨l, rfl, (leafOf_iff_inCl_aux (A ++ B) _ (memN_aux A B) l).mp ⟨h1, h2⟩⟩
    · rintro ⟨l, rfl, h⟩
      obtain ⟨h1, h2⟩ := (leafOf_iff_inCl_aux (A ++ B) _ (memN_aux A B) l).mpr h
      exact ⟨l, rfl, h1, h2⟩
  · obtain ⟨hcan, hI⟩ := rpUnion_paving_aux A B
    unfold rpUnion
    exact pairwise_filter_aux _ _ (pavingLeaves_enc hcan hI).2

private theorem valueAt_cons_aux {α : Type} (c : Numbers.HeapCode) (v : α) (rest : List (Numbers.HeapCode × α))
    (l : Numbers.HeapCode) :
    valueAt ((c, v) :: rest) l = if Numbers.isAncestorOrSelf c l = true then some v else valueAt rest l := by
  first
  | rfl
  | simp [valueAt]

/-- **B3, C = F: `valueAt` is Dfn-Operate's `f↑`** (Union's `UpVal`): at a node `u` that lies in or is disjoint from
every label of `ls` (where `f↑` is defined), `valueAt` on the stored leaves `(enc a, f a)`, read at the background `e`
where it finds none, is a value of `f↑` at `u`. -/
theorem valueAt_upVal {α : Type} (ls : List Labels.Label) (f : Labels.Label → α) (e : α) {u : Labels.Label}
    (hu : ∀ a ∈ ls, SparseUnion.Disj u a ∨ Labels.AncOrSelf a u) :
    ProveDog.RegularPaving.Union.UpVal ls.toFinset f e u
      ((valueAt (ls.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f a))
          (Numbers.HeapCode.mk (Labels.enc u))).getD e) := by
  induction ls with
  | nil =>
    exact Or.inr ⟨fun a ha => (not_mem_nil_aux (List.mem_toFinset.mp ha)).elim, rfl⟩
  | cons x ls ih =>
    have ih' := ih (fun a ha => hu a (List.Mem.tail _ ha))
    rw [List.map_cons, valueAt_cons_aux]
    by_cases hx : Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc x)) (Numbers.HeapCode.mk (Labels.enc u)) = true
    · rw [ite_pos_aux hx]
      exact Or.inl ⟨x, List.mem_toFinset.mpr (List.Mem.head _), (isAnc_enc_iff_aux x u).mp hx, rfl⟩
    · rw [ite_neg_aux hx]
      rcases ih' with ⟨a, ha, hau, hv⟩ | ⟨hd, hv⟩
      · exact Or.inl ⟨a, List.mem_toFinset.mpr (List.Mem.tail _ (List.mem_toFinset.mp ha)), hau, hv⟩
      · refine Or.inr ⟨fun a ha => ?_, hv⟩
        rcases mem_cons_iff_aux.mp (List.mem_toFinset.mp ha) with h | h
        · rw [h]
          rcases hu x (List.Mem.head _) with h1 | h1
          · exact h1
          · exact absurd ((isAnc_enc_iff_aux x u).mpr h1) hx
        · exact hd a (List.mem_toFinset.mpr h)

/-- `f↑` is a function on an antichain support: two supports above one cell are nested, so equal. -/
private theorem upVal_unique_aux {α : Type} {A : Finset Labels.Label} (hA : ProveDog.RegularPaving.Union.Antichain A)
    {f : Labels.Label → α} {e : α} {u : Labels.Label} {v v' : α}
    (h : ProveDog.RegularPaving.Union.UpVal A f e u v) (h' : ProveDog.RegularPaving.Union.UpVal A f e u v') :
    v = v' := by
  rcases h with ⟨a, ha, hau, rfl⟩ | ⟨hd, rfl⟩
  · rcases h' with ⟨a', ha', hau', rfl⟩ | ⟨hd', rfl⟩
    · rcases Labels.ancOrSelf_comparable hau hau' with h1 | h1
      · rw [hA a ha a' ha' h1]
      · rw [hA a' ha' a ha h1]
    · exact absurd hau (hd' a ha).2
  · rcases h' with ⟨a', ha', hau', rfl⟩ | ⟨hd', rfl⟩
    · exact absurd hau' (hd a' ha').2
    · rfl

/-- A leaf of the tree of the strict ancestors of `L` lies in or is disjoint from every element of `L`. -/
private theorem hu_of_leaf_aux {L M : List Labels.Label} (hML : ∀ a ∈ M, a ∈ L) {u : Labels.Label}
    (hnP : ¬ ∃ n ∈ L, Labels.IsAncestorOf u n) : ∀ a ∈ M, SparseUnion.Disj u a ∨ Labels.AncOrSelf a u := by
  intro a ha
  by_cases h1 : Labels.AncOrSelf a u
  · exact Or.inr h1
  · by_cases h2 : Labels.AncOrSelf u a
    · by_cases h3 : u = a
      · exact Or.inr (by rw [h3]; exact Labels.ancOrSelf_refl a)
      · exact (hnP ⟨a, hML a ha, isAnc_of_anc_ne_aux h2 h3⟩).elim
    · exact Or.inl ⟨h2, h1⟩

private theorem map_fst_aux {β γ δ : Type} (g : β → γ) (h : β → δ) : ∀ l : List β,
    (l.map fun (a : β) => (g a, h a)).map Prod.fst = l.map g
  | [] => rfl
  | x :: l => by
    show g x :: (l.map fun (a : β) => (g a, h a)).map Prod.fst = g x :: l.map g
    rw [map_fst_aux g h l]

private theorem map_pair_fst_aux {γ δ : Type} (k : γ → δ) : ∀ L : List γ,
    (L.map fun (l : γ) => (l, k l)).map Prod.fst = L
  | [] => rfl
  | x :: L => by
    show x :: (L.map fun (l : γ) => (l, k l)).map Prod.fst = x :: L
    rw [map_pair_fst_aux k L]

/-- **B3, C = F: `mrpOperate` is Dfn-Operate on `U(A, B)`** (one background `e` for both operands, no cell dropped): for
sparse MRPs whose supports `A` and `B` are antichains (Dfn-Sparse), the cells of `mrpOperate` are `rpUnion`'s, and it
holds `(enc u, v)` exactly when `u` is a cell of SparseUnion's `cl(A ∪ B)` and `v = f₁↑(u) ⋆ f₂↑(u)` (Union's
`OpVal`). -/
theorem mrpOperate_enc {α : Type} (A B : List Labels.Label) (f₁ f₂ : Labels.Label → α) (star : α → α → α) (e : α)
    (hA : ProveDog.RegularPaving.Union.Antichain A.toFinset)
    (hB : ProveDog.RegularPaving.Union.Antichain B.toFinset) :
    (mrpOperate star e (A.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f₁ a))
          (B.map fun (b : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc b), f₂ b))).map Prod.fst =
        rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
          (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) ∧
      ∀ (u : Labels.Label) (v : α),
        (Numbers.HeapCode.mk (Labels.enc u), v) ∈
            mrpOperate star e (A.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f₁ a))
              (B.map fun (b : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc b), f₂ b)) ↔
          SparseUnion.InCl (A.toFinset ∪ B.toFinset) u ∧
            ProveDog.RegularPaving.Union.OpVal A.toFinset B.toFinset f₁ f₂ star e u v := by
  have hfst1 : (A.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f₁ a)).map Prod.fst =
      A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a) :=
    map_fst_aux (fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a)) f₁ A
  have hfst2 : (B.map fun (b : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc b), f₂ b)).map Prod.fst =
      B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b) :=
    map_fst_aux (fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) f₂ B
  have hAL : ∀ a ∈ A, a ∈ A ++ B := fun a ha => (mem_append_iff_aux a A B).mpr (Or.inl ha)
  have hBL : ∀ b ∈ B, b ∈ A ++ B := fun b hb => (mem_append_iff_aux b A B).mpr (Or.inr hb)
  unfold mrpOperate
  rw [hfst1, hfst2]
  refine ⟨map_pair_fst_aux _ _, fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨l, hl, hlv⟩ := List.mem_map.mp h
    have hl1 : l = Numbers.HeapCode.mk (Labels.enc u) := congrArg Prod.fst hlv
    have hv := congrArg Prod.snd hlv
    subst hl1
    obtain ⟨l', hl'eq, hleaf, a, ha, hal⟩ := (mem_rpUnion_aux A B _).mp hl
    have hul : u = l' := enc_inj_aux hl'eq
    subst hul
    refine ⟨(leafOf_iff_inCl_aux (A ++ B) _ (memN_aux A B) u).mp ⟨hleaf, a, ha, hal⟩, _, _,
      valueAt_upVal A f₁ e (hu_of_leaf_aux hAL hleaf.1), valueAt_upVal B f₂ e (hu_of_leaf_aux hBL hleaf.1), ?_⟩
    exact hv.symm
  · obtain ⟨hcl, v₁, v₂, h₁, h₂, hv⟩ := h
    obtain ⟨hleaf, hex⟩ := (leafOf_iff_inCl_aux (A ++ B) _ (memN_aux A B) u).mpr hcl
    have hmem := (mem_rpUnion_aux A B (Numbers.HeapCode.mk (Labels.enc u))).mpr ⟨u, rfl, hleaf, hex⟩
    have e₁ := upVal_unique_aux hA (valueAt_upVal A f₁ e (hu_of_leaf_aux hAL hleaf.1)) h₁
    have e₂ := upVal_unique_aux hB (valueAt_upVal B f₂ e (hu_of_leaf_aux hBL hleaf.1)) h₂
    refine List.mem_map.mpr ⟨_, hmem, ?_⟩
    rw [hv, e₁, e₂]

/-- The leaves of a canonical paving make a canonical antichain (`pavingLeaves_enc`; `preLe_enc` on non-nested
labels). -/
private theorem pavingLeaves_canonical_aux {p : Paving} (hp : p.Canonical) : (Antichain.mk (pavingLeaves p)).Canonical := by
  obtain ⟨I, hI⟩ := exists_finset_aux (fun c hc => valid_of_ok_aux (hp.2 c hc))
  obtain ⟨hmem, hsort⟩ := pavingLeaves_enc hp hI
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨l, _, rfl⟩ := (hmem c).mp hc
    exact Numbers.valid_enc l
  · refine pairwise_imp_mem_aux _ (fun x y hx hy hxy => ?_) hsort
    obtain ⟨p1, -, rfl⟩ := (hmem x).mp hx
    obtain ⟨p2, -, rfl⟩ := (hmem y).mp hy
    have hxy' : Labels.IsStrictLeftOf (Labels.dec (Numbers.HeapCode.mk (Labels.enc p1)).val)
        (Labels.dec (Numbers.HeapCode.mk (Labels.enc p2)).val) := hxy
    rw [dec_mk_enc_aux, dec_mk_enc_aux] at hxy'
    obtain ⟨n1, n2⟩ := Labels.strictLeft_not_nested hxy'
    exact ⟨((preLe_enc p1 p2).2 n1 n2).mpr hxy', isAnc_enc_false_aux n1, isAnc_enc_false_aux n2⟩

/-- **B2**: `minimalCompletion` returns a canonical antichain, on any input. -/
theorem minimalCompletion_canonical (a : Antichain) : (minimalCompletion a).Canonical :=
  pavingLeaves_canonical_aux (pavingOf_canonical a.cells)

/-- **B3, C = F: the minimal completion** (sec-sparse: "the paving whose internal nodes are the strict ancestors of the
support has as leaves the support and the gaps between its elements"): the completion of the encodings of `ls` holds
exactly the encodings of the leaves (ThresholdPaving's `LeafOf`) of the tree whose internal nodes are the strict
ancestors of `ls`; when `ls` is an antichain, each of its labels is one of them. -/
theorem minimalCompletion_enc (ls : List Labels.Label) :
    (∀ c : Numbers.HeapCode,
        c ∈ (minimalCompletion
            (Antichain.mk (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)))).cells ↔
          ∃ v : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc v) ∧
            ThresholdPaving.LeafOf (fun (w : Labels.Label) => ∃ x ∈ ls, Labels.IsAncestorOf w x) v) ∧
      (ProveDog.RegularPaving.Union.Antichain ls.toFinset → ∀ y ∈ ls,
        Numbers.HeapCode.mk (Labels.enc y) ∈
          (minimalCompletion
            (Antichain.mk (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)))).cells) := by
  have hcan := pavingOf_canonical (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
  have hI := pavingOf_enc_aux ls
  obtain ⟨hmem, -⟩ := pavingLeaves_enc hcan hI
  have hA := ancClosed_of_canonical_aux hcan hI
  have key : ∀ c : Numbers.HeapCode,
      c ∈ (minimalCompletion
          (Antichain.mk (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)))).cells ↔
        ∃ v : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc v) ∧
          ThresholdPaving.LeafOf (fun (w : Labels.Label) => ∃ x ∈ ls, Labels.IsAncestorOf w x) v := by
    intro c
    show c ∈ pavingLeaves (pavingOf (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))) ↔ _
    rw [hmem]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, rfl, (leafOf_congr_aux (mem_ancFinset_aux ls) l).mp ((ThresholdPaving.mem_leavesOf hA).mp hl)⟩
    · rintro ⟨l, rfl, hleaf⟩
      exact ⟨l, (ThresholdPaving.mem_leavesOf hA).mpr ((leafOf_congr_aux (mem_ancFinset_aux ls) l).mpr hleaf), rfl⟩
  refine ⟨key, fun hac y hy => (key _).mpr ⟨y, rfl, ?_, ?_⟩⟩
  · rintro ⟨x, hx, hyx⟩
    have hxy := hac y (List.mem_toFinset.mpr hy) x (List.mem_toFinset.mpr hx) (anc_of_isAnc_aux hyx)
    rw [hxy] at hyx
    exact Nat.lt_irrefl _ hyx.1
  · cases y with
    | nil => exact Or.inl rfl
    | cons b w => exact Or.inr ⟨b :: w, hy, isAnc_parent_aux b w⟩

/-- `refines` read entry by entry. -/
private theorem refines_iff_aux (fine coarse : List Numbers.HeapCode) :
    refines fine coarse = true ↔ ∀ f ∈ fine, ∃ c ∈ coarse, Numbers.isAncestorOrSelf c f = true := by
  unfold refines
  rw [not_true_aux, any_false_iff_aux]
  constructor
  · intro h f hf
    exact (any_iff_aux _ _).mp ((not_false_aux _).mp (h f hf))
  · intro h f hf
    exact (not_false_aux _).mpr ((any_iff_aux _ _).mpr (h f hf))

/-- **B3, C = F: `refines` decides ancestry**: on encodings, `refines fine coarse` holds exactly when every label of
`fine` lies at or below a label of `coarse`. -/
theorem refines_enc (fine coarse : List Labels.Label) :
    refines (fine.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
        (coarse.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = true ↔
      ∀ f ∈ fine, ∃ c ∈ coarse, Labels.AncOrSelf c f := by
  rw [refines_iff_aux]
  constructor
  · intro h f hf
    obtain ⟨c, hc, hcf⟩ := h _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨c', hc', (isAnc_enc_iff_aux c' f).mp hcf⟩
  · intro h x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, hc, hcf⟩ := h f hf
    exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, (isAnc_enc_iff_aux c f).mpr hcf⟩

/-- **B3, C = F: `refines` on leaves is Union's `Refines`**: for canonical pavings whose internal nodes encode `I` and
`J`, the leaves of the second refine those of the first exactly when `J` refines `I`. -/
theorem refines_pavingLeaves {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) {I J : Finset Labels.Label}
    (hI : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l))
    (hJ : ∀ c : Numbers.HeapCode, c ∈ q.splits ↔ ∃ l ∈ J, c = Numbers.HeapCode.mk (Labels.enc l)) :
    refines (pavingLeaves q) (pavingLeaves p) = true ↔ ProveDog.RegularPaving.Union.Refines J I := by
  obtain ⟨hmp, -⟩ := pavingLeaves_enc hp hI
  obtain ⟨hmq, -⟩ := pavingLeaves_enc hq hJ
  rw [refines_iff_aux]
  constructor
  · intro h l hl
    obtain ⟨c, hc, hcl⟩ := h _ ((hmq _).mpr ⟨l, hl, rfl⟩)
    obtain ⟨m, hm, rfl⟩ := (hmp c).mp hc
    exact ⟨m, hm, (isAnc_enc_iff_aux m l).mp hcl⟩
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := (hmq x).mp hx
    obtain ⟨m, hm, hml⟩ := h l hl
    exact ⟨_, (hmp _).mpr ⟨m, hm, rfl⟩, (isAnc_enc_iff_aux m l).mpr hml⟩

/-! ### Helpers (private): `searchWithin`, indices -/

private theorem searchWithin_step_aux (p : ℕ → Bool) {lo hi : ℕ} (ev : ℕ) (h : lo + 1 < hi) :
    searchWithin p lo hi ev =
      if p ((lo + hi) / 2) = true then searchWithin p lo ((lo + hi) / 2) (ev + 1)
      else searchWithin p ((lo + hi) / 2) hi (ev + 1) := by
  rw [searchWithin]
  first
  | (simp only [h, dite_true, ↓reduceDIte]; done)
  | (simp [h]; done)
  | exact dif_pos h

private theorem searchWithin_one_aux (p : ℕ → Bool) {lo hi : ℕ} (ev : ℕ) (h1 : ¬ lo + 1 < hi) (h2 : lo < hi) :
    searchWithin p lo hi ev = if p lo = true then (lo, ev + 1) else (hi, ev + 1) := by
  rw [searchWithin]
  first
  | (simp only [h1, h2, dite_false, ite_true, ↓reduceDIte, ↓reduceIte]; done)
  | (simp [h1, h2]; done)
  | (rw [dif_neg h1, if_pos h2])

private theorem searchWithin_nil_aux (p : ℕ → Bool) {lo hi : ℕ} (ev : ℕ) (h1 : ¬ lo + 1 < hi) (h2 : ¬ lo < hi) :
    searchWithin p lo hi ev = (hi, ev) := by
  rw [searchWithin]
  first
  | (simp only [h1, h2, dite_false, ite_false, ↓reduceDIte, ↓reduceIte]; done)
  | (simp [h1, h2]; done)
  | (rw [dif_neg h1, if_neg h2])

/-- `searchWithin` on a predicate monotone on `[lo, hi)` (false, then true) returns its first true index there, or
`hi`. -/
private theorem searchWithin_spec_aux (p : ℕ → Bool) : ∀ (n lo hi ev : ℕ), hi - lo ≤ n →
    (∀ i j : ℕ, lo ≤ i → i ≤ j → j < hi → p i = true → p j = true) →
    (searchWithin p lo hi ev).1 ≤ hi ∧ (lo ≤ hi → lo ≤ (searchWithin p lo hi ev).1) ∧
      (∀ i : ℕ, lo ≤ i → i < (searchWithin p lo hi ev).1 → p i = false) ∧
      (∀ i : ℕ, (searchWithin p lo hi ev).1 ≤ i → i < hi → p i = true)
  | 0, lo, hi, ev, hn, _ => by
    rw [searchWithin_nil_aux p ev (show ¬ lo + 1 < hi by omega) (show ¬ lo < hi by omega)]
    show hi ≤ hi ∧ (lo ≤ hi → lo ≤ hi) ∧ (∀ i : ℕ, lo ≤ i → i < hi → p i = false) ∧
      (∀ i : ℕ, hi ≤ i → i < hi → p i = true)
    refine ⟨Nat.le_refl _, fun h => h, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · exfalso
      omega
    · exfalso
      omega
  | n + 1, lo, hi, ev, hn, hmono => by
    by_cases h1 : lo + 1 < hi
    · rw [searchWithin_step_aux p ev h1]
      by_cases hp : p ((lo + hi) / 2) = true
      · rw [ite_pos_aux hp]
        obtain ⟨r1, r2, r3, r4⟩ := searchWithin_spec_aux p n lo ((lo + hi) / 2) (ev + 1)
          (show (lo + hi) / 2 - lo ≤ n by omega)
          (fun i j hi' hij hj => hmono i j hi' hij (show j < hi by omega))
        refine ⟨by omega, fun _ => r2 (show lo ≤ (lo + hi) / 2 by omega), r3, fun i hri hih => ?_⟩
        by_cases him : i < (lo + hi) / 2
        · exact r4 i hri him
        · exact hmono ((lo + hi) / 2) i (show lo ≤ (lo + hi) / 2 by omega) (by omega) hih hp
      · rw [ite_neg_aux hp]
        obtain ⟨r1, r2, r3, r4⟩ := searchWithin_spec_aux p n ((lo + hi) / 2) hi (ev + 1)
          (show hi - (lo + hi) / 2 ≤ n by omega)
          (fun i j hi' hij hj => hmono i j (show lo ≤ i by omega) hij hj)
        have r2' := r2 (show (lo + hi) / 2 ≤ hi by omega)
        refine ⟨r1, fun _ => by omega, fun i hli hir => ?_, r4⟩
        by_cases him : i < (lo + hi) / 2
        · cases hpi : p i
          · rfl
          · exact absurd (hmono i ((lo + hi) / 2) hli (by omega) (by omega) hpi) hp
        · exact r3 i (by omega) hir
    · by_cases h2 : lo < hi
      · rw [searchWithin_one_aux p ev h1 h2]
        by_cases hp : p lo = true
        · rw [ite_pos_aux hp]
          show lo ≤ hi ∧ (lo ≤ hi → lo ≤ lo) ∧ (∀ i : ℕ, lo ≤ i → i < lo → p i = false) ∧
            (∀ i : ℕ, lo ≤ i → i < hi → p i = true)
          refine ⟨by omega, fun _ => Nat.le_refl _, fun i h1' h2' => ?_, fun i h1' h2' => ?_⟩
          · exfalso
            omega
          · have hil : i = lo := by omega
            rw [hil]
            exact hp
        · rw [ite_neg_aux hp]
          show hi ≤ hi ∧ (lo ≤ hi → lo ≤ hi) ∧ (∀ i : ℕ, lo ≤ i → i < hi → p i = false) ∧
            (∀ i : ℕ, hi ≤ i → i < hi → p i = true)
          refine ⟨Nat.le_refl _, fun h => h, fun i h1' h2' => ?_, fun i h1' h2' => ?_⟩
          · have hil : i = lo := by omega
            rw [hil]
            cases hpl : p lo
            · rfl
            · exact absurd hpl hp
          · exfalso
            omega
      · rw [searchWithin_nil_aux p ev h1 h2]
        show hi ≤ hi ∧ (lo ≤ hi → lo ≤ hi) ∧ (∀ i : ℕ, lo ≤ i → i < hi → p i = false) ∧
          (∀ i : ℕ, hi ≤ i → i < hi → p i = true)
        refine ⟨Nat.le_refl _, fun h => h, fun i h1' h2' => ?_, fun i h1' h2' => ?_⟩
        · exfalso
          omega
        · exfalso
          omega

/-- `searchWithin` on a range of at most `2^k` indices makes at most `k + 1` evaluations. -/
private theorem searchWithin_evals_aux (p : ℕ → Bool) : ∀ (k lo hi ev : ℕ), hi - lo ≤ 2 ^ k →
    (searchWithin p lo hi ev).2 ≤ ev + k + 1
  | 0, lo, hi, ev, hn => by
    have h0 : (2 : ℕ) ^ 0 = 1 := rfl
    have h1 : ¬ lo + 1 < hi := by omega
    by_cases h2 : lo < hi
    · rw [searchWithin_one_aux p ev h1 h2]
      by_cases hp : p lo = true
      · rw [ite_pos_aux hp]
        all_goals (show ev + 1 ≤ ev + 0 + 1; omega)
      · rw [ite_neg_aux hp]
        all_goals (show ev + 1 ≤ ev + 0 + 1; omega)
    · rw [searchWithin_nil_aux p ev h1 h2]
      show ev ≤ ev + 0 + 1
      omega
  | k + 1, lo, hi, ev, hn => by
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
      first
      | (rw [Nat.pow_succ, Nat.mul_comm]; done)
      | (rw [Nat.pow_succ, Nat.mul_comm])
      | simp [Nat.pow_succ, Nat.mul_comm]
    by_cases h1 : lo + 1 < hi
    · rw [searchWithin_step_aux p ev h1]
      by_cases hp : p ((lo + hi) / 2) = true
      · rw [ite_pos_aux hp]
        have h3 := searchWithin_evals_aux p k lo ((lo + hi) / 2) (ev + 1)
          (show (lo + hi) / 2 - lo ≤ 2 ^ k by omega)
        omega
      · rw [ite_neg_aux hp]
        have h3 := searchWithin_evals_aux p k ((lo + hi) / 2) hi (ev + 1)
          (show hi - (lo + hi) / 2 ≤ 2 ^ k by omega)
        omega
    · by_cases h2 : lo < hi
      · rw [searchWithin_one_aux p ev h1 h2]
        by_cases hp : p lo = true
        · rw [ite_pos_aux hp]
          show ev + 1 ≤ ev + (k + 1) + 1
          omega
        · rw [ite_neg_aux hp]
          show ev + 1 ≤ ev + (k + 1) + 1
          omega
      · rw [searchWithin_nil_aux p ev h1 h2]
        show ev ≤ ev + (k + 1) + 1
        omega

private theorem decide_eq_false_iff_aux {p : Prop} [Decidable p] : decide p = false ↔ ¬ p := by
  constructor
  · intro h hp
    rw [decide_eq_true hp] at h
    cases h
  · exact decide_false_aux

/-- `getD` of a list of encodings, in range. -/
private theorem getD_enc_aux (d : Numbers.HeapCode) : ∀ (ls : List Labels.Label) (i : ℕ) (hi : i < ls.length),
    (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i d =
      Numbers.HeapCode.mk (Labels.enc (ls[i]'hi))
  | [], i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, 0, _ => by
    first
    | rfl
    | simp
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by
      have h0 : (x :: xs).length = xs.length + 1 := rfl
      omega
    have e : ((x :: xs).map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD (i + 1) d =
        (xs.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i d := by
      first
      | rfl
      | simp
    rw [e, getD_enc_aux d xs i hi']
    all_goals rfl

private theorem getElem_mem_aux {α : Type} : ∀ (l : List α) (i : ℕ) (hi : i < l.length), l[i]'hi ∈ l
  | [], i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, 0, _ => List.Mem.head _
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by
      have h0 : (x :: xs).length = xs.length + 1 := rfl
      omega
    show xs[i]'hi' ∈ x :: xs
    exact List.Mem.tail _ (getElem_mem_aux xs i hi')

/-- `Pairwise`, read at two indices. -/
private theorem pairwise_getElem_aux {α : Type} {R : α → α → Prop} : ∀ (l : List α), l.Pairwise R →
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → R (l[i]'hi) (l[j]'hj)
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, h, i, j, hi, hj, hij => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    have hl : (x :: xs).length = xs.length + 1 := rfl
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j =>
      have hj' : j < xs.length := by omega
      cases i with
      | zero =>
        show R x (xs[j]'hj')
        exact h1 _ (getElem_mem_aux xs j hj')
      | succ i =>
        have hi' : i < xs.length := by omega
        show R (xs[i]'hi') (xs[j]'hj')
        exact pairwise_getElem_aux xs h2 i j hi' hj' (by omega)

/-- `subtreeAt`'s two searches, on any list and node whose two predicates are monotone as Lem-Order (c) needs: the first
index whose cell is not strictly left of the node, then the first index from there whose cell is not below it. -/
private theorem subtreeAt_generic_aux (L : List Numbers.HeapCode) (U : Numbers.HeapCode)
    (H1 : ∀ i j : ℕ, i ≤ j → j < L.length → (!(strictLeftOf (L.getD i Numbers.rootCode) U)) = true →
      (!(strictLeftOf (L.getD j Numbers.rootCode) U)) = true)
    (H2 : ∀ i j : ℕ, i ≤ j → j < L.length → (!(strictLeftOf (L.getD i Numbers.rootCode) U)) = true →
      (!(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode))) = true →
      (!(Numbers.isAncestorOrSelf U (L.getD j Numbers.rootCode))) = true) :
    (subtreeAtLower L U).1 ≤ (subtreeAtUpper L U).1 ∧ (subtreeAtUpper L U).1 ≤ L.length ∧
      (∀ i : ℕ, i < (subtreeAtLower L U).1 → (!(strictLeftOf (L.getD i Numbers.rootCode) U)) = false) ∧
      (∀ i : ℕ, (subtreeAtLower L U).1 ≤ i → i < (subtreeAtUpper L U).1 →
        (!(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode))) = false) ∧
      (∀ i : ℕ, (subtreeAtUpper L U).1 ≤ i → i < L.length →
        (!(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode))) = true) := by
  have s1 : (subtreeAtLower L U).1 ≤ L.length ∧ (0 ≤ L.length → 0 ≤ (subtreeAtLower L U).1) ∧
      (∀ i : ℕ, 0 ≤ i → i < (subtreeAtLower L U).1 → (!(strictLeftOf (L.getD i Numbers.rootCode) U)) = false) ∧
      (∀ i : ℕ, (subtreeAtLower L U).1 ≤ i → i < L.length →
        (!(strictLeftOf (L.getD i Numbers.rootCode) U)) = true) :=
    searchWithin_spec_aux (fun (i : ℕ) => !(strictLeftOf (L.getD i Numbers.rootCode) U)) L.length 0 L.length 0
      (Nat.sub_le _ _) (fun i j _ hij hj h => H1 i j hij hj h)
  obtain ⟨a1, _, a3, a4⟩ := s1
  have s2 : (subtreeAtUpper L U).1 ≤ L.length ∧
      ((subtreeAtLower L U).1 ≤ L.length → (subtreeAtLower L U).1 ≤ (subtreeAtUpper L U).1) ∧
      (∀ i : ℕ, (subtreeAtLower L U).1 ≤ i → i < (subtreeAtUpper L U).1 →
        (!(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode))) = false) ∧
      (∀ i : ℕ, (subtreeAtUpper L U).1 ≤ i → i < L.length →
        (!(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode))) = true) :=
    searchWithin_spec_aux (fun (i : ℕ) => !(Numbers.isAncestorOrSelf U (L.getD i Numbers.rootCode)))
      (L.length - (subtreeAtLower L U).1) (subtreeAtLower L U).1 L.length 0 (Nat.le_refl _)
      (fun i j hi hij hj h => H2 i j hij hj (a4 i hi (show i < L.length by omega)) h)
  obtain ⟨b1, b2, b3, b4⟩ := s2
  exact ⟨b2 a1, b1, fun i hi => a3 i (Nat.zero_le _) hi, b3, b4⟩

/-! ### Lem-Order (c): `subtreeAt` -/

/-- **B6: Lem-Order (c), the interval.** Let the labels `ls` (`ℓ_0, ..., ℓ_{N-1}`) be listed in left-right order with
equal entries adjacent (their distinct entries an antichain), and let no `ℓ_i` be a strict ancestor of `u`. Then
`subtreeAt` returns `(lo, up)` with `lo ≤ up ≤ N`, and `I(u) = {i : ℓ_i ⊑ u}` is the interval `[lo, up)` (an empty one
is `(0, 0)`, the code's `normalise`). -/
theorem lem_order_c {ls : List Labels.Label}
    (hs : ls.Pairwise fun (a b : Labels.Label) => a = b ∨ Labels.IsStrictLeftOf a b) {u : Labels.Label}
    (hu : ∀ l ∈ ls, ¬ Labels.IsAncestorOf l u) :
    ∃ lo up : ℕ,
      subtreeAt (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u)) = (lo, up) ∧
        lo ≤ up ∧ up ≤ ls.length ∧
          ∀ (i : ℕ) (hi : i < ls.length), (lo ≤ i ∧ i < up) ↔ Labels.AncOrSelf u ls[i] := by
  have hlen : (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).length = ls.length := by
    first
    | exact List.length_map _ _
    | exact List.length_map _
    | simp
  have hp1 : ∀ (i : ℕ) (hi : i < ls.length),
      (!(strictLeftOf ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i
        Numbers.rootCode) (Numbers.HeapCode.mk (Labels.enc u)))) = true ↔
        ¬ Labels.IsStrictLeftOf (ls[i]'hi) u := by
    intro i hi
    rw [getD_enc_aux _ ls i hi, strictLeftOf_enc, not_true_aux]
    exact decide_eq_false_iff_aux
  have hp2 : ∀ (i : ℕ) (hi : i < ls.length),
      (!(Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc u))
        ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i Numbers.rootCode))) = true ↔
        ¬ Labels.AncOrSelf u (ls[i]'hi) := by
    intro i hi
    rw [getD_enc_aux _ ls i hi, Numbers.isAncestorOrSelf_enc, not_true_aux]
    exact decide_eq_false_iff_aux
  have H1 : ∀ i j : ℕ, i ≤ j → j < (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).length →
      (!(strictLeftOf ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i
        Numbers.rootCode) (Numbers.HeapCode.mk (Labels.enc u)))) = true →
      (!(strictLeftOf ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD j
        Numbers.rootCode) (Numbers.HeapCode.mk (Labels.enc u)))) = true := by
    intro i j hij hj hpi
    rw [hlen] at hj
    have hi : i < ls.length := by omega
    apply (hp1 j hj).mpr
    intro hjl
    apply (hp1 i hi).mp hpi
    rcases Nat.lt_or_ge i j with hlt | hge
    · rcases pairwise_getElem_aux ls hs i j hi hj hlt with heq | hl
      · rw [heq]
        exact hjl
      · exact Labels.leftRight_trans hl hjl
    · have hij' : i = j := by omega
      subst hij'
      exact hjl
  have H2 : ∀ i j : ℕ, i ≤ j → j < (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).length →
      (!(strictLeftOf ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i
        Numbers.rootCode) (Numbers.HeapCode.mk (Labels.enc u)))) = true →
      (!(Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc u))
        ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD i Numbers.rootCode))) = true →
      (!(Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc u))
        ((ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)).getD j Numbers.rootCode))) = true := by
    intro i j hij hj hpi hqi
    rw [hlen] at hj
    have hi : i < ls.length := by omega
    have hnl : ¬ Labels.IsStrictLeftOf (ls[i]'hi) u := (hp1 i hi).mp hpi
    have hna : ¬ Labels.AncOrSelf u (ls[i]'hi) := (hp2 i hi).mp hqi
    apply (hp2 j hj).mpr
    intro hju
    apply hna
    rcases Nat.lt_or_ge i j with hlt | hge
    · rcases pairwise_getElem_aux ls hs i j hi hj hlt with heq | hl
      · rw [heq]
        exact hju
      · by_cases h1 : Labels.AncOrSelf u (ls[i]'hi)
        · exact h1
        · by_cases h2 : Labels.AncOrSelf (ls[i]'hi) u
          · have h3 : ls[i]'hi = u := by
              by_cases h4 : ls[i]'hi = u
              · exact h4
              · exact absurd (isAnc_of_anc_ne_aux h2 h4) (hu _ (getElem_mem_aux ls i hi))
            rw [h3]
            exact Labels.ancOrSelf_refl u
          · rcases Labels.not_nested_total h2 h1 with h5 | h5
            · exact absurd h5 hnl
            · exact absurd hl (Labels.leftRight_asymm (strictLeft_of_anc_aux h5 hju (Labels.ancOrSelf_refl _)))
    · have hij' : i = j := by omega
      subst hij'
      exact hju
  obtain ⟨g1, g2, g3, g4, g5⟩ := subtreeAt_generic_aux
    (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) (Numbers.HeapCode.mk (Labels.enc u)) H1 H2
  rw [hlen] at g2 g5
  have hchar : ∀ (i : ℕ) (hi : i < ls.length),
      ((subtreeAtLower (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u))).1 ≤ i ∧
        i < (subtreeAtUpper (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u))).1) ↔ Labels.AncOrSelf u (ls[i]'hi) := by
    intro i hi
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (not_false_aux _).mp (g4 i h1 h2)
      rw [getD_enc_aux _ ls i hi] at h3
      exact (isAnc_enc_iff_aux u _).mp h3
    · intro hanc
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_ge i (subtreeAtLower (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u))).1 with hlt | hge
        · exfalso
          have h5 := (not_false_aux _).mp (g3 i hlt)
          rw [getD_enc_aux _ ls i hi, strictLeftOf_enc] at h5
          exact (Labels.strictLeft_not_nested (of_decide_eq_true h5)).2 hanc
        · exact hge
      · rcases Nat.lt_or_ge i (subtreeAtUpper (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u))).1 with hlt | hge
        · exact hlt
        · exfalso
          exact (hp2 i hi).mp (g5 i hge hi) hanc
  by_cases heq : (subtreeAtUpper (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
      (Numbers.HeapCode.mk (Labels.enc u))).1 =
    (subtreeAtLower (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
      (Numbers.HeapCode.mk (Labels.enc u))).1
  · refine ⟨0, 0, ?_, Nat.le_refl _, Nat.zero_le _, fun i hi => ?_⟩
    · unfold subtreeAt
      rw [ite_pos_aux heq]
    · rw [← hchar i hi]
      constructor
      · rintro ⟨_, h⟩
        exact absurd h (Nat.not_lt_zero _)
      · rintro ⟨h1, h2⟩
        exfalso
        omega
  · refine ⟨_, _, ?_, g1, g2, hchar⟩
    unfold subtreeAt
    rw [ite_neg_aux heq]

/-- **B6: Lem-Order (c), the count.** `subtreeAt` evaluates label predicates at most `2(⌈log₂ N⌉ + 1)` times
(`⌈log₂ N⌉` is `Nat.clog 2 N`), on every list and node: each of its two searches halves its range, rounding up,
at each evaluation until one index is left, then tests that index once. -/
theorem lem_order_c_count (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) :
    subtreeAtEvals ls u ≤ 2 * (Nat.clog 2 ls.length + 1) := by
  have hpow : ls.length ≤ 2 ^ Nat.clog 2 ls.length := by
    first
    | exact Nat.le_pow_clog (by decide) _
    | exact (Nat.clog_le_iff_le_pow (by decide)).mp (Nat.le_refl _)
  have h1 := searchWithin_evals_aux (fun (i : ℕ) => !(strictLeftOf (ls.getD i Numbers.rootCode) u))
    (Nat.clog 2 ls.length) 0 ls.length 0 (show ls.length - 0 ≤ 2 ^ Nat.clog 2 ls.length by omega)
  have h2 := searchWithin_evals_aux (fun (i : ℕ) => !(Numbers.isAncestorOrSelf u (ls.getD i Numbers.rootCode)))
    (Nat.clog 2 ls.length) (subtreeAtLower ls u).1 ls.length 0
    (show ls.length - (subtreeAtLower ls u).1 ≤ 2 ^ Nat.clog 2 ls.length by omega)
  have e1 : (subtreeAtLower ls u).2 =
      (searchWithin (fun (i : ℕ) => !(strictLeftOf (ls.getD i Numbers.rootCode) u)) 0 ls.length 0).2 := rfl
  have e2 : (subtreeAtUpper ls u).2 =
      (searchWithin (fun (i : ℕ) => !(Numbers.isAncestorOrSelf u (ls.getD i Numbers.rootCode)))
        (subtreeAtLower ls u).1 ls.length 0).2 := rfl
  show (subtreeAtLower ls u).2 + (subtreeAtUpper ls u).2 ≤ 2 * (Nat.clog 2 ls.length + 1)
  omega

end ProveDog.RegularPaving.Pavings

#print axioms ProveDog.RegularPaving.Pavings.lrKey_enc
#print axioms ProveDog.RegularPaving.Pavings.lrKey_lt_iff
#print axioms ProveDog.RegularPaving.Pavings.sortLR_enc
#print axioms ProveDog.RegularPaving.Pavings.strictLeftOf_enc
#print axioms ProveDog.RegularPaving.Pavings.preLe_enc
#print axioms ProveDog.RegularPaving.Pavings.strictAncestors_enc
#print axioms ProveDog.RegularPaving.Pavings.internalOf_enc
#print axioms ProveDog.RegularPaving.Pavings.sortAntichain_spec
#print axioms ProveDog.RegularPaving.Pavings.sortAntichain_of_canonical
#print axioms ProveDog.RegularPaving.Pavings.antichain_eq_iff
#print axioms ProveDog.RegularPaving.Pavings.sortAntichain_error
#print axioms ProveDog.RegularPaving.Pavings.sortAntichain_enc
#print axioms ProveDog.RegularPaving.Pavings.mkPaving_spec
#print axioms ProveDog.RegularPaving.Pavings.mkPaving_of_canonical
#print axioms ProveDog.RegularPaving.Pavings.paving_eq_iff
#print axioms ProveDog.RegularPaving.Pavings.mkPaving_enc
#print axioms ProveDog.RegularPaving.Pavings.rootPaving_spec
#print axioms ProveDog.RegularPaving.Pavings.pavingOf_canonical
#print axioms ProveDog.RegularPaving.Pavings.pavingLeaves_enc
#print axioms ProveDog.RegularPaving.Pavings.pavingUnion_canonical
#print axioms ProveDog.RegularPaving.Pavings.pavingUnion_enc
#print axioms ProveDog.RegularPaving.Pavings.rpUnion_enc
#print axioms ProveDog.RegularPaving.Pavings.valueAt_upVal
#print axioms ProveDog.RegularPaving.Pavings.mrpOperate_enc
#print axioms ProveDog.RegularPaving.Pavings.minimalCompletion_canonical
#print axioms ProveDog.RegularPaving.Pavings.minimalCompletion_enc
#print axioms ProveDog.RegularPaving.Pavings.refines_enc
#print axioms ProveDog.RegularPaving.Pavings.refines_pavingLeaves
#print axioms ProveDog.RegularPaving.Pavings.lem_order_c
#print axioms ProveDog.RegularPaving.Pavings.lem_order_c_count
