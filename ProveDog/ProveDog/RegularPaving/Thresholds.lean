/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Thresholds
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Numbers
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.CountTables
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.SDiff

/-!
# L1 of the L1MDE spines, the threshold paving: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Thresholds. Of
the three layers (definitions, statements, proofs), this is the proof layer. The computable threshold paving (layer C:
`nodeCountsLevels`, `unionLeft`, `nodeCounts`, `thresholdInternal`, `condG`, `leavesOf`, `thresholdPaving`, `sStar`)
lives in the Defs layer, `ProveDogDefs.ProveDog.RegularPaving.Thresholds`, and each theorem below is stated, with the
same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.RegularPaving.Thresholds`, which this module never imports. It imports the Defs layers the
Statements layer imports, the proof modules of Numbers (`codeDepth_enc`, `valid_enc`, `childCode_enc`), Labels
(`enc_injective`, `enc_dec`, `enc_parent`, `enc_pos`), CountMap (`atDepth_zero`, `atDepth_add`, `coarsen_coarsen`),
CountTables (`normalize_canonical`, `emptyCT_canonical`, `countOf_canonical`, `normalize_countTable_eq_iff`,
`countAt_normalize`, `countOf_valid`, `coarsen_valid`, `countOf_enc`, `coarsen_enc`, `countAt_enc`, `mass_enc`,
`total_enc`) and ThresholdPaving (`mem_internalSet_iff`, `ancClosed_internalSet`, `mem_leafSet`, `isLeafD_iff`,
`internalD_iff`, `card_leafSet`, `card_leafSet_le`, `leaf_mass_le`, `isLeaf_root_iff`, `isLeaf_cons_iff`,
`mass_child_le`, `mem_children`, `root_mem`), all cited under their Statements names, never re-proved, and narrow
Mathlib. No Pavings theorem is used: only Pavings' definitions (`Paving`, its `Canonical`, `codeSet`, `pavingLeaves`,
`sortLR`, `memCodes`, `internalOk`).

The book, Dfn-Threshold and Lem-Threshold. How the proofs go:
- The node counts (C side). The count of `unionLeft a b` at a code is `a`'s there, or `b`'s listed counts summed when
  `a` has none (CountTables' `countAt_normalize`). On a valid table of depth `D` the levels of `nodeCounts` sit at the
  depths `D, D - 1, ..., 0`, so the fold keeps, at each code, the one level of its depth; that level's count is
  CountTables' `mass` there: at the level itself by `countAt_normalize`, below it because halving a depth-`(k + 1)`
  table is `coarsen k`, read back as count maps by CountTables' `coarsen_enc` and `mass_enc` and closed by CountMap's
  `coarsen_coarsen` (`countAt_nodeCounts`).
- The bridges (B3). Through `enc`, CountTables' `mass_enc` and `countOf_enc` carry `nodeCounts` to CountMap's `mass`;
  `thresholdPaving`'s internal nodes are those of `#(u) > cap` and `|u| < D` (`mem_thresholdInternal`), which is
  ThresholdPaving's `InternalD`, so its `internalSet` (`mem_internalSet_iff`); `leavesOf` is ThresholdPaving's
  `leavesOf` by its two cases (the root alone, or the children not internal: `mem_children`, `root_mem`). Each is proved
  for any valid depth-`D` table against its read-back count map, and the `countOf` statements are its instances.
- The B6 statements of `s*_D` transport ThresholdPaving's theorems across these bridges: `card_leafSet` and
  `card_leafSet_le` (a strictly ascending list of codes has the length of the finite set of labels it encodes),
  `internalD_iff` with (G) read back entry by entry, `mem_leafSet`, `isLeafD_iff`, `leaf_mass_le`, `isLeaf_root_iff`
  and `isLeaf_cons_iff`; monotonicity for `thresholdPaving_canonical` is ThresholdPaving's `mass_child_le`. The generic
  statements (`mem_thresholdInternal`, `thresholdInternal_paving`, `leavesOf_thresholdInternal_le`) hold for any count
  table, so they have no F counterpart and are proved on C directly, from the definitions.

The private helpers (suffix `_aux`) re-prove the list facts the built release modules re-prove (membership in a cons,
an append, a filter, a flat map; NeighbourLabels' and Labels' helpers are private there), read Pavings' sets of codes
(`codeSet` is strictly ascending and holds its input's codes; `sortLR` is a permutation, core's `List.mergeSort_perm`),
and carry the C-side bookkeeping (`sumAt`, the listed counts at a code; the count at a listed code of a canonical
table). Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Thresholds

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

/-- `map` along two functions that agree on the list. -/
private theorem map_congr_aux {α β : Type} (f g : α → β) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, h x (List.Mem.head _),
      map_congr_aux f g l (fun y hy => h y (List.Mem.tail _ hy))]

/-- `map` along a function that fixes every entry. -/
private theorem map_fix_aux {α : Type} (f : α → α) : ∀ l : List α, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, h x (List.Mem.head _), map_fix_aux f l (fun y hy => h y (List.Mem.tail _ hy))]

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

/-! ### Helpers (private): `List.any` and `decide` -/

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

private theorem decide_false_aux {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by
  cases hd : decide p
  · rfl
  · rw [decide_eq_true_eq] at hd
    exact absurd hd h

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

/-- The depth of a valid code is the length of its decoding. -/
private theorem codeDepth_dec_aux {v : Numbers.HeapCode} (hv : v.Valid) :
    Numbers.codeDepth v = (Labels.dec v.val).length := by
  have h := codeDepth_enc_aux (Labels.dec v.val)
  rw [← code_eq_enc_dec_aux hv] at h
  exact h

/-- A code at most `1` has depth `0` (`codeDepth`'s first case). -/
private theorem codeDepth_le_one_aux {v : Numbers.HeapCode} (h : v.val ≤ 1) : Numbers.codeDepth v = 0 := by
  show Numbers.codeDepthGo v.val = 0
  rw [Numbers.codeDepthGo, dif_pos h]

/-- Halving a code above the root lowers its depth by one (`codeDepth`'s second case). -/
private theorem codeDepth_half_aux {v : Numbers.HeapCode} (h : 1 < v.val) :
    Numbers.codeDepth v = Numbers.codeDepth (Numbers.HeapCode.mk (v.val / 2)) + 1 := by
  show Numbers.codeDepthGo v.val = Numbers.codeDepthGo (v.val / 2) + 1
  rw [Numbers.codeDepthGo, dif_neg (show ¬ v.val ≤ 1 by omega)]
  all_goals omega

/-! ### Helpers (private): the listed counts at a code -/

/-- The counts listed at the code `v`, summed (CountTables' `countAt_normalize`'s right side). -/
private def sumAt (L : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) : ℕ :=
  ((L.filter fun (e : Numbers.HeapCode × ℕ) => e.1 == v).map Prod.snd).sum

/-- CountTables' `countAt_normalize`, through `sumAt`. -/
private theorem countAt_normalize_aux (l : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) :
    CountTables.countAt (CountTables.normalize l) v = sumAt l v :=
  CountTables.countAt_normalize l v

private theorem sumAt_nil_aux (v : Numbers.HeapCode) : sumAt [] v = 0 := rfl

private theorem sumAt_cons_pos_aux {v : Numbers.HeapCode} {e : Numbers.HeapCode × ℕ}
    (L : List (Numbers.HeapCode × ℕ)) (h : e.1 = v) : sumAt (e :: L) v = e.2 + sumAt L v := by
  unfold sumAt
  rw [filter_cons_pos_aux (fun (x : Numbers.HeapCode × ℕ) => x.1 == v) e L (beq_iff_eq.mpr h), List.map_cons,
    List.sum_cons]

private theorem sumAt_cons_neg_aux {v : Numbers.HeapCode} {e : Numbers.HeapCode × ℕ}
    (L : List (Numbers.HeapCode × ℕ)) (h : e.1 ≠ v) : sumAt (e :: L) v = sumAt L v := by
  unfold sumAt
  rw [filter_cons_neg_aux (fun (x : Numbers.HeapCode × ℕ) => x.1 == v) e L (fun h' => h (beq_iff_eq.mp h'))]

private theorem sumAt_append_aux (v : Numbers.HeapCode) :
    ∀ (L₁ L₂ : List (Numbers.HeapCode × ℕ)), sumAt (L₁ ++ L₂) v = sumAt L₁ v + sumAt L₂ v
  | [], L₂ => by
    rw [List.nil_append, sumAt_nil_aux, Nat.zero_add]
  | e :: L₁, L₂ => by
    rw [List.cons_append]
    by_cases h : e.1 = v
    · rw [sumAt_cons_pos_aux _ h, sumAt_cons_pos_aux _ h, sumAt_append_aux v L₁ L₂]
      all_goals omega
    · rw [sumAt_cons_neg_aux _ h, sumAt_cons_neg_aux _ h, sumAt_append_aux v L₁ L₂]

private theorem sumAt_eq_zero_aux (v : Numbers.HeapCode) :
    ∀ L : List (Numbers.HeapCode × ℕ), (∀ e ∈ L, e.1 ≠ v) → sumAt L v = 0
  | [], _ => rfl
  | e :: L, h => by
    rw [sumAt_cons_neg_aux L (h e (List.Mem.head _))]
    exact sumAt_eq_zero_aux v L (fun x hx => h x (List.Mem.tail _ hx))

private theorem exists_of_sumAt_ne_zero_aux (v : Numbers.HeapCode) :
    ∀ L : List (Numbers.HeapCode × ℕ), sumAt L v ≠ 0 → ∃ e ∈ L, e.1 = v
  | [], h => absurd (sumAt_nil_aux v) h
  | e :: L, h => by
    by_cases he : e.1 = v
    · exact ⟨e, List.Mem.head _, he⟩
    · rw [sumAt_cons_neg_aux L he] at h
      obtain ⟨x, hx, hxv⟩ := exists_of_sumAt_ne_zero_aux v L h
      exact ⟨x, List.Mem.tail _ hx, hxv⟩

/-- A filter that keeps every pair at `v` keeps the sum at `v`. -/
private theorem sumAt_filter_keep_aux (v : Numbers.HeapCode) (q : Numbers.HeapCode × ℕ → Bool) :
    ∀ L : List (Numbers.HeapCode × ℕ), (∀ e ∈ L, e.1 = v → q e = true) → sumAt (L.filter q) v = sumAt L v
  | [], _ => rfl
  | e :: L, h => by
    have ih := sumAt_filter_keep_aux v q L (fun x hx => h x (List.Mem.tail _ hx))
    by_cases hq : q e = true
    · rw [filter_cons_pos_aux q e L hq]
      by_cases he : e.1 = v
      · rw [sumAt_cons_pos_aux _ he, sumAt_cons_pos_aux _ he, ih]
      · rw [sumAt_cons_neg_aux _ he, sumAt_cons_neg_aux _ he, ih]
    · rw [filter_cons_neg_aux q e L hq]
      have he : e.1 ≠ v := fun he => hq (h e (List.Mem.head _) he)
      rw [sumAt_cons_neg_aux _ he, ih]

/-- A filter that drops every pair at `v` leaves no count at `v`. -/
private theorem sumAt_filter_drop_aux (v : Numbers.HeapCode) (q : Numbers.HeapCode × ℕ → Bool)
    (L : List (Numbers.HeapCode × ℕ)) (h : ∀ e ∈ L, e.1 = v → q e = false) : sumAt (L.filter q) v = 0 := by
  apply sumAt_eq_zero_aux
  intro e he hev
  obtain ⟨he1, he2⟩ := (mem_filter_aux q e L).mp he
  rw [h e he1 hev] at he2
  exact absurd he2 (by decide)

/-! ### Helpers (private): the count at a code -/

/-- `countAt`'s lookup is `0`, or the count of a listed pair at the code. -/
private theorem countAtGo_cases_aux (v : Numbers.HeapCode) : ∀ L : List (Numbers.HeapCode × ℕ),
    CountTables.countAtGo v L = 0 ∨ ∃ e ∈ L, e.1 = v ∧ CountTables.countAtGo v L = e.2
  | [] => Or.inl rfl
  | e :: L => by
    by_cases h : e.1 = v
    · have he : CountTables.countAtGo v (e :: L) = e.2 := by
        show (if e.1 = v then e.2 else CountTables.countAtGo v L) = e.2
        rw [if_pos h]
      exact Or.inr ⟨e, List.Mem.head _, h, he⟩
    · have he : CountTables.countAtGo v (e :: L) = CountTables.countAtGo v L := by
        show (if e.1 = v then e.2 else CountTables.countAtGo v L) = CountTables.countAtGo v L
        rw [if_neg h]
      rw [he]
      rcases countAtGo_cases_aux v L with h0 | ⟨x, hx, hxv, hxc⟩
      · exact Or.inl h0
      · exact Or.inr ⟨x, List.Mem.tail _ hx, hxv, hxc⟩

private theorem countAtGo_of_not_mem_aux (v : Numbers.HeapCode) :
    ∀ L : List (Numbers.HeapCode × ℕ), (∀ e ∈ L, e.1 ≠ v) → CountTables.countAtGo v L = 0
  | [], _ => rfl
  | e :: L, h => by
    show (if e.1 = v then e.2 else CountTables.countAtGo v L) = 0
    rw [if_neg (h e (List.Mem.head _))]
    exact countAtGo_of_not_mem_aux v L (fun x hx => h x (List.Mem.tail _ hx))

/-- On a list strictly ascending by code, the lookup at a listed code finds that pair. -/
private theorem countAtGo_of_mem_aux : ∀ (L : List (Numbers.HeapCode × ℕ)) (e : Numbers.HeapCode × ℕ),
    L.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → e ∈ L → CountTables.countAtGo e.1 L = e.2
  | [], _, _, he => (not_mem_nil_aux he).elim
  | x :: L, e, hp, he => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hp
    rcases mem_cons_iff_aux.mp he with hex | he'
    · show (if x.1 = e.1 then x.2 else CountTables.countAtGo e.1 L) = e.2
      rw [hex, if_pos (rfl : x.1 = x.1)]
    · have hne : x.1 ≠ e.1 := fun h => by
        have hlt : x.1.val < e.1.val := h1 e he'
        rw [h] at hlt
        exact Nat.lt_irrefl _ hlt
      show (if x.1 = e.1 then x.2 else CountTables.countAtGo e.1 L) = e.2
      rw [if_neg hne]
      exact countAtGo_of_mem_aux L e h2 he'

/-- On a canonical table, the count at a listed code is that pair's count. -/
private theorem countAt_of_mem_aux {t : CountTables.CountTable} (ht : t.Canonical) {e : Numbers.HeapCode × ℕ}
    (he : e ∈ t.entries) : CountTables.countAt t e.1 = e.2 :=
  countAtGo_of_mem_aux t.entries e ht.1 he

private theorem countAt_ne_zero_of_mem_aux {t : CountTables.CountTable} (ht : t.Canonical)
    {e : Numbers.HeapCode × ℕ} (he : e ∈ t.entries) : CountTables.countAt t e.1 ≠ 0 := by
  rw [countAt_of_mem_aux ht he]
  exact ht.2 e he

private theorem exists_of_countAt_ne_zero_aux {t : CountTables.CountTable} {v : Numbers.HeapCode}
    (h : CountTables.countAt t v ≠ 0) : ∃ e ∈ t.entries, e.1 = v ∧ CountTables.countAt t v = e.2 := by
  rcases countAtGo_cases_aux v t.entries with h0 | hex
  · exact absurd h0 h
  · exact hex

/-- A valid table counts nothing at the code `0`. -/
private theorem countAt_valid_zero_aux {t : CountTables.CountTable} (ht : t.Valid) {v : Numbers.HeapCode}
    (h0 : v.val = 0) : CountTables.countAt t v = 0 :=
  countAtGo_of_not_mem_aux v t.entries (fun e he hev => by
    have h1 : 1 ≤ e.1.val := ht e he
    rw [hev] at h1
    omega)

/-- On a canonical table, the count at a code is the sum of the listed counts there (CountTables'
`normalize_countTable_eq_iff` and `countAt_normalize`). -/
private theorem countAt_eq_sumAt_aux {a : CountTables.CountTable} (ha : a.Canonical) (v : Numbers.HeapCode) :
    CountTables.countAt a v = sumAt a.entries v := by
  have h1 : CountTables.normalize (CountTables.countTable a) = a := (CountTables.normalize_countTable_eq_iff a).mpr ha
  calc CountTables.countAt a v = CountTables.countAt (CountTables.normalize (CountTables.countTable a)) v := by
        rw [h1]
    _ = sumAt (CountTables.countTable a) v := countAt_normalize_aux _ v

/-- Every code of `normalize l` is a code of `l` (through `insertAdd` and `sumByKey`). -/
private theorem mem_insertAdd_code_aux (x : Numbers.HeapCode × ℕ) :
    ∀ (L : List (Numbers.HeapCode × ℕ)) (e : Numbers.HeapCode × ℕ),
      e ∈ CountTables.insertAdd x L → e.1 = x.1 ∨ ∃ e' ∈ L, e'.1 = e.1
  | [], e, he => by
    have he' : e ∈ [x] := he
    rcases mem_cons_iff_aux.mp he' with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact (not_mem_nil_aux h).elim
  | y :: rest, e, he => by
    have hdef : CountTables.insertAdd x (y :: rest) =
        if x.1.val < y.1.val then x :: y :: rest
        else if x.1.val = y.1.val then (y.1, y.2 + x.2) :: rest
        else y :: CountTables.insertAdd x rest := rfl
    rw [hdef] at he
    by_cases h1 : x.1.val < y.1.val
    · rw [if_pos h1] at he
      rcases mem_cons_iff_aux.mp he with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr ⟨e, h, rfl⟩
    · rw [if_neg h1] at he
      by_cases h2 : x.1.val = y.1.val
      · rw [if_pos h2] at he
        rcases mem_cons_iff_aux.mp he with h | h
        · exact Or.inr ⟨y, List.Mem.head _, (congrArg Prod.fst h).symm⟩
        · exact Or.inr ⟨e, List.Mem.tail _ h, rfl⟩
      · rw [if_neg h2] at he
        rcases mem_cons_iff_aux.mp he with h | h
        · exact Or.inr ⟨y, List.Mem.head _, (congrArg Prod.fst h).symm⟩
        · rcases mem_insertAdd_code_aux x rest e h with h' | ⟨e', he', he'e⟩
          · exact Or.inl h'
          · exact Or.inr ⟨e', List.Mem.tail _ he', he'e⟩

private theorem mem_sumByKey_code_aux : ∀ (l : List (Numbers.HeapCode × ℕ)) (e : Numbers.HeapCode × ℕ),
    e ∈ CountTables.sumByKey l → ∃ e' ∈ l, e'.1 = e.1
  | [], e, he => by
    have he' : e ∈ ([] : List (Numbers.HeapCode × ℕ)) := he
    exact (not_mem_nil_aux he').elim
  | x :: rest, e, he => by
    have he' : e ∈ CountTables.insertAdd x (CountTables.sumByKey rest) := he
    rcases mem_insertAdd_code_aux x (CountTables.sumByKey rest) e he' with h | ⟨e', he'', he'e⟩
    · exact ⟨x, List.Mem.head _, h.symm⟩
    · obtain ⟨e'', he''', he''e⟩ := mem_sumByKey_code_aux rest e' he''
      exact ⟨e'', List.Mem.tail _ he''', he''e.trans he'e⟩

private theorem mem_normalize_code_aux {l : List (Numbers.HeapCode × ℕ)} {e : Numbers.HeapCode × ℕ}
    (he : e ∈ (CountTables.normalize l).entries) : ∃ e' ∈ l, e'.1 = e.1 := by
  have he' : e ∈ (CountTables.sumByKey l).filter fun (x : Numbers.HeapCode × ℕ) => x.2 != 0 := he
  exact mem_sumByKey_code_aux l e ((mem_filter_aux _ e _).mp he').1

/-! ### Helpers (private): `unionLeft` and the levels of `nodeCounts` -/

/-- `unionLeft`'s count: `a`'s, or `b`'s listed counts where `a` has none. -/
private theorem countAt_unionLeft_aux {a : CountTables.CountTable} (ha : a.Canonical) (b : CountTables.CountTable)
    (v : Numbers.HeapCode) :
    CountTables.countAt (unionLeft a b) v =
      if CountTables.countAt a v = 0 then sumAt b.entries v else CountTables.countAt a v := by
  have e1 : CountTables.countAt (unionLeft a b) v =
      sumAt a.entries v +
        sumAt (b.entries.filter fun (e : Numbers.HeapCode × ℕ) =>
          !(a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val)) v := by
    show CountTables.countAt (CountTables.normalize (a.entries ++
        (b.entries.filter fun (e : Numbers.HeapCode × ℕ) =>
          !(a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val)))) v = _
    rw [countAt_normalize_aux, sumAt_append_aux]
  rw [e1, ← countAt_eq_sumAt_aux ha v]
  by_cases h0 : CountTables.countAt a v = 0
  · rw [if_pos h0, h0, Nat.zero_add]
    apply sumAt_filter_keep_aux
    intro e _ hev
    have hnone : ∀ x ∈ a.entries, x.1 ≠ v := fun x hx hxv => by
      have h2 := countAt_ne_zero_of_mem_aux ha hx
      rw [hxv] at h2
      exact h2 h0
    have hany : (a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val) = false := by
      apply any_false_aux
      intro x hx
      show (x.1.val == e.1.val) = false
      cases hb : (x.1.val == e.1.val)
      · rfl
      · exact absurd (heapCode_ext_aux ((beq_iff_eq.mp hb).trans (congrArg Numbers.HeapCode.val hev))) (hnone x hx)
    show (!(a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val)) = true
    rw [hany]
    all_goals rfl
  · rw [if_neg h0]
    obtain ⟨x, hx, hxv⟩ := exists_of_sumAt_ne_zero_aux v a.entries (by
      rw [← countAt_eq_sumAt_aux ha v]
      exact h0)
    have hS : sumAt (b.entries.filter fun (e : Numbers.HeapCode × ℕ) =>
        !(a.entries.any fun (x : Numbers.HeapCode × ℕ) => x.1.val == e.1.val)) v = 0 := by
      apply sumAt_filter_drop_aux
      intro e _ hev
      have hxe : (x.1.val == e.1.val) = true := beq_iff_eq.mpr (by rw [hxv, hev])
      have hany : (a.entries.any fun (y : Numbers.HeapCode × ℕ) => y.1.val == e.1.val) = true :=
        any_true_of_mem_aux (fun (y : Numbers.HeapCode × ℕ) => y.1.val == e.1.val) hxe a.entries hx
      show (!(a.entries.any fun (y : Numbers.HeapCode × ℕ) => y.1.val == e.1.val)) = false
      rw [hany]
      all_goals rfl
    rw [hS, Nat.add_zero]

/-- A fold of `unionLeft` from a canonical table is canonical (each step is a `normalize`). -/
private theorem foldl_unionLeft_canonical_aux : ∀ (Ls : List CountTables.CountTable) (acc : CountTables.CountTable),
    acc.Canonical → (Ls.foldl unionLeft acc).Canonical
  | [], _, h => h
  | b :: Ls, acc, _ => by
    rw [List.foldl_cons]
    exact foldl_unionLeft_canonical_aux Ls (unionLeft acc b) (CountTables.normalize_canonical _)

/-- On a table whose codes all have depth `k`, the count of a node of depth at least `k` is the sum of the listed
counts at it (the coarsening to its depth changes no code). -/
private theorem mass_eq_sumAt_aux {k : ℕ} {m : CountTables.CountTable}
    (hd : ∀ e ∈ m.entries, Numbers.codeDepth e.1 = k) {v : Numbers.HeapCode} (hv : k ≤ Numbers.codeDepth v) :
    CountTables.mass m v = sumAt m.entries v := by
  have hmap : (m.entries.map fun (e : Numbers.HeapCode × ℕ) =>
      (CountTables.truncateTo (Numbers.codeDepth v) e.1, e.2)) = m.entries := by
    apply map_fix_aux
    intro e he
    have hle : Numbers.codeDepth e.1 ≤ Numbers.codeDepth v := by
      rw [hd e he]
      exact hv
    have h1 : CountTables.truncateTo (Numbers.codeDepth v) e.1 = e.1 := by
      unfold CountTables.truncateTo
      rw [if_pos hle]
    show (CountTables.truncateTo (Numbers.codeDepth v) e.1, e.2) = e
    rw [h1]
    all_goals rfl
  show CountTables.countAt (CountTables.normalize (m.entries.map fun (e : Numbers.HeapCode × ℕ) =>
      (CountTables.truncateTo (Numbers.codeDepth v) e.1, e.2))) v = sumAt m.entries v
  rw [hmap]
  exact countAt_normalize_aux _ v

/-- On a table whose codes all have depth `k`, a node deeper than `k` holds no point. -/
private theorem mass_eq_zero_of_deep_aux {k : ℕ} {m : CountTables.CountTable}
    (hd : ∀ e ∈ m.entries, Numbers.codeDepth e.1 = k) {v : Numbers.HeapCode} (hv : k < Numbers.codeDepth v) :
    CountTables.mass m v = 0 := by
  rw [mass_eq_sumAt_aux hd (show k ≤ Numbers.codeDepth v by omega)]
  apply sumAt_eq_zero_aux
  intro e he hev
  have h1 := hd e he
  rw [hev] at h1
  omega

/-- A valid table holds no point at the code `0`. -/
private theorem mass_invalid_aux {t : CountTables.CountTable} (ht : t.Valid) {v : Numbers.HeapCode}
    (h0 : v.val = 0) : CountTables.mass t v = 0 :=
  countAt_valid_zero_aux (CountTables.coarsen_valid _ ht) h0

/-- A node holding a point of a valid table is a valid code. -/
private theorem valid_of_mass_ne_zero_aux {t : CountTables.CountTable} (ht : t.Valid) {u : Numbers.HeapCode}
    (h : CountTables.mass t u ≠ 0) : u.Valid := by
  rcases Nat.eq_zero_or_pos u.val with h0 | hpos
  · exact absurd (mass_invalid_aux ht h0) h
  · show 1 ≤ u.val
    omega

/-- Halving every code of a table at depth `k + 1` is coarsening it to depth `k`. -/
private theorem relabel_half_aux {k : ℕ} {m : CountTables.CountTable}
    (hd : ∀ e ∈ m.entries, Numbers.codeDepth e.1 = k + 1) :
    CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m =
      CountTables.coarsen k m := by
  have hmap : (m.entries.map fun (e : Numbers.HeapCode × ℕ) => (Numbers.HeapCode.mk (e.1.val / 2), e.2)) =
      (m.entries.map fun (e : Numbers.HeapCode × ℕ) => (CountTables.truncateTo k e.1, e.2)) := by
    apply map_congr_aux
    intro e he
    show (Numbers.HeapCode.mk (e.1.val / 2), e.2) = (CountTables.truncateTo k e.1, e.2)
    have hk : ¬ Numbers.codeDepth e.1 ≤ k := by
      rw [hd e he]
      omega
    have hs : Numbers.codeDepth e.1 - k = 1 := by
      rw [hd e he]
      omega
    unfold CountTables.truncateTo
    rw [if_neg hk, hs]
    all_goals (first | rfl | (rw [pow_one]) | simp)
  show CountTables.normalize
      (m.entries.map fun (e : Numbers.HeapCode × ℕ) => (Numbers.HeapCode.mk (e.1.val / 2), e.2)) =
    CountTables.normalize (m.entries.map fun (e : Numbers.HeapCode × ℕ) => (CountTables.truncateTo k e.1, e.2))
  rw [hmap]

/-- Below the depth `k + 1` of a valid table, halving the table keeps the count of every node (CountTables'
`coarsen_enc` and `mass_enc`, CountMap's `coarsen_coarsen`). -/
private theorem mass_relabel_half_aux {k : ℕ} {m : CountTables.CountTable} (hm : m.Valid)
    (hd : ∀ e ∈ m.entries, Numbers.codeDepth e.1 = k + 1) {v : Numbers.HeapCode} (hv : Numbers.codeDepth v ≤ k) :
    CountTables.mass (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m) v =
      CountTables.mass m v := by
  rw [relabel_half_aux hd]
  rcases Nat.eq_zero_or_pos v.val with h0 | hpos
  · rw [mass_invalid_aux (CountTables.coarsen_valid k hm) h0, mass_invalid_aux hm h0]
  · have hvv : v.Valid := by
      show 1 ≤ v.val
      omega
    have hlen : (Labels.dec v.val).length ≤ k := by
      rw [← codeDepth_dec_aux hvv]
      exact hv
    rw [code_eq_enc_dec_aux hvv, CountTables.mass_enc (CountTables.coarsen_valid k hm), CountTables.mass_enc hm,
      CountTables.coarsen_enc]
    unfold CountMap.mass
    rw [CountMap.coarsen_coarsen, show min (Labels.dec v.val).length k = (Labels.dec v.val).length by omega]

/-- The fold of `unionLeft` over the levels of a valid table at depth `k`, from a canonical table that counts only
codes deeper than `k`, adds the table's count `#` at every code. -/
private theorem nodeCounts_levels_aux : ∀ (k : ℕ) (m acc : CountTables.CountTable), m.Valid →
    (∀ e ∈ m.entries, Numbers.codeDepth e.1 = k) → acc.Canonical →
    (∀ w : Numbers.HeapCode, CountTables.countAt acc w ≠ 0 → k < Numbers.codeDepth w) →
    ∀ v : Numbers.HeapCode, CountTables.countAt ((nodeCountsLevels k m).foldl unionLeft acc) v =
      CountTables.countAt acc v + CountTables.mass m v
  | 0, m, acc, _, hd, hacc, hdeep, v => by
    show CountTables.countAt (unionLeft acc m) v = CountTables.countAt acc v + CountTables.mass m v
    rw [countAt_unionLeft_aux hacc m v]
    by_cases h0 : CountTables.countAt acc v = 0
    · rw [if_pos h0, h0, Nat.zero_add, mass_eq_sumAt_aux hd (Nat.zero_le _)]
    · rw [if_neg h0, mass_eq_zero_of_deep_aux hd (hdeep v h0), Nat.add_zero]
  | k + 1, m, acc, hm, hd, hacc, hdeep, v => by
    have hgt : ∀ e ∈ m.entries, 1 < e.1.val := by
      intro e he
      rcases Nat.lt_or_ge 1 e.1.val with h | h
      · exact h
      · have h1 := hd e he
        rw [codeDepth_le_one_aux h] at h1
        omega
    have hm' : (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m).Valid := by
      intro e he
      obtain ⟨e0, he0, he0e⟩ := mem_normalize_code_aux he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he0
      have h3 : e.1 = Numbers.HeapCode.mk (x.1.val / 2) := he0e.symm
      have h2 := hgt x hx
      show 1 ≤ e.1.val
      rw [h3]
      show 1 ≤ x.1.val / 2
      omega
    have hd' : ∀ e ∈ (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m).entries,
        Numbers.codeDepth e.1 = k := by
      intro e he
      obtain ⟨e0, he0, he0e⟩ := mem_normalize_code_aux he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he0
      have h3 : e.1 = Numbers.HeapCode.mk (x.1.val / 2) := he0e.symm
      have h4 := codeDepth_half_aux (hgt x hx)
      rw [hd x hx] at h4
      rw [h3]
      omega
    have hacc' : (unionLeft acc m).Canonical := CountTables.normalize_canonical _
    have hdeep' : ∀ w : Numbers.HeapCode, CountTables.countAt (unionLeft acc m) w ≠ 0 → k < Numbers.codeDepth w := by
      intro w hw
      rw [countAt_unionLeft_aux hacc m w] at hw
      by_cases h0 : CountTables.countAt acc w = 0
      · rw [if_pos h0] at hw
        obtain ⟨e, he, hew⟩ := exists_of_sumAt_ne_zero_aux w m.entries hw
        have h1 := hd e he
        rw [hew] at h1
        omega
      · have h1 := hdeep w h0
        omega
    have ih := nodeCounts_levels_aux k
      (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m) (unionLeft acc m)
      hm' hd' hacc' hdeep' v
    show CountTables.countAt ((nodeCountsLevels k
        (CountTables.relabel (fun (c : Numbers.HeapCode) => Numbers.HeapCode.mk (c.val / 2)) m)).foldl unionLeft
          (unionLeft acc m)) v = _
    rw [ih, countAt_unionLeft_aux hacc m v]
    rcases Nat.lt_or_ge (k + 1) (Numbers.codeDepth v) with hlt | hge
    · -- deeper than this level: no level counts it
      have hS : sumAt m.entries v = 0 := sumAt_eq_zero_aux v m.entries (fun e he hev => by
        have h1 := hd e he
        rw [hev] at h1
        omega)
      rw [mass_eq_zero_of_deep_aux hd' (show k < Numbers.codeDepth v by omega), mass_eq_zero_of_deep_aux hd hlt]
      by_cases h0 : CountTables.countAt acc v = 0
      · rw [if_pos h0, hS, h0]
      · rw [if_neg h0]
    · rcases Nat.lt_or_ge (Numbers.codeDepth v) (k + 1) with hlt' | hge'
      · -- shallower than this level: the next levels count it
        have h0 : CountTables.countAt acc v = 0 := by
          rcases Nat.eq_zero_or_pos (CountTables.countAt acc v) with h | h
          · exact h
          · have h1 := hdeep v (by omega)
            omega
        have hS : sumAt m.entries v = 0 := sumAt_eq_zero_aux v m.entries (fun e he hev => by
          have h1 := hd e he
          rw [hev] at h1
          omega)
        rw [if_pos h0, hS, h0, mass_relabel_half_aux hm hd (show Numbers.codeDepth v ≤ k by omega)]
      · -- at this level
        have h0 : CountTables.countAt acc v = 0 := by
          rcases Nat.eq_zero_or_pos (CountTables.countAt acc v) with h | h
          · exact h
          · have h1 := hdeep v (by omega)
            omega
        rw [if_pos h0, h0, mass_eq_zero_of_deep_aux hd' (show k < Numbers.codeDepth v by omega),
          mass_eq_sumAt_aux hd (show k + 1 ≤ Numbers.codeDepth v by omega)]
        all_goals omega

/-! ### Helpers (private): the sample's count table and the read-back -/

/-- Every code of the count table of the encodings of `xs` encodes a label of `xs`. -/
private theorem countOf_enc_entry_aux {xs : List Labels.Label} {e : Numbers.HeapCode × ℕ}
    (he : e ∈ (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))).entries) :
    ∃ p ∈ xs, e.1 = Numbers.HeapCode.mk (Labels.enc p) := by
  obtain ⟨e0, he0, he0e⟩ := mem_normalize_code_aux he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he0
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨p, hp, he0e.symm⟩

/-- The count table of encodings is valid (CountTables' `countOf_valid`, Numbers' `valid_enc`). -/
private theorem countOf_enc_valid_aux (xs : List Labels.Label) :
    (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))).Valid :=
  CountTables.countOf_valid (fun v hv => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact Numbers.valid_enc p)

/-- The count table of a sample's depth-`dD` labels lists codes of depth `dD`. -/
private theorem countOf_enc_depth_aux {dD : ℕ} {xs : List Labels.Label} (hxs : ∀ x ∈ xs, x.length = dD) :
    ∀ e ∈ (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))).entries,
      Numbers.codeDepth e.1 = dD := by
  intro e he
  obtain ⟨p, hp, hpe⟩ := countOf_enc_entry_aux he
  rw [hpe, codeDepth_enc_aux p]
  exact hxs p hp

/-- The read-back of valid pairs of depth `dD` is a count map at depth `dD` (CountMap's `atDepth_zero`,
`atDepth_add`). -/
private theorem atDepth_readBack_aux {dD : ℕ} : ∀ (L : List (Numbers.HeapCode × ℕ)), (∀ e ∈ L, e.1.Valid) →
    (∀ e ∈ L, Numbers.codeDepth e.1 = dD) →
    CountMap.AtDepth dD ((L.map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum)
  | [], _, _ => by
    rw [List.map_nil]
    first
    | exact CountMap.atDepth_zero dD
    | (rw [List.sum_nil]; exact CountMap.atDepth_zero dD)
  | e :: L, hv, hd => by
    rw [List.map_cons, List.sum_cons]
    refine CountMap.atDepth_add ?_ (atDepth_readBack_aux L (fun x hx => hv x (List.Mem.tail _ hx))
      (fun x hx => hd x (List.Mem.tail _ hx)))
    intro l hl
    have hlx : l = Labels.dec e.1.val := Finset.mem_singleton.1 (Finsupp.support_single_subset hl)
    rw [hlx, ← codeDepth_dec_aux (hv e (List.Mem.head _))]
    exact hd e (List.Mem.head _)

/-- A valid table of depth `dD` reads back as a count map at depth `dD`. -/
private theorem atDepth_of_readBack_aux {dD : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) : CountMap.AtDepth dD c := by
  subst hR
  exact atDepth_readBack_aux (CountTables.countTable t) hv hd

/-- CountTables' `mass_enc`, against a named read-back. -/
private theorem mass_readBack_aux {t : CountTables.CountTable} (hv : t.Valid) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (u : Labels.Label) :
    CountTables.mass t (Numbers.HeapCode.mk (Labels.enc u)) = CountMap.mass c u := by
  subst hR
  exact CountTables.mass_enc hv u

/-- CountTables' `countAt_enc`, against a named read-back. -/
private theorem countAt_readBack_aux {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (p : Labels.Label) :
    CountTables.countAt t (Numbers.HeapCode.mk (Labels.enc p)) = c p := by
  subst hR
  exact CountTables.countAt_enc hc hv p

/-! ### Helpers (private): Pavings' sets of codes -/

private theorem codeSetInsert_cons_aux (c d : Numbers.HeapCode) (ds : List Numbers.HeapCode) :
    Pavings.codeSetInsert c (d :: ds) =
      if c.val < d.val then c :: d :: ds else if c.val = d.val then d :: ds else d :: Pavings.codeSetInsert c ds := by
  first
  | rfl
  | simp only [Pavings.codeSetInsert]

private theorem mem_codeSetInsert_aux (c x : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    x ∈ Pavings.codeSetInsert c L ↔ x = c ∨ x ∈ L
  | [] => by
    show x ∈ [c] ↔ x = c ∨ x ∈ ([] : List Numbers.HeapCode)
    exact mem_cons_iff_aux
  | d :: ds => by
    rw [codeSetInsert_cons_aux]
    by_cases h1 : c.val < d.val
    · rw [if_pos h1, mem_cons_iff_aux]
    · rw [if_neg h1]
      by_cases h2 : c.val = d.val
      · rw [if_pos h2]
        have hcd : c = d := heapCode_ext_aux h2
        constructor
        · intro h
          exact Or.inr h
        · rintro (h | h)
          · rw [h, hcd]
            exact List.Mem.head _
          · exact h
      · rw [if_neg h2, mem_cons_iff_aux, mem_cons_iff_aux, mem_codeSetInsert_aux c x ds]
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
    x ∈ Pavings.codeSet L ↔ x ∈ L
  | [] => Iff.rfl
  | c :: cs => by
    show x ∈ Pavings.codeSetInsert c (Pavings.codeSet cs) ↔ x ∈ c :: cs
    rw [mem_codeSetInsert_aux, mem_codeSet_aux x cs, mem_cons_iff_aux]

private theorem codeSetInsert_sorted_aux (c : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    L.Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val) →
      (Pavings.codeSetInsert c L).Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
  | [], _ => by
    show [c].Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
    exact pairwise_cons_iff_aux.mpr ⟨fun y hy => (not_mem_nil_aux hy).elim, List.Pairwise.nil⟩
  | d :: ds, hp => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp hp
    rw [codeSetInsert_cons_aux]
    by_cases hlt : c.val < d.val
    · rw [if_pos hlt]
      refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, hp⟩
      show c.val < y.val
      rcases mem_cons_iff_aux.mp hy with h | h
      · rw [h]
        exact hlt
      · have h3 : d.val < y.val := h1 y h
        omega
    · rw [if_neg hlt]
      by_cases heq : c.val = d.val
      · rw [if_pos heq]
        exact hp
      · rw [if_neg heq]
        refine pairwise_cons_iff_aux.mpr ⟨fun y hy => ?_, codeSetInsert_sorted_aux c ds h2⟩
        show d.val < y.val
        rcases (mem_codeSetInsert_aux c y ds).mp hy with h | h
        · rw [h]
          omega
        · exact h1 y h

/-- `codeSet` is strictly ascending. -/
private theorem codeSet_sorted_aux : ∀ L : List Numbers.HeapCode,
    (Pavings.codeSet L).Pairwise (fun (x y : Numbers.HeapCode) => x.val < y.val)
  | [] => List.Pairwise.nil
  | c :: cs => codeSetInsert_sorted_aux c (Pavings.codeSet cs) (codeSet_sorted_aux cs)

/-- `sortLR` is a permutation (core's `List.mergeSort_perm`). -/
private theorem mem_sortLR_aux (x : Numbers.HeapCode) (l : List Numbers.HeapCode) :
    x ∈ Pavings.sortLR l ↔ x ∈ l := by
  unfold Pavings.sortLR
  first
  | exact (List.mergeSort_perm _ _).mem_iff
  | exact List.mem_mergeSort
  | simp

/-- `memCodes` (`S.member`) is membership. -/
private theorem memCodes_iff_aux (c : Numbers.HeapCode) (s : List Numbers.HeapCode) :
    Pavings.memCodes c s = true ↔ c ∈ s := by
  constructor
  · intro h
    obtain ⟨d, hd, hdc⟩ := exists_of_any_true_aux (fun (d : Numbers.HeapCode) => d.val == c.val) s h
    have hdc' : d.val = c.val := beq_iff_eq.mp hdc
    rw [← heapCode_ext_aux hdc']
    exact hd
  · intro h
    exact any_true_of_mem_aux (fun (d : Numbers.HeapCode) => d.val == c.val) (beq_iff_eq.mpr rfl) s h

private theorem pavingLeaves_nil_aux : Pavings.pavingLeaves (Pavings.Paving.mk []) = [Numbers.rootCode] := by
  first
  | rfl
  | simp [Pavings.pavingLeaves]

private theorem pavingLeaves_cons_aux (x : Numbers.HeapCode) (xs : List Numbers.HeapCode) :
    Pavings.pavingLeaves (Pavings.Paving.mk (x :: xs)) =
      Pavings.sortLR
        (((x :: xs).flatMap fun (u : Numbers.HeapCode) => [Numbers.childCode u false, Numbers.childCode u true]).filter
          fun (c : Numbers.HeapCode) => !(Pavings.memCodes c (x :: xs))) := by
  first
  | rfl
  | simp [Pavings.pavingLeaves]

/-- The leaves of a paving with internal nodes: the children of the internal nodes that are not internal. -/
private theorem mem_pavingLeaves_cons_aux (x : Numbers.HeapCode) (xs : List Numbers.HeapCode) (c : Numbers.HeapCode) :
    c ∈ Pavings.pavingLeaves (Pavings.Paving.mk (x :: xs)) ↔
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
      have h1 : Pavings.memCodes c (x :: xs) = true := (memCodes_iff_aux c _).mpr hmem
      have h2 : (!(Pavings.memCodes c (x :: xs))) = true := hq
      rw [h1] at h2
      exact absurd h2 (by decide)
  · rintro ⟨⟨u, hu, b, hc⟩, hnot⟩
    refine ⟨⟨u, hu, ?_⟩, ?_⟩
    · cases b
      · rw [hc]
        exact List.Mem.head _
      · rw [hc]
        exact List.Mem.tail _ (List.Mem.head _)
    · have h1 : Pavings.memCodes c (x :: xs) = false := by
        cases h : Pavings.memCodes c (x :: xs)
        · rfl
        · exact absurd ((memCodes_iff_aux c _).mp h) hnot
      show (!(Pavings.memCodes c (x :: xs))) = true
      rw [h1]
      all_goals rfl

/-- A leaf of a paving is not one of its internal nodes. -/
private theorem not_mem_of_mem_leavesOf_aux {i : List Numbers.HeapCode} {l : Numbers.HeapCode}
    (hl : l ∈ leavesOf i) : l ∉ i := by
  have hl' : l ∈ Pavings.pavingLeaves (Pavings.Paving.mk i) := (mem_codeSet_aux l _).mp hl
  cases i with
  | nil => exact fun h => not_mem_nil_aux h
  | cons x xs => exact ((mem_pavingLeaves_cons_aux x xs l).mp hl').2

/-- C = F for `leavesOf`, for any list of codes encoding an ancestor-closed finite set (ThresholdPaving's `leavesOf`, by
its two cases; `mem_children`, `root_mem`). -/
private theorem leavesOf_enc_gen_aux {i : List Numbers.HeapCode} {I : Finset Labels.Label}
    (hI : ThresholdPaving.AncClosed (· ∈ I))
    (hiI : ∀ c : Numbers.HeapCode, c ∈ i ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l)) (c : Numbers.HeapCode) :
    c ∈ leavesOf i ↔ ∃ l ∈ ThresholdPaving.leavesOf I, c = Numbers.HeapCode.mk (Labels.enc l) := by
  show c ∈ Pavings.codeSet (Pavings.pavingLeaves (Pavings.Paving.mk i)) ↔ _
  rw [mem_codeSet_aux]
  cases i with
  | nil =>
    have hI0 : ([] : Labels.Label) ∉ I := fun h0 => not_mem_nil_aux ((hiI _).mpr ⟨[], h0, rfl⟩)
    have hL : ThresholdPaving.leavesOf I = {[]} := by
      unfold ThresholdPaving.leavesOf
      rw [if_neg hI0]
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
      rw [if_pos hroot]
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
      have he : Labels.enc (b :: w) = Labels.enc l' := congrArg Numbers.HeapCode.val hl'e
      have hl'' : b :: w = l' := Labels.enc_injective he
      rw [hl''] at hnot
      exact hnot hl'

/-- A strictly ascending list of codes has the length of the finite set of labels it encodes. -/
private theorem length_eq_card_aux {s : List Numbers.HeapCode}
    (hs : s.Pairwise fun (x y : Numbers.HeapCode) => x.val < y.val) {F : Finset Labels.Label}
    (hsF : ∀ x : Numbers.HeapCode, x ∈ s ↔ ∃ l ∈ F, x = Numbers.HeapCode.mk (Labels.enc l)) :
    s.length = F.card := by
  have hne : s.Pairwise fun (a b : Numbers.HeapCode) => a ≠ b :=
    pairwise_imp_aux (R := fun (a b : Numbers.HeapCode) => a.val < b.val) (S := fun (a b : Numbers.HeapCode) => a ≠ b)
      (fun (a b : Numbers.HeapCode) (h : a.val < b.val) (hab : a = b) => by
        rw [hab] at h
        exact Nat.lt_irrefl _ h) s hs
  have hnd : s.Nodup := hne
  have himg : s.toFinset = F.image fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l) := by
    apply Finset.ext
    intro x
    rw [List.mem_toFinset, Finset.mem_image, hsF x]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, rfl⟩
  have hinj : Function.Injective fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l) := by
    intro a b h
    exact Labels.enc_injective (congrArg Numbers.HeapCode.val h)
  rw [← List.toFinset_card_of_nodup hnd, himg, Finset.card_image_of_injective F hinj]

/-! ### The counts of the nodes (Dfn-Threshold's `#(u)`) -/

/-- **B2: `nodeCounts` returns a canonical table**, on any table and depth. -/
theorem nodeCounts_canonical (dD : ℕ) (t : CountTables.CountTable) : (nodeCounts dD t).Canonical :=
  foldl_unionLeft_canonical_aux _ _ CountTables.emptyCT_canonical

/-- **B6: `nodeCounts` tabulates `#`**: on a table of valid codes of depth `dD` (a sample's depth-`dD` count table), the
count of `nodeCounts dD t` at every code is CountTables' `mass t` there, the book's `#(u)` (Dfn-Relabel's `#_c(u)`): the
count of the node at a node of depth at most `dD`, and `0` below that depth and at the code `0`. With CountTables'
`mass_enc` (cited) it is F's `mass`. -/
theorem countAt_nodeCounts {dD : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (u : Numbers.HeapCode) :
    CountTables.countAt (nodeCounts dD t) u = CountTables.mass t u := by
  have h := nodeCounts_levels_aux dD t CountTables.emptyCT hv hd CountTables.emptyCT_canonical
    (fun w hw => absurd (show CountTables.countAt CountTables.emptyCT w = 0 from rfl) hw) u
  have h0 : CountTables.countAt CountTables.emptyCT u = 0 := rfl
  rw [h0, Nat.zero_add] at h
  exact h

/-- **B3, C = F: the counts of the nodes**: on the count table of a sample's depth-`dD` labels `xs`, the count of
`nodeCounts` at the encoding of `u` is CountMap's `mass (countOf xs) u`, the book's `#(u)`, at every node `u`. -/
theorem nodeCounts_enc (dD : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) (u : Labels.Label) :
    CountTables.countAt
        (nodeCounts dD (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))))
        (Numbers.HeapCode.mk (Labels.enc u)) =
      CountMap.mass (CountMap.countOf xs) u := by
  rw [countAt_nodeCounts (countOf_enc_valid_aux xs) (countOf_enc_depth_aux hxs)]
  exact mass_readBack_aux (countOf_enc_valid_aux xs) (CountTables.countOf_enc xs) u

/-! ### The threshold, generic in the count function (Dfn-Threshold, Lem-Threshold (i)) -/

/-- **B2: `thresholdInternal` returns a set**: its codes ascend strictly (`S.fromList`'s order), on any table. -/
theorem thresholdInternal_sorted (dD cap : ℕ) (cs : CountTables.CountTable) :
    (thresholdInternal dD cap cs).Pairwise fun (x y : Numbers.HeapCode) => x.val < y.val :=
  codeSet_sorted_aux _

/-- `thresholdInternal`'s codes, read off its filter. -/
private theorem mem_thresholdInternal_raw_aux (dD cap : ℕ) (cs : CountTables.CountTable) (u : Numbers.HeapCode) :
    u ∈ thresholdInternal dD cap cs ↔
      ∃ e ∈ cs.entries, (cap < e.2 ∧ Numbers.codeDepth e.1 < dD) ∧ e.1 = u := by
  unfold thresholdInternal
  rw [mem_codeSet_aux]
  constructor
  · intro h
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp h
    obtain ⟨he1, he2⟩ := (mem_filter_aux _ e _).mp he
    have he3 : (decide (cap < e.2) && decide (Numbers.codeDepth e.1 < dD)) = true := he2
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he3
    exact ⟨e, he1, he3, hfe⟩
  · rintro ⟨e, he1, he3, hfe⟩
    refine List.mem_map.mpr ⟨e, (mem_filter_aux _ e _).mpr ⟨he1, ?_⟩, hfe⟩
    show (decide (cap < e.2) && decide (Numbers.codeDepth e.1 < dD)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact he3

/-- **B6: Dfn-Threshold's `S_{cap,D}`, for the count function a table tabulates**: on a canonical table, `u` is in
`thresholdInternal dD cap cs` exactly when `#(u) > cap` and `|u| < dD`, with `#(u)` CountTables' `countAt cs u` (`0` at
a node the table does not list, which holds no point). -/
theorem mem_thresholdInternal {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical) (u : Numbers.HeapCode) :
    u ∈ thresholdInternal dD cap cs ↔ cap < CountTables.countAt cs u ∧ Numbers.codeDepth u < dD := by
  rw [mem_thresholdInternal_raw_aux]
  constructor
  · rintro ⟨e, he, ⟨hcap, hdep⟩, rfl⟩
    rw [countAt_of_mem_aux hcs he]
    exact ⟨hcap, hdep⟩
  · rintro ⟨hcap, hdep⟩
    obtain ⟨e, he, hev, hce⟩ := exists_of_countAt_ne_zero_aux (show CountTables.countAt cs u ≠ 0 by omega)
    refine ⟨e, he, ⟨?_, ?_⟩, hev⟩
    · rw [← hce]
      exact hcap
    · rw [hev]
      exact hdep

/-- **B2, B6: Lem-Threshold (i), well-defined, for any monotone count function**: on a canonical table of valid codes
whose count at a node below the root is at most its parent's (the book's monotonicity of counts along ancestry), the
internal nodes form a canonical paving (Lem-Internal (i): a set closed under taking parents). -/
theorem thresholdInternal_paving {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical) (hv : cs.Valid)
    (hmono : ∀ u : Numbers.HeapCode, 1 < u.val →
      CountTables.countAt cs u ≤ CountTables.countAt cs (Numbers.HeapCode.mk (u.val / 2))) :
    (Pavings.Paving.mk (thresholdInternal dD cap cs)).Canonical := by
  refine ⟨thresholdInternal_sorted dD cap cs, ?_⟩
  intro c hc
  have hc' : cap < CountTables.countAt cs c ∧ Numbers.codeDepth c < dD := (mem_thresholdInternal hcs c).mp hc
  obtain ⟨e, he, hec, _⟩ := exists_of_countAt_ne_zero_aux (show CountTables.countAt cs c ≠ 0 by omega)
  have hcv : 1 ≤ c.val := by
    have h1 : 1 ≤ e.1.val := hv e he
    rw [hec] at h1
    exact h1
  show (c.val == 1 || (decide (1 < c.val) &&
    Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) (thresholdInternal dD cap cs))) = true
  rcases Nat.lt_or_ge 1 c.val with h1 | h1
  · have hp : Numbers.HeapCode.mk (c.val / 2) ∈ thresholdInternal dD cap cs := by
      rw [mem_thresholdInternal hcs]
      refine ⟨Nat.lt_of_lt_of_le hc'.1 (hmono c h1), ?_⟩
      have h2 := codeDepth_half_aux h1
      have h3 := hc'.2
      omega
    have hA : (decide (1 < c.val) &&
        Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) (thresholdInternal dD cap cs)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true h1, (memCodes_iff_aux _ _).mpr hp⟩
    rw [hA]
    all_goals (first | (cases (c.val == 1) <;> rfl) | exact Bool.or_true _ | simp)
  · have hB : (c.val == 1) = true := beq_iff_eq.mpr (by omega)
    rw [hB]
    all_goals rfl

/-! ### Condition (G) and the leaves -/

/-- `condG`, read entry by entry. -/
private theorem condG_iff_aux (cap : ℕ) (t : CountTables.CountTable) :
    condG cap t = true ↔ ∀ e ∈ t.entries, e.2 ≤ cap := by
  constructor
  · intro h e he
    rcases Nat.lt_or_ge cap e.2 with hlt | hge
    · exfalso
      have hp : (!(decide (e.2 ≤ cap))) = true := by
        rw [decide_false_aux (show ¬ e.2 ≤ cap by omega)]
        all_goals rfl
      have hany : (t.entries.any fun (x : Numbers.HeapCode × ℕ) => !(decide (x.2 ≤ cap))) = true :=
        any_true_of_mem_aux (fun (x : Numbers.HeapCode × ℕ) => !(decide (x.2 ≤ cap))) hp t.entries he
      have h' : (!(t.entries.any fun (x : Numbers.HeapCode × ℕ) => !(decide (x.2 ≤ cap)))) = true := h
      rw [hany] at h'
      exact absurd h' (by decide)
    · exact hge
  · intro h
    have hany : (t.entries.any fun (x : Numbers.HeapCode × ℕ) => !(decide (x.2 ≤ cap))) = false := by
      apply any_false_aux
      intro x hx
      show (!(decide (x.2 ≤ cap))) = false
      rw [decide_eq_true (h x hx)]
      all_goals rfl
    show (!(t.entries.any fun (x : Numbers.HeapCode × ℕ) => !(decide (x.2 ≤ cap)))) = true
    rw [hany]
    all_goals rfl

/-- Under `condG`, every count of the table is at most `cap`. -/
private theorem countAt_le_of_condG_aux {cap : ℕ} {t : CountTables.CountTable} (hG : condG cap t = true)
    (v : Numbers.HeapCode) : CountTables.countAt t v ≤ cap := by
  show CountTables.countAtGo v t.entries ≤ cap
  rcases countAtGo_cases_aux v t.entries with h0 | ⟨e, he, _, hce⟩
  · rw [h0]
    exact Nat.zero_le _
  · rw [hce]
    exact (condG_iff_aux cap t).mp hG e he

/-- (G) on C reads back as ThresholdPaving's `CondG` (CountTables' `countAt_enc`). -/
private theorem condG_readBack_aux {dD cap : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hG : condG cap t = true) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) : ThresholdPaving.CondG dD cap c := by
  intro l _
  rw [← countAt_readBack_aux hc hv hR l]
  exact countAt_le_of_condG_aux hG _

/-- **B3, C = F: condition (G)** (Dfn-Threshold): on the count table of a sample's depth-`dD` labels `xs`, `condG`
decides ThresholdPaving's `CondG dD cap` of CountMap's `countOf xs` (every depth-`dD` cell holds at most `cap`
points). -/
theorem condG_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) :
    condG cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) = true ↔
      ThresholdPaving.CondG dD cap (CountMap.countOf xs) := by
  have hc := CountTables.countOf_canonical (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))
  have hv := countOf_enc_valid_aux xs
  constructor
  · intro hG
    exact condG_readBack_aux hc hv hG (CountTables.countOf_enc xs)
  · intro hG
    rw [condG_iff_aux]
    intro e he
    obtain ⟨p, hp, hpe⟩ := countOf_enc_entry_aux he
    rw [← countAt_of_mem_aux hc he, hpe, countAt_readBack_aux hc hv (CountTables.countOf_enc xs) p]
    exact hG p (hxs p hp)

/-- **B2: `leavesOf` returns a set**: its codes ascend strictly (`S.fromList`'s order), on any input. -/
theorem leavesOf_sorted (i : List Numbers.HeapCode) :
    (leavesOf i).Pairwise fun (x y : Numbers.HeapCode) => x.val < y.val :=
  codeSet_sorted_aux _

/-- **B3, C = F: the leaves** (Lem-Internal (i)): for an ancestor-closed finite set `I` of nodes (ThresholdPaving's
`AncClosed`), `leavesOf` of the encodings of `I` holds exactly the encodings of ThresholdPaving's `leavesOf I`. -/
theorem leavesOf_enc (I : List Labels.Label) (hI : ThresholdPaving.AncClosed (· ∈ I.toFinset))
    (c : Numbers.HeapCode) :
    c ∈ leavesOf (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ↔
      ∃ l ∈ ThresholdPaving.leavesOf I.toFinset, c = Numbers.HeapCode.mk (Labels.enc l) := by
  refine leavesOf_enc_gen_aux hI (fun d => ?_) c
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact ⟨l, List.mem_toFinset.mpr hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩

/-- **B6: Lem-Threshold (i), the leaves, for any count function**: on a canonical table, a leaf of the paving with
internal nodes `thresholdInternal dD cap cs` of depth less than `dD` holds at most `cap` points (`#` is CountTables'
`countAt cs`). -/
theorem leavesOf_thresholdInternal_le {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical)
    {l : Numbers.HeapCode} (hl : l ∈ leavesOf (thresholdInternal dD cap cs)) (hlD : Numbers.codeDepth l < dD) :
    CountTables.countAt cs l ≤ cap := by
  have hn := not_mem_of_mem_leavesOf_aux hl
  rcases Nat.lt_or_ge cap (CountTables.countAt cs l) with h | h
  · exact absurd ((mem_thresholdInternal hcs l).mpr ⟨h, hlD⟩) hn
  · exact h

/-! ### Helpers (private): `s*_D` on a valid depth-`D` table, against its read-back -/

/-- The internal nodes of `thresholdPaving`: `#(u) > cap` and `|u| < dD`. -/
private theorem mem_splits_aux {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (x : Numbers.HeapCode) :
    x ∈ (thresholdPaving dD cap t).splits ↔ cap < CountTables.mass t x ∧ Numbers.codeDepth x < dD := by
  rw [← countAt_nodeCounts hv hd x]
  exact mem_thresholdInternal (dD := dD) (cap := cap) (nodeCounts_canonical dD t) x

/-- The nodes holding a point of a valid depth-`dD` table: monotone along ancestry (ThresholdPaving's
`mass_child_le`, through CountTables' `mass_enc`). -/
private theorem mass_half_le_aux {dD : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {u : Numbers.HeapCode} (hu : 1 < u.val) :
    CountTables.mass t u ≤ CountTables.mass t (Numbers.HeapCode.mk (u.val / 2)) := by
  have hc := atDepth_readBack_aux (dD := dD) (CountTables.countTable t) hv hd
  have huv : u.Valid := by
    show 1 ≤ u.val
    omega
  obtain ⟨p, hp⟩ : ∃ p : Labels.Label, u = Numbers.HeapCode.mk (Labels.enc p) := ⟨_, code_eq_enc_dec_aux huv⟩
  subst hp
  cases p with
  | nil =>
    have h1 : (Numbers.HeapCode.mk (Labels.enc [])).val = 1 := rfl
    omega
  | cons b q =>
    have hq : (Numbers.HeapCode.mk (Labels.enc (b :: q))).val / 2 = Labels.enc q := (Labels.enc_parent b q).symm
    rw [hq, CountTables.mass_enc hv, CountTables.mass_enc hv]
    exact ThresholdPaving.mass_child_le hc b q

/-- `nodeCounts` of a valid depth-`dD` table is valid: it lists only the nodes holding a point. -/
private theorem nodeCounts_valid_aux {dD : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) : (nodeCounts dD t).Valid := by
  intro e he
  have h1 := countAt_ne_zero_of_mem_aux (nodeCounts_canonical dD t) he
  rw [countAt_nodeCounts hv hd] at h1
  exact valid_of_mass_ne_zero_aux hv h1

/-- C = F for the internal nodes of `thresholdPaving`, on any valid depth-`dD` table (ThresholdPaving's
`mem_internalSet_iff`). -/
private theorem splits_enc_aux {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (x : Numbers.HeapCode) :
    x ∈ (thresholdPaving dD cap t).splits ↔
      ∃ l ∈ ThresholdPaving.internalSet cap c dD, x = Numbers.HeapCode.mk (Labels.enc l) := by
  have hc : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  rw [mem_splits_aux hv hd x]
  constructor
  · rintro ⟨hlt, hdep⟩
    have hxv : x.Valid := valid_of_mass_ne_zero_aux hv (show CountTables.mass t x ≠ 0 by omega)
    have hx := code_eq_enc_dec_aux hxv
    refine ⟨Labels.dec x.val, ?_, hx⟩
    rw [ThresholdPaving.mem_internalSet_iff hc]
    refine ⟨?_, ?_⟩
    · show cap < CountMap.mass c (Labels.dec x.val)
      rw [← mass_readBack_aux hv hR, ← hx]
      exact hlt
    · rw [← codeDepth_dec_aux hxv]
      exact hdep
  · rintro ⟨l, hl, rfl⟩
    rw [ThresholdPaving.mem_internalSet_iff hc] at hl
    have hint : cap < CountMap.mass c l := hl.1
    have hlen : l.length < dD := hl.2
    refine ⟨?_, ?_⟩
    · rw [mass_readBack_aux hv hR]
      exact hint
    · rw [codeDepth_enc_aux]
      exact hlen

/-- C = F for the leaves `sStar`, on any valid depth-`dD` table (ThresholdPaving's `leafSet`, its `leavesOf` of
`internalSet`; `ancClosed_internalSet`). -/
private theorem sStar_enc_aux {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (x : Numbers.HeapCode) :
    x ∈ sStar dD cap t ↔ ∃ l ∈ ThresholdPaving.leafSet dD cap c, x = Numbers.HeapCode.mk (Labels.enc l) :=
  leavesOf_enc_gen_aux (ThresholdPaving.ancClosed_internalSet (cap := cap) (atDepth_of_readBack_aux hv hd hR))
    (splits_enc_aux (cap := cap) hv hd hR) x

/-! ### The regular paving's threshold paving `s*_D` (Dfn-Threshold, Lem-Threshold (i), (ii)) -/

/-- **B2: Lem-Threshold (i), `s*_D` is a well-defined RP**: on a table of valid codes of depth `dD`, `thresholdPaving`
is a canonical paving. -/
theorem thresholdPaving_canonical {dD : ℕ} (cap : ℕ) {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) : (thresholdPaving dD cap t).Canonical := by
  refine thresholdInternal_paving (dD := dD) (cap := cap) (nodeCounts_canonical dD t) (nodeCounts_valid_aux hv hd) ?_
  intro u hu
  rw [countAt_nodeCounts hv hd, countAt_nodeCounts hv hd]
  exact mass_half_le_aux hv hd hu

/-- **B3, C = F: Dfn-Threshold's internal nodes**: on the count table of a sample's depth-`dD` labels `xs`, the internal
nodes of `thresholdPaving` are exactly the encodings of ThresholdPaving's `internalSet cap (countOf xs) dD`, the book's
`S_{cap,D}`. -/
theorem thresholdPaving_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD)
    (c : Numbers.HeapCode) :
    c ∈ (thresholdPaving dD cap
        (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))).splits ↔
      ∃ l ∈ ThresholdPaving.internalSet cap (CountMap.countOf xs) dD, c = Numbers.HeapCode.mk (Labels.enc l) :=
  splits_enc_aux (cap := cap) (countOf_enc_valid_aux xs) (countOf_enc_depth_aux hxs) (CountTables.countOf_enc xs) c

/-- **B3, C = F: Lem-Threshold (i), the leaves of `s*_D`**: on the count table of a sample's depth-`dD` labels `xs`,
`sStar` holds exactly the encodings of ThresholdPaving's `leafSet dD cap (countOf xs)`, the leaves of the depth-`dD`
truncated threshold paving. -/
theorem sStar_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) (c : Numbers.HeapCode) :
    c ∈ sStar dD cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) ↔
      ∃ l ∈ ThresholdPaving.leafSet dD cap (CountMap.countOf xs), c = Numbers.HeapCode.mk (Labels.enc l) :=
  sStar_enc_aux (cap := cap) (countOf_enc_valid_aux xs) (countOf_enc_depth_aux hxs) (CountTables.countOf_enc xs) c

/-- **B6: Lem-Threshold (i), the leaves of depth less than `D`**: on a table of valid codes of depth `dD`, a leaf of
`s*_D` of depth less than `dD` holds at most `cap` points (`#` is CountTables' `mass`). -/
theorem sStar_mass_le {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {l : Numbers.HeapCode} (hl : l ∈ sStar dD cap t)
    (hlD : Numbers.codeDepth l < dD) : CountTables.mass t l ≤ cap := by
  rw [← countAt_nodeCounts hv hd l]
  exact leavesOf_thresholdInternal_le (dD := dD) (cap := cap) (cs := nodeCounts dD t) (nodeCounts_canonical dD t) hl hlD

/-- **B6: Lem-Threshold (i), the leaf count** (ThresholdPaving's `card_leafSet` and `card_leafSet_le`): on a table of
valid codes of depth `dD`, `|L(s*_D)| = 1 + |S_{cap,D}| ≤ 1 + D ⌊n / (cap + 1)⌋`, with `n` the table's `total`. -/
theorem sStar_card {dD : ℕ} (cap : ℕ) {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) :
    (sStar dD cap t).length = (thresholdPaving dD cap t).splits.length + 1 ∧
      (sStar dD cap t).length ≤ 1 + dD * (CountTables.total t / (cap + 1)) := by
  obtain ⟨c, hR⟩ : ∃ c : CountMap.CountMap, ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c := ⟨_, rfl⟩
  have hc : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  have h1 : (sStar dD cap t).length = (ThresholdPaving.leafSet dD cap c).card :=
    length_eq_card_aux (codeSet_sorted_aux _) (sStar_enc_aux (cap := cap) hv hd hR)
  have h2 : (thresholdPaving dD cap t).splits.length = (ThresholdPaving.internalSet cap c dD).card :=
    length_eq_card_aux (thresholdInternal_sorted dD cap (nodeCounts dD t)) (splits_enc_aux (cap := cap) hv hd hR)
  have h3 : (ThresholdPaving.leafSet dD cap c).card = (ThresholdPaving.internalSet cap c dD).card + 1 :=
    ThresholdPaving.card_leafSet hc
  have h4 : (ThresholdPaving.leafSet dD cap c).card ≤ 1 + dD * (CountMap.total c / (cap + 1)) :=
    ThresholdPaving.card_leafSet_le hc
  have h5 : CountTables.total t = CountMap.total c := by
    rw [← hR]
    exact CountTables.total_enc t
  refine ⟨?_, ?_⟩
  · rw [h1, h2, h3]
  · rw [h1, h5]
    exact h4

/-- **B6: Lem-Threshold (ii), the internal nodes under (G)** (ThresholdPaving's `internalD_iff`): on a canonical table
of valid codes of depth `dD` that satisfies (G), the truncation at `dD` changes nothing, `S_{cap,D} = S_cap`: the
internal nodes of `s*_D` are exactly the nodes of `#(u) > cap`. -/
theorem thresholdPaving_condG {dD cap : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : condG cap t = true) (u : Numbers.HeapCode) :
    u ∈ (thresholdPaving dD cap t).splits ↔ cap < CountTables.mass t u := by
  obtain ⟨c, hR⟩ : ∃ c : CountMap.CountMap, ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c := ⟨_, rfl⟩
  have hAt : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  have hCG : ThresholdPaving.CondG dD cap c := condG_readBack_aux hc hv hG hR
  rw [splits_enc_aux (cap := cap) hv hd hR]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [ThresholdPaving.mem_internalSet_iff hAt, ThresholdPaving.internalD_iff hAt hCG] at hl
    rw [mass_readBack_aux hv hR]
    exact hl
  · intro h
    have huv : u.Valid := valid_of_mass_ne_zero_aux hv (show CountTables.mass t u ≠ 0 by omega)
    refine ⟨Labels.dec u.val, ?_, code_eq_enc_dec_aux huv⟩
    rw [ThresholdPaving.mem_internalSet_iff hAt, ThresholdPaving.internalD_iff hAt hCG]
    show cap < CountMap.mass c (Labels.dec u.val)
    rw [← mass_readBack_aux hv hR, ← code_eq_enc_dec_aux huv]
    exact h

/-- **B6: Lem-Threshold (ii), the leaves under (G)** (ThresholdPaving's `leaf_mass_le`, `isLeaf_root_iff` and
`isLeaf_cons_iff`): on a canonical table of valid codes of depth `dD` that satisfies (G), a node is a leaf of `s*`
exactly when it holds at most `cap` points and is the root or the child of a node holding more than `cap`. So every
leaf holds at most `cap` points, the root is the leaf when `#(ρ) ≤ cap`, and otherwise the leaves are the nodes `u` with
`#(u) ≤ cap < #(parent(u))`. -/
theorem sStar_condG {dD cap : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : condG cap t = true) (u : Numbers.HeapCode) :
    u ∈ sStar dD cap t ↔
      CountTables.mass t u ≤ cap ∧
        (u = Numbers.rootCode ∨ (1 < u.val ∧ cap < CountTables.mass t (Numbers.HeapCode.mk (u.val / 2)))) := by
  obtain ⟨c, hR⟩ : ∃ c : CountMap.CountMap, ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c := ⟨_, rfl⟩
  have hAt : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  have hCG : ThresholdPaving.CondG dD cap c := condG_readBack_aux hc hv hG hR
  have hleaf : ∀ l : Labels.Label, l ∈ ThresholdPaving.leafSet dD cap c ↔ ThresholdPaving.IsLeaf cap c l :=
    fun l => (ThresholdPaving.mem_leafSet hAt).trans (ThresholdPaving.isLeafD_iff hAt hCG)
  rw [sStar_enc_aux (cap := cap) hv hd hR]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [hleaf] at hl
    refine ⟨?_, ?_⟩
    · rw [mass_readBack_aux hv hR]
      exact ThresholdPaving.leaf_mass_le hl
    · cases l with
      | nil => exact Or.inl rfl
      | cons b q =>
        have hq : (Numbers.HeapCode.mk (Labels.enc (b :: q))).val / 2 = Labels.enc q :=
          (Labels.enc_parent b q).symm
        refine Or.inr ⟨?_, ?_⟩
        · show 1 < 2 * Labels.enc q + Labels.bit b
          have h0 := Labels.enc_pos q
          omega
        · rw [hq, mass_readBack_aux hv hR]
          exact ((ThresholdPaving.isLeaf_cons_iff b q).mp hl).2
  · rintro ⟨hle, hroot⟩
    have huv : u.Valid := by
      rcases hroot with h | ⟨h, _⟩
      · rw [h]
        show 1 ≤ 1
        exact Nat.le_refl 1
      · show 1 ≤ u.val
        omega
    obtain ⟨p, hp⟩ : ∃ p : Labels.Label, u = Numbers.HeapCode.mk (Labels.enc p) := ⟨_, code_eq_enc_dec_aux huv⟩
    subst hp
    refine ⟨p, ?_, rfl⟩
    rw [hleaf]
    rw [mass_readBack_aux hv hR] at hle
    cases p with
    | nil => exact ThresholdPaving.isLeaf_root_iff.mpr hle
    | cons b q =>
      have hq : (Numbers.HeapCode.mk (Labels.enc (b :: q))).val / 2 = Labels.enc q :=
        (Labels.enc_parent b q).symm
      rcases hroot with h | ⟨_, h⟩
      · exfalso
        have h1 : Labels.enc (b :: q) = 1 := congrArg Numbers.HeapCode.val h
        have h2 : Labels.enc (b :: q) = 2 * Labels.enc q + Labels.bit b := rfl
        have h0 := Labels.enc_pos q
        omega
      · rw [hq, mass_readBack_aux hv hR] at h
        exact (ThresholdPaving.isLeaf_cons_iff b q).mpr ⟨hle, h⟩

end ProveDog.RegularPaving.Thresholds

#print axioms ProveDog.RegularPaving.Thresholds.nodeCounts_canonical
#print axioms ProveDog.RegularPaving.Thresholds.countAt_nodeCounts
#print axioms ProveDog.RegularPaving.Thresholds.nodeCounts_enc
#print axioms ProveDog.RegularPaving.Thresholds.thresholdInternal_sorted
#print axioms ProveDog.RegularPaving.Thresholds.mem_thresholdInternal
#print axioms ProveDog.RegularPaving.Thresholds.thresholdInternal_paving
#print axioms ProveDog.RegularPaving.Thresholds.condG_enc
#print axioms ProveDog.RegularPaving.Thresholds.leavesOf_sorted
#print axioms ProveDog.RegularPaving.Thresholds.leavesOf_enc
#print axioms ProveDog.RegularPaving.Thresholds.leavesOf_thresholdInternal_le
#print axioms ProveDog.RegularPaving.Thresholds.thresholdPaving_canonical
#print axioms ProveDog.RegularPaving.Thresholds.thresholdPaving_enc
#print axioms ProveDog.RegularPaving.Thresholds.sStar_enc
#print axioms ProveDog.RegularPaving.Thresholds.sStar_mass_le
#print axioms ProveDog.RegularPaving.Thresholds.sStar_card
#print axioms ProveDog.RegularPaving.Thresholds.thresholdPaving_condG
#print axioms ProveDog.RegularPaving.Thresholds.sStar_condG
