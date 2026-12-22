/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Numbers
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# L1 of the L1MDE spines, count tables: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.CountTables. Of the three layers (definitions, statements, proofs), this is
the proof layer. The computable count tables (layer C) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.CountTables`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.CountTables`, which
this module never imports. It imports the Defs layers of CountTables, Numbers, Labels and CountMap; the proof modules of
Numbers (`codeDepth_enc`, `valid_enc`, `isAncestorOrSelf_enc`), Labels (`dec_enc`, `enc_dec`, `enc_truncate`,
`enc_ancestor`, `truncate_of_le`) and CountMap (`relabel_zero`, `relabel_single`, `relabel_add`, `total_zero`,
`total_single`, `total_add`, `countOf_nil`, `countOf_cons`, `le_maxCnt`), whose theorems are cited, never re-proved
(with the Labels Defs layer's `enc_pos`); and narrow Mathlib (the Statements layer's two files, and
`Data.Finset.Lattice.Fold` for `Finset.sup_le`).

The book, Dfn-Relabel and Prop-Relabel.

How the proofs go.
- The canonical form (B2, B6, B8). `insertAdd` keeps a list strictly ascending by code and brings in no code but its
  own, so `sumByKey` returns a strictly ascending list of the input's codes, and the filter of the zero counts keeps
  both; every operation is `normalize` of a list of pairs, so every output is canonical, and valid when the input's
  codes are. On a strictly ascending list `sumByKey` is the identity, which with the filter gives B8. B6 goes through
  the sum of the listed counts at a code (`keySum`, the statement's right side): `insertAdd`, `sumByKey` and the filter
  keep it, and on a strictly ascending list it is `countAtGo`'s first hit. Two canonical tables with equal counts are
  equal by induction on both listings: a smaller head code would have a nonzero count in one table and none in the
  other.
- C = F on codes (B3). `truncateTo` on an encoding is Labels' `enc_truncate` through Numbers' `codeDepth_enc`;
  `collapse` on encodings is Numbers' `isAncestorOrSelf_enc`. A valid code is the encoding of its decoding (Labels'
  `enc_dec`); the code `0` decodes to the root, where `truncateTo k` and `collapse (enc a)` leave it, as Labels'
  `truncate` and CountMap's `collapse` leave the root.
- C = F on tables (B1, B3). The read-back (`rb` below, the statements' `List.sum` of `Finsupp.single`s) is kept by
  `insertAdd` (`Finsupp.single_add`), so by `normalize`, and sends `++` to `+`. A table relabelled along `fC` reads back
  as CountMap's `relabel fF` of the read-back as soon as `dec ∘ fC = fF ∘ dec` on its codes (CountMap's `relabel_zero`,
  `relabel_single`, `relabel_add`): on valid codes when `fC` is `fF` on encodings (Labels' `dec_enc`, `enc_dec`), and
  on every code for `truncateTo k` and `collapse (enc a)`. On a canonical valid table the read-back's value at `p` is
  the count at `enc p`, the one entry with that code (`Finsupp.single_apply`); `mass` follows from it and `coarsen`'s
  bridge, `total` from CountMap's `total_zero`, `total_single` and `total_add`, and `maxCnt` from CountMap's
  `le_maxCnt` and `Finset.sup_le`.

The private helpers carry the list bookkeeping of `insertAdd`, `sumByKey`, `countAtGo`, the filters and the folds;
none restates a theorem of Labels, CountMap or Numbers. `truncateTo_enc_aux` is this module's own `truncateTo_enc`,
proved early because `truncateTo_valid` precedes it. Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.CountTables

/-! ### Helpers (private): filters, codes and the code `0` -/

/-- `filter` on a cons whose head passes the test. -/
private theorem filter_cons_pos_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : Q a = true) :
    (a :: l).filter Q = a :: l.filter Q := by
  first
  | (simp [h]; done)
  | (rw [List.filter_cons, if_pos h]; done)
  | (rw [List.filter, h]; done)
  | (simp only [List.filter, h]; done)

/-- `filter` on a cons whose head fails the test. -/
private theorem filter_cons_neg_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : ¬ Q a = true) :
    (a :: l).filter Q = l.filter Q := by
  have h' : Q a = false := by
    cases hq : Q a
    · rfl
    · exact absurd hq h
  first
  | (simp [h']; done)
  | (rw [List.filter_cons, if_neg h]; done)
  | (rw [List.filter, h']; done)
  | (simp only [List.filter, h']; done)

/-- A heap code is determined by its value. -/
private theorem heapCode_ext {a b : Numbers.HeapCode} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  exact congrArg Numbers.HeapCode.mk h

/-- A nonzero count passes `normalize`'s filter. -/
private theorem nz_true {n : ℕ} (h : ¬ n = 0) : (n != 0) = true := by
  first
  | exact bne_iff_ne.mpr h
  | simpa using h

/-- A zero count fails `normalize`'s filter. -/
private theorem nz_false {n : ℕ} (h : n = 0) : ¬ (n != 0) = true := by
  first
  | exact fun h' => bne_iff_ne.mp h' h
  | (subst h; simp)

/-- A count that passes `normalize`'s filter is nonzero. -/
private theorem ne_of_nz {n : ℕ} (h : (n != 0) = true) : n ≠ 0 := by
  first
  | exact bne_iff_ne.mp h
  | simpa using h

/-- A valid code is the encoding of its decoding (Labels' `enc_dec`). -/
private theorem eq_enc_dec {v : Numbers.HeapCode} (hv : v.Valid) :
    v = Numbers.HeapCode.mk (Labels.enc (Labels.dec v.val)) := by
  cases v with
  | mk n =>
    have hn : 1 ≤ n := hv
    show Numbers.HeapCode.mk n = Numbers.HeapCode.mk (Labels.enc (Labels.dec n))
    rw [Labels.enc_dec n hn]

/-- A valid code is the encoding of a label. -/
private theorem exists_enc_of_valid {v : Numbers.HeapCode} (hv : v.Valid) :
    ∃ p : Labels.Label, v = Numbers.HeapCode.mk (Labels.enc p) :=
  ⟨Labels.dec v.val, eq_enc_dec hv⟩

/-- A code that is not valid is the code `0`. -/
private theorem val_eq_zero_of_not_valid {v : Numbers.HeapCode} (hv : ¬ v.Valid) : v.val = 0 := by
  have h : ¬ 1 ≤ v.val := hv
  omega

/-- The code `0` decodes to the root. -/
private theorem dec_zero : Labels.dec 0 = [] := by
  first
  | (rw [Labels.dec, dif_pos (Nat.zero_le 1)]; done)
  | (rw [Labels.dec]; simp)

/-- `truncateTo` leaves the code `0` in place. -/
private theorem truncateTo_zero (k : ℕ) : truncateTo k (Numbers.HeapCode.mk 0) = Numbers.HeapCode.mk 0 := by
  unfold truncateTo
  by_cases h : Numbers.codeDepth (Numbers.HeapCode.mk 0) ≤ k
  · rw [if_pos h]
  · rw [if_neg h]
    show Numbers.HeapCode.mk (0 / 2 ^ (Numbers.codeDepth (Numbers.HeapCode.mk 0) - k)) = Numbers.HeapCode.mk 0
    rw [Nat.zero_div]

/-- `truncateTo_enc`, proved here because `truncateTo_valid` precedes it (Labels' `enc_truncate` through Numbers'
`codeDepth_enc`). -/
private theorem truncateTo_enc_aux (k : ℕ) (p : Labels.Label) :
    truncateTo k (Numbers.HeapCode.mk (Labels.enc p)) = Numbers.HeapCode.mk (Labels.enc (Labels.truncate k p)) := by
  have hd : Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc p)) = p.length := Numbers.codeDepth_enc p
  rw [Labels.enc_truncate]
  unfold truncateTo
  rw [hd]
  by_cases h : p.length ≤ k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    all_goals rfl

/-! ### Helpers (private): the ascending insertion and the sum by code -/

private theorem insertAdd_lt {e x : Numbers.HeapCode × ℕ} (rest : List (Numbers.HeapCode × ℕ))
    (h : e.1.val < x.1.val) : insertAdd e (x :: rest) = e :: x :: rest := by
  show (if e.1.val < x.1.val then e :: x :: rest
    else if e.1.val = x.1.val then (x.1, x.2 + e.2) :: rest else x :: insertAdd e rest) = e :: x :: rest
  rw [if_pos h]

private theorem insertAdd_eq {e x : Numbers.HeapCode × ℕ} (rest : List (Numbers.HeapCode × ℕ))
    (h1 : ¬ e.1.val < x.1.val) (h2 : e.1.val = x.1.val) : insertAdd e (x :: rest) = (x.1, x.2 + e.2) :: rest := by
  show (if e.1.val < x.1.val then e :: x :: rest
    else if e.1.val = x.1.val then (x.1, x.2 + e.2) :: rest else x :: insertAdd e rest) = (x.1, x.2 + e.2) :: rest
  rw [if_neg h1, if_pos h2]

private theorem insertAdd_gt {e x : Numbers.HeapCode × ℕ} (rest : List (Numbers.HeapCode × ℕ))
    (h1 : ¬ e.1.val < x.1.val) (h2 : ¬ e.1.val = x.1.val) : insertAdd e (x :: rest) = x :: insertAdd e rest := by
  show (if e.1.val < x.1.val then e :: x :: rest
    else if e.1.val = x.1.val then (x.1, x.2 + e.2) :: rest else x :: insertAdd e rest) = x :: insertAdd e rest
  rw [if_neg h1, if_neg h2]

/-- Every code of `insertAdd e l` is `e`'s or one of `l`'s: a property of all of them holds of the result's. -/
private theorem insertAdd_keys (P : Numbers.HeapCode → Prop) (e : Numbers.HeapCode × ℕ) (he : P e.1) :
    ∀ (l : List (Numbers.HeapCode × ℕ)), (∀ x ∈ l, P x.1) → ∀ y ∈ insertAdd e l, P y.1
  | [], _, y, hy => by
    have hy' : y ∈ [e] := hy
    cases hy' with
    | head => exact he
    | tail _ h => cases h
  | x :: rest, hl, y, hy => by
    have hx : P x.1 := hl x (List.Mem.head _)
    have hrest : ∀ z ∈ rest, P z.1 := fun z hz => hl z (List.Mem.tail _ hz)
    by_cases h1 : e.1.val < x.1.val
    · rw [insertAdd_lt rest h1] at hy
      cases hy with
      | head => exact he
      | tail _ h => exact hl y h
    · by_cases h2 : e.1.val = x.1.val
      · rw [insertAdd_eq rest h1 h2] at hy
        cases hy with
        | head => exact hx
        | tail _ h => exact hrest y h
      · rw [insertAdd_gt rest h1 h2] at hy
        cases hy with
        | head => exact hx
        | tail _ h => exact insertAdd_keys P e he rest hrest y h

/-- `insertAdd` keeps a list strictly ascending by code. -/
private theorem insertAdd_sorted (e : Numbers.HeapCode × ℕ) : ∀ (l : List (Numbers.HeapCode × ℕ)),
    l.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) →
      (insertAdd e l).Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val)
  | [], _ => by
    first
    | exact List.pairwise_singleton _ _
    | exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | x :: rest, hl => by
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hl
    by_cases h1 : e.1.val < x.1.val
    · rw [insertAdd_lt rest h1]
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hl⟩
      cases hy with
      | head => exact h1
      | tail _ h =>
        have h2 : x.1.val < y.1.val := hx y h
        exact Nat.lt_trans h1 h2
    · by_cases h2 : e.1.val = x.1.val
      · rw [insertAdd_eq rest h1 h2]
        exact List.pairwise_cons.mpr ⟨fun y hy => hx y hy, hrest⟩
      · rw [insertAdd_gt rest h1 h2]
        have hxe : x.1.val < e.1.val := by omega
        exact List.pairwise_cons.mpr
          ⟨insertAdd_keys (fun k => x.1.val < k.val) e hxe rest hx, insertAdd_sorted e rest hrest⟩

/-- Every code of `sumByKey l` is one of `l`'s. -/
private theorem sumByKey_keys (P : Numbers.HeapCode → Prop) : ∀ (l : List (Numbers.HeapCode × ℕ)),
    (∀ x ∈ l, P x.1) → ∀ y ∈ sumByKey l, P y.1
  | [], _, y, hy => by
    have hy' : y ∈ ([] : List (Numbers.HeapCode × ℕ)) := hy
    cases hy'
  | e :: rest, hl, y, hy =>
    insertAdd_keys P e (hl e (List.Mem.head _)) (sumByKey rest)
      (sumByKey_keys P rest (fun x hx => hl x (List.Mem.tail _ hx))) y hy

/-- `sumByKey` returns a list strictly ascending by code. -/
private theorem sumByKey_sorted : ∀ (l : List (Numbers.HeapCode × ℕ)),
    (sumByKey l).Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val)
  | [] => List.Pairwise.nil
  | e :: rest => insertAdd_sorted e (sumByKey rest) (sumByKey_sorted rest)

/-- Below every code of `l`, `insertAdd e` is `cons`. -/
private theorem insertAdd_of_lt (e : Numbers.HeapCode × ℕ) : ∀ (l : List (Numbers.HeapCode × ℕ)),
    (∀ y ∈ l, e.1.val < y.1.val) → insertAdd e l = e :: l
  | [], _ => rfl
  | x :: rest, h => insertAdd_lt rest (h x (List.Mem.head _))

/-- On a list strictly ascending by code, `sumByKey` is the identity. -/
private theorem sumByKey_of_sorted : ∀ (l : List (Numbers.HeapCode × ℕ)),
    l.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → sumByKey l = l
  | [], _ => rfl
  | x :: rest, hs => by
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hs
    show insertAdd x (sumByKey rest) = x :: rest
    rw [sumByKey_of_sorted rest hrest]
    exact insertAdd_of_lt x rest hx

/-- `normalize`'s filter keeps a list strictly ascending by code (core's `List.Pairwise.filter`). -/
private theorem pairwise_filter_nz (L : List (Numbers.HeapCode × ℕ))
    (h : L.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val)) :
    (L.filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0).Pairwise
      (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) := by
  first
  | exact List.Pairwise.filter _ h
  | exact h.filter _

/-- `filter_nz_self` by recursion: the fallback, should core's `List.filter_eq_self` have changed form. -/
private theorem filter_nz_self_rec : ∀ (L : List (Numbers.HeapCode × ℕ)), (∀ e ∈ L, e.2 ≠ 0) →
    (L.filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = L
  | [], _ => rfl
  | x :: rest, hL => by
    rw [filter_cons_pos_aux (fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) x rest
      (nz_true (hL x (List.Mem.head _))), filter_nz_self_rec rest (fun e he => hL e (List.Mem.tail _ he))]

/-- `normalize`'s filter keeps a zero-free list whole (core's `List.filter_eq_self`). -/
private theorem filter_nz_self (L : List (Numbers.HeapCode × ℕ)) (hL : ∀ e ∈ L, e.2 ≠ 0) :
    (L.filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = L := by
  first
  | exact List.filter_eq_self.mpr fun e he => nz_true (hL e he)
  | exact filter_nz_self_rec L hL

/-! ### Helpers (private): the count at a code -/

private theorem countAtGo_cons_eq {v : Numbers.HeapCode} {w : Numbers.HeapCode × ℕ} (L : List (Numbers.HeapCode × ℕ))
    (h : w.1 = v) : countAtGo v (w :: L) = w.2 := by
  show (if w.1 = v then w.2 else countAtGo v L) = w.2
  rw [if_pos h]

private theorem countAtGo_cons_ne {v : Numbers.HeapCode} {w : Numbers.HeapCode × ℕ} (L : List (Numbers.HeapCode × ℕ))
    (h : w.1 ≠ v) : countAtGo v (w :: L) = countAtGo v L := by
  show (if w.1 = v then w.2 else countAtGo v L) = countAtGo v L
  rw [if_neg h]

/-- Off the codes of `L`, `countAtGo` is `0`. -/
private theorem countAtGo_eq_zero (v : Numbers.HeapCode) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    (∀ e ∈ L, e.1 ≠ v) → countAtGo v L = 0
  | [], _ => rfl
  | x :: rest, h => by
    rw [countAtGo_cons_ne rest (h x (List.Mem.head _))]
    exact countAtGo_eq_zero v rest (fun e he => h e (List.Mem.tail _ he))

/-- On a list strictly ascending by code, the count at the code of a listed pair is that pair's count. -/
private theorem countAtGo_of_mem : ∀ (L : List (Numbers.HeapCode × ℕ)),
    L.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → ∀ e ∈ L, countAtGo e.1 L = e.2
  | [], _, _, he => by cases he
  | x :: L, hs, e, he => by
    obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hs
    cases he with
    | head => exact countAtGo_cons_eq L rfl
    | tail _ he' =>
      have hlt : x.1.val < e.1.val := hx e he'
      have hne : x.1 ≠ e.1 := fun h => by
        have h' : x.1.val = e.1.val := congrArg Numbers.HeapCode.val h
        omega
      rw [countAtGo_cons_ne L hne]
      exact countAtGo_of_mem L hL e he'

/-- A bound on every listed count bounds the count at any code. -/
private theorem countAtGo_le (v : Numbers.HeapCode) (B : ℕ) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    (∀ e ∈ L, e.2 ≤ B) → countAtGo v L ≤ B
  | [], _ => Nat.zero_le B
  | x :: L, hL => by
    by_cases h : x.1 = v
    · rw [countAtGo_cons_eq L h]
      exact hL x (List.Mem.head _)
    · rw [countAtGo_cons_ne L h]
      exact countAtGo_le v B L (fun e he => hL e (List.Mem.tail _ he))

/-- Two lists strictly ascending by code and free of zero counts, with equal counts at every code, are equal. -/
private theorem eq_of_countAtGo : ∀ (la lb : List (Numbers.HeapCode × ℕ)),
    la.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → (∀ e ∈ la, e.2 ≠ 0) →
    lb.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → (∀ e ∈ lb, e.2 ≠ 0) →
    (∀ v : Numbers.HeapCode, countAtGo v la = countAtGo v lb) → la = lb
  | [], [], _, _, _, _, _ => rfl
  | [], y :: lb, _, _, _, hnb, h => by
    have h1 := h y.1
    rw [countAtGo_cons_eq (w := y) lb rfl] at h1
    exact absurd h1.symm (hnb y (List.Mem.head _))
  | x :: la, [], _, hna, _, _, h => by
    have h1 := h x.1
    rw [countAtGo_cons_eq (w := x) la rfl] at h1
    exact absurd h1 (hna x (List.Mem.head _))
  | x :: la, y :: lb, hsa, hna, hsb, hnb, h => by
    obtain ⟨hxa, hla⟩ := List.pairwise_cons.mp hsa
    obtain ⟨hyb, hlb⟩ := List.pairwise_cons.mp hsb
    have hxy : x.1 = y.1 := by
      apply heapCode_ext
      by_cases hlt : x.1.val < y.1.val
      · have h1 := h x.1
        have hne : y.1 ≠ x.1 := fun h' => by
          have h'' : y.1.val = x.1.val := congrArg Numbers.HeapCode.val h'
          omega
        rw [countAtGo_cons_eq (w := x) la rfl, countAtGo_cons_ne (w := y) lb hne] at h1
        have hz : countAtGo x.1 lb = 0 := countAtGo_eq_zero x.1 lb (fun e he he' => by
          have h2 : y.1.val < e.1.val := hyb e he
          have h3 : e.1.val = x.1.val := congrArg Numbers.HeapCode.val he'
          omega)
        rw [hz] at h1
        exact absurd h1 (hna x (List.Mem.head _))
      · by_cases hgt : y.1.val < x.1.val
        · have h1 := h y.1
          have hne : x.1 ≠ y.1 := fun h' => by
            have h'' : x.1.val = y.1.val := congrArg Numbers.HeapCode.val h'
            omega
          rw [countAtGo_cons_ne (w := x) la hne, countAtGo_cons_eq (w := y) lb rfl] at h1
          have hz : countAtGo y.1 la = 0 := countAtGo_eq_zero y.1 la (fun e he he' => by
            have h2 : x.1.val < e.1.val := hxa e he
            have h3 : e.1.val = y.1.val := congrArg Numbers.HeapCode.val he'
            omega)
          rw [hz] at h1
          exact absurd h1.symm (hnb y (List.Mem.head _))
        · omega
    have hxy2 : x.2 = y.2 := by
      have h1 := h x.1
      rw [countAtGo_cons_eq (w := x) la rfl, countAtGo_cons_eq (w := y) lb hxy.symm] at h1
      exact h1
    have hrest : ∀ v : Numbers.HeapCode, countAtGo v la = countAtGo v lb := by
      intro v
      by_cases hv : x.1 = v
      · rw [countAtGo_eq_zero v la (fun e he he' => by
            have h2 : x.1.val < e.1.val := hxa e he
            have h3 : x.1.val = e.1.val := congrArg Numbers.HeapCode.val (hv.trans he'.symm)
            omega),
          countAtGo_eq_zero v lb (fun e he he' => by
            have h2 : y.1.val < e.1.val := hyb e he
            have h3 : y.1.val = e.1.val := congrArg Numbers.HeapCode.val (hxy.symm.trans (hv.trans he'.symm))
            omega)]
      · have h1 := h v
        have hv' : y.1 ≠ v := fun h' => hv (hxy.trans h')
        rw [countAtGo_cons_ne (w := x) la hv, countAtGo_cons_ne (w := y) lb hv'] at h1
        exact h1
    have hxy' : x = y := Prod.ext hxy hxy2
    rw [hxy', eq_of_countAtGo la lb hla (fun e he => hna e (List.Mem.tail _ he)) hlb
      (fun e he => hnb e (List.Mem.tail _ he)) hrest]

/-! ### Helpers (private): the sum of the listed counts at a code (`countAt_normalize`'s right side) -/

/-- The sum of the listed counts at the code `v`. -/
private def keySum (v : Numbers.HeapCode) (L : List (Numbers.HeapCode × ℕ)) : ℕ :=
  ((L.filter fun (e : Numbers.HeapCode × ℕ) => e.1 == v).map Prod.snd).sum

private theorem keySum_nil (v : Numbers.HeapCode) : keySum v [] = 0 := by
  first
  | rfl
  | simp [keySum]

private theorem keySum_cons (v : Numbers.HeapCode) (x : Numbers.HeapCode × ℕ) (L : List (Numbers.HeapCode × ℕ)) :
    keySum v (x :: L) = (if x.1 = v then x.2 else 0) + keySum v L := by
  unfold keySum
  by_cases h : x.1 = v
  · rw [filter_cons_pos_aux (fun (e : Numbers.HeapCode × ℕ) => e.1 == v) x L (beq_iff_eq.mpr h), List.map_cons,
      List.sum_cons, if_pos h]
  · rw [filter_cons_neg_aux (fun (e : Numbers.HeapCode × ℕ) => e.1 == v) x L (fun h' => h (beq_iff_eq.mp h')),
      if_neg h, Nat.zero_add]

private theorem keySum_cons_eq (v : Numbers.HeapCode) {w : Numbers.HeapCode × ℕ} (L : List (Numbers.HeapCode × ℕ))
    (h : w.1 = v) : keySum v (w :: L) = w.2 + keySum v L := by
  rw [keySum_cons, if_pos h]

private theorem keySum_cons_ne (v : Numbers.HeapCode) {w : Numbers.HeapCode × ℕ} (L : List (Numbers.HeapCode × ℕ))
    (h : w.1 ≠ v) : keySum v (w :: L) = keySum v L := by
  rw [keySum_cons, if_neg h, Nat.zero_add]

private theorem keySum_eq_zero (v : Numbers.HeapCode) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    (∀ e ∈ L, e.1 ≠ v) → keySum v L = 0
  | [], _ => keySum_nil v
  | x :: rest, h => by
    rw [keySum_cons_ne v rest (h x (List.Mem.head _))]
    exact keySum_eq_zero v rest (fun e he => h e (List.Mem.tail _ he))

/-- `insertAdd` keeps the sum at every code. -/
private theorem keySum_insertAdd (v : Numbers.HeapCode) (e : Numbers.HeapCode × ℕ) :
    ∀ (L : List (Numbers.HeapCode × ℕ)), keySum v (insertAdd e L) = keySum v (e :: L)
  | [] => rfl
  | x :: rest => by
    by_cases h1 : e.1.val < x.1.val
    · rw [insertAdd_lt rest h1]
    · by_cases h2 : e.1.val = x.1.val
      · rw [insertAdd_eq rest h1 h2]
        have hk : e.1 = x.1 := heapCode_ext h2
        by_cases hv : x.1 = v
        · rw [keySum_cons_eq v (w := (x.1, x.2 + e.2)) rest hv, keySum_cons_eq v (w := e) (x :: rest) (hk.trans hv),
            keySum_cons_eq v (w := x) rest hv]
          show x.2 + e.2 + keySum v rest = e.2 + (x.2 + keySum v rest)
          omega
        · rw [keySum_cons_ne v (w := (x.1, x.2 + e.2)) rest hv,
            keySum_cons_ne v (w := e) (x :: rest) (fun h' => hv (hk.symm.trans h')),
            keySum_cons_ne v (w := x) rest hv]
      · rw [insertAdd_gt rest h1 h2, keySum_cons v x (insertAdd e rest), keySum_insertAdd v e rest,
          keySum_cons v e rest, keySum_cons v e (x :: rest), keySum_cons v x rest]
        exact Nat.add_left_comm _ _ _

/-- `sumByKey` keeps the sum at every code. -/
private theorem keySum_sumByKey (v : Numbers.HeapCode) : ∀ (l : List (Numbers.HeapCode × ℕ)),
    keySum v (sumByKey l) = keySum v l
  | [] => rfl
  | e :: rest => by
    show keySum v (insertAdd e (sumByKey rest)) = keySum v (e :: rest)
    rw [keySum_insertAdd]
    by_cases hv : e.1 = v
    · rw [keySum_cons_eq v (w := e) (sumByKey rest) hv, keySum_cons_eq v (w := e) rest hv, keySum_sumByKey v rest]
    · rw [keySum_cons_ne v (w := e) (sumByKey rest) hv, keySum_cons_ne v (w := e) rest hv, keySum_sumByKey v rest]

/-- `normalize`'s filter keeps the sum at every code. -/
private theorem keySum_filter (v : Numbers.HeapCode) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    keySum v (L.filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = keySum v L
  | [] => rfl
  | x :: rest => by
    by_cases h0 : x.2 = 0
    · rw [filter_cons_neg_aux (fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) x rest (nz_false h0),
        keySum_filter v rest]
      by_cases hv : x.1 = v
      · rw [keySum_cons_eq v rest hv, h0]
        all_goals omega
      · rw [keySum_cons_ne v rest hv]
    · rw [filter_cons_pos_aux (fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) x rest (nz_true h0)]
      by_cases hv : x.1 = v
      · rw [keySum_cons_eq v _ hv, keySum_cons_eq v _ hv, keySum_filter v rest]
      · rw [keySum_cons_ne v _ hv, keySum_cons_ne v _ hv, keySum_filter v rest]

/-- On a list strictly ascending by code, `countAtGo` is the sum at the code. -/
private theorem countAtGo_eq_keySum (v : Numbers.HeapCode) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    L.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → countAtGo v L = keySum v L
  | [], _ => (keySum_nil v).symm
  | x :: rest, hs => by
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hs
    by_cases h : x.1 = v
    · have hne : ∀ e ∈ rest, e.1 ≠ v := by
        intro e he hev
        have hlt : x.1.val < e.1.val := hx e he
        have heq : x.1.val = e.1.val := congrArg Numbers.HeapCode.val (h.trans hev.symm)
        omega
      rw [countAtGo_cons_eq rest h, keySum_cons_eq v rest h, keySum_eq_zero v rest hne]
      all_goals omega
    · rw [countAtGo_cons_ne rest h, keySum_cons_ne v rest h]
      exact countAtGo_eq_keySum v rest hrest

/-! ### Helpers (private): the read-back as a count map -/

/-- The read-back of a listing as a count map: the statements' `List.sum` of `Finsupp.single`s, at the decoded codes. -/
private noncomputable def rb (l : List (Numbers.HeapCode × ℕ)) : CountMap.CountMap :=
  (l.map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum

private theorem rb_nil : rb [] = 0 := by
  first
  | rfl
  | simp [rb]

private theorem rb_cons (e : Numbers.HeapCode × ℕ) (l : List (Numbers.HeapCode × ℕ)) :
    rb (e :: l) = Finsupp.single (Labels.dec e.1.val) e.2 + rb l := by
  first
  | (unfold rb; rw [List.map_cons, List.sum_cons]; done)
  | (simp only [rb, List.map_cons, List.sum_cons]; done)
  | rfl

private theorem rb_append (l₁ l₂ : List (Numbers.HeapCode × ℕ)) : rb (l₁ ++ l₂) = rb l₁ + rb l₂ := by
  first
  | (unfold rb; rw [List.map_append, List.sum_append]; done)
  | (simp only [rb, List.map_append, List.sum_append]; done)
  | simp [rb]

/-- `insertAdd` keeps the read-back (`Finsupp.single_add`). -/
private theorem rb_insertAdd (e : Numbers.HeapCode × ℕ) :
    ∀ (L : List (Numbers.HeapCode × ℕ)), rb (insertAdd e L) = rb (e :: L)
  | [] => rfl
  | x :: rest => by
    by_cases h1 : e.1.val < x.1.val
    · rw [insertAdd_lt rest h1]
    · by_cases h2 : e.1.val = x.1.val
      · rw [insertAdd_eq rest h1 h2, rb_cons (x.1, x.2 + e.2) rest, rb_cons e (x :: rest), rb_cons x rest]
        show Finsupp.single (Labels.dec x.1.val) (x.2 + e.2) + rb rest =
          Finsupp.single (Labels.dec e.1.val) e.2 + (Finsupp.single (Labels.dec x.1.val) x.2 + rb rest)
        rw [h2, Finsupp.single_add, add_assoc]
        exact add_left_comm _ _ _
      · rw [insertAdd_gt rest h1 h2, rb_cons x (insertAdd e rest), rb_insertAdd e rest, rb_cons e rest,
          rb_cons e (x :: rest), rb_cons x rest]
        exact add_left_comm _ _ _

private theorem rb_sumByKey : ∀ (l : List (Numbers.HeapCode × ℕ)), rb (sumByKey l) = rb l
  | [] => rfl
  | e :: rest => by
    show rb (insertAdd e (sumByKey rest)) = rb (e :: rest)
    rw [rb_insertAdd e (sumByKey rest), rb_cons e (sumByKey rest), rb_cons e rest, rb_sumByKey rest]

/-- `normalize`'s filter keeps the read-back: a zero count reads back as `0` (`Finsupp.single_zero`). -/
private theorem rb_filter : ∀ (L : List (Numbers.HeapCode × ℕ)),
    rb (L.filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = rb L
  | [] => rfl
  | x :: rest => by
    by_cases h0 : x.2 = 0
    · rw [filter_cons_neg_aux (fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) x rest (nz_false h0), rb_filter rest,
        rb_cons x rest, h0, Finsupp.single_zero, zero_add]
    · rw [filter_cons_pos_aux (fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) x rest (nz_true h0), rb_cons, rb_cons,
        rb_filter rest]

private theorem rb_normalize (l : List (Numbers.HeapCode × ℕ)) : rb (normalize l).entries = rb l := by
  show rb ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = rb l
  rw [rb_filter, rb_sumByKey]

/-- Relabelling along `fC` reads back as CountMap's `relabel fF` as soon as `dec ∘ fC = fF ∘ dec` on the listed codes
(CountMap's `relabel_zero`, `relabel_single`, `relabel_add`). -/
private theorem rb_relabel (fC : Numbers.HeapCode → Numbers.HeapCode) (fF : Labels.Label → Labels.Label) :
    ∀ (l : List (Numbers.HeapCode × ℕ)), (∀ e ∈ l, Labels.dec (fC e.1).val = fF (Labels.dec e.1.val)) →
      rb (l.map fun (e : Numbers.HeapCode × ℕ) => (fC e.1, e.2)) = CountMap.relabel fF (rb l)
  | [], _ => by
    rw [List.map_nil, rb_nil, CountMap.relabel_zero]
    all_goals rfl
  | x :: rest, h => by
    rw [List.map_cons, rb_cons, rb_cons, CountMap.relabel_add, CountMap.relabel_single,
      rb_relabel fC fF rest (fun e he => h e (List.Mem.tail _ he))]
    show Finsupp.single (Labels.dec (fC x.1).val) x.2 + CountMap.relabel fF (rb rest) =
      Finsupp.single (fF (Labels.dec x.1.val)) x.2 + CountMap.relabel fF (rb rest)
    rw [h x (List.Mem.head _)]

/-- The pairs of a sample of encodings read back as CountMap's `countOf` (Labels' `dec_enc`; CountMap's `countOf_nil`,
`countOf_cons`). -/
private theorem rb_countOf_enc : ∀ (xs : List Labels.Label),
    rb ((xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)).map
      fun (l : Numbers.HeapCode) => (l, (1 : ℕ))) = CountMap.countOf xs
  | [] => by
    rw [List.map_nil, List.map_nil, rb_nil, CountMap.countOf_nil]
    all_goals rfl
  | p :: xs => by
    rw [List.map_cons, List.map_cons, rb_cons, rb_countOf_enc xs, CountMap.countOf_cons]
    show Finsupp.single (Labels.dec (Labels.enc p)) 1 + CountMap.countOf xs =
      Finsupp.single p 1 + CountMap.countOf xs
    rw [Labels.dec_enc]

/-- On a list strictly ascending by code with valid codes, the count at `enc p` is the read-back's value at `p`
(`Finsupp.single_apply`; Labels' `dec_enc`, `enc_dec`). -/
private theorem countAtGo_enc (p : Labels.Label) : ∀ (L : List (Numbers.HeapCode × ℕ)),
    L.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) → (∀ e ∈ L, e.1.Valid) →
      countAtGo (Numbers.HeapCode.mk (Labels.enc p)) L = rb L p
  | [], _, _ => by
    show 0 = rb [] p
    rw [rb_nil, Finsupp.zero_apply]
    all_goals rfl
  | x :: rest, hs, hv => by
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hs
    have hvx : x.1.Valid := hv x (List.Mem.head _)
    have hvrest : ∀ e ∈ rest, e.1.Valid := fun e he => hv e (List.Mem.tail _ he)
    have ih := countAtGo_enc p rest hrest hvrest
    rw [rb_cons, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : x.1 = Numbers.HeapCode.mk (Labels.enc p)
    · have hd : Labels.dec x.1.val = p := by
        rw [h]
        exact Labels.dec_enc p
      have hne : ∀ e ∈ rest, e.1 ≠ Numbers.HeapCode.mk (Labels.enc p) := by
        intro e he hep
        have hlt : x.1.val < e.1.val := hx e he
        have heq : x.1.val = e.1.val := congrArg Numbers.HeapCode.val (h.trans hep.symm)
        omega
      have hz : rb rest p = 0 := ih.symm.trans (countAtGo_eq_zero _ rest hne)
      rw [countAtGo_cons_eq rest h, if_pos hd, hz]
      all_goals exact (Nat.add_zero x.2).symm
    · have hd : ¬ Labels.dec x.1.val = p := by
        intro hd
        apply h
        rw [eq_enc_dec hvx, hd]
      rw [countAtGo_cons_ne rest h, if_neg hd, ih]
      all_goals exact (Nat.zero_add (rb rest p)).symm

/-! ### Helpers (private): the folds of `total` and `maxCnt` -/

private theorem foldl_total : ∀ (L : List (Numbers.HeapCode × ℕ)) (n : ℕ),
    L.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => acc + e.2) n = n + CountMap.total (rb L)
  | [], n => by
    show n = n + CountMap.total (rb [])
    rw [rb_nil, CountMap.total_zero, Nat.add_zero]
  | x :: rest, n => by
    show rest.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => acc + e.2) (n + x.2) =
      n + CountMap.total (rb (x :: rest))
    rw [foldl_total rest (n + x.2), rb_cons, CountMap.total_add, CountMap.total_single]
    omega

private theorem foldl_max_ge : ∀ (L : List (Numbers.HeapCode × ℕ)) (n : ℕ),
    n ≤ L.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) n ∧
      ∀ e ∈ L, e.2 ≤ L.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) n
  | [], n => ⟨Nat.le_refl n, fun _ he => by cases he⟩
  | x :: L, n => by
    obtain ⟨h1, h2⟩ := foldl_max_ge L (max n x.2)
    have hf : (x :: L).foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) n =
        L.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) (max n x.2) := rfl
    rw [hf]
    refine ⟨Nat.le_trans (le_max_left n x.2) h1, fun e he => ?_⟩
    cases he with
    | head => exact Nat.le_trans (le_max_right _ _) h1
    | tail _ he' => exact h2 e he'

private theorem foldl_max_le (B : ℕ) : ∀ (L : List (Numbers.HeapCode × ℕ)) (n : ℕ), n ≤ B → (∀ e ∈ L, e.2 ≤ B) →
    L.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) n ≤ B
  | [], _, hn, _ => hn
  | x :: L, n, hn, hL =>
    foldl_max_le B L (max n x.2) (max_le hn (hL x (List.Mem.head _))) (fun e he => hL e (List.Mem.tail _ he))

/-! ### The canonical form (B2, B6, B8) -/

/-- **B2: the smart constructor's output is canonical** (the Haskell's `normalize`, a normalized `Data.Map`): codes
strictly ascending, no zero count. -/
theorem normalize_canonical (l : List (Numbers.HeapCode × ℕ)) : (normalize l).Canonical := by
  show ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0).Pairwise
      (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧
    ∀ e ∈ ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0), e.2 ≠ 0
  exact ⟨pairwise_filter_nz (sumByKey l) (sumByKey_sorted l), fun e he => ne_of_nz (List.mem_filter.mp he).2⟩

/-- **B2**: the empty table is canonical. -/
theorem emptyCT_canonical : CountTable.Canonical emptyCT := by
  show ([] : List (Numbers.HeapCode × ℕ)).Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧
    ∀ e ∈ ([] : List (Numbers.HeapCode × ℕ)), e.2 ≠ 0
  exact ⟨List.Pairwise.nil, fun _ he => by cases he⟩

/-- **B2**: `countOf` returns a canonical table. -/
theorem countOf_canonical (ls : List Numbers.HeapCode) : (countOf ls).Canonical :=
  normalize_canonical (ls.map fun (l : Numbers.HeapCode) => (l, (1 : ℕ)))

/-- **B2**: `merge` returns a canonical table. -/
theorem merge_canonical (a b : CountTable) : (merge a b).Canonical :=
  normalize_canonical (a.entries ++ b.entries)

/-- **B2**: `relabel` returns a canonical table. -/
theorem relabel_canonical (f : Numbers.HeapCode → Numbers.HeapCode) (t : CountTable) : (relabel f t).Canonical :=
  normalize_canonical (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (f e.1, e.2))

/-- **B2**: `coarsen` returns a canonical table. -/
theorem coarsen_canonical (k : ℕ) (t : CountTable) : (coarsen k t).Canonical :=
  normalize_canonical (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (truncateTo k e.1, e.2))

/-- **B2**: `mergeSubtree` returns a canonical table. -/
theorem mergeSubtree_canonical (a : Numbers.HeapCode) (t : CountTable) : (mergeSubtree a t).Canonical :=
  normalize_canonical (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (collapse a e.1, e.2))

/-- **B8: the smart constructor characterised**: `normalize` returns a table's own listing exactly when the table is
canonical. -/
theorem normalize_countTable_eq_iff (t : CountTable) : normalize (countTable t) = t ↔ t.Canonical := by
  constructor
  · intro h
    rw [← h]
    exact normalize_canonical (countTable t)
  · intro hc
    have hc' : t.entries.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧
        ∀ e ∈ t.entries, e.2 ≠ 0 := hc
    cases t with
    | mk l =>
      show CountTable.mk ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = CountTable.mk l
      rw [sumByKey_of_sorted l hc'.1, filter_nz_self l hc'.2]

/-- **B6: `normalize`'s spec**: its count at the code `v` is the sum of the listed counts at `v` (`M.fromListWith (+)`,
then `M.filter (/= 0)`). -/
theorem countAt_normalize (l : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) :
    countAt (normalize l) v = ((l.filter fun (e : Numbers.HeapCode × ℕ) => e.1 == v).map Prod.snd).sum := by
  show countAtGo v ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0) = keySum v l
  rw [countAtGo_eq_keySum v _ (pairwise_filter_nz (sumByKey l) (sumByKey_sorted l)), keySum_filter,
    keySum_sumByKey]

/-- **B2: one canonical table per count function**: two canonical tables are equal exactly when their counts agree at
every code. -/
theorem canonical_eq_iff {a b : CountTable} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ ∀ v : Numbers.HeapCode, countAt a v = countAt b v := by
  constructor
  · intro h v
    rw [h]
  · intro h
    have ha' : a.entries.Pairwise (fun (x y : Numbers.HeapCode × ℕ) => x.1.val < y.1.val) ∧
        ∀ e ∈ a.entries, e.2 ≠ 0 := ha
    have hb' : b.entries.Pairwise (fun (x y : Numbers.HeapCode × ℕ) => x.1.val < y.1.val) ∧
        ∀ e ∈ b.entries, e.2 ≠ 0 := hb
    have hl : a.entries = b.entries :=
      eq_of_countAtGo a.entries b.entries ha'.1 ha'.2 hb'.1 hb'.2 (fun v => h v)
    cases a
    cases b
    exact congrArg CountTable.mk hl

/-! ### Validity (B2) -/

/-- **B2**: `normalize` keeps validity: pairs at valid codes give a valid table. -/
theorem normalize_valid {l : List (Numbers.HeapCode × ℕ)} (hl : ∀ e ∈ l, e.1.Valid) : (normalize l).Valid := by
  show ∀ e ∈ ((sumByKey l).filter fun (e : Numbers.HeapCode × ℕ) => e.2 != 0), e.1.Valid
  intro e he
  exact sumByKey_keys Numbers.HeapCode.Valid l hl e (List.mem_filter.mp he).1

/-- **B2**: the count table of valid codes is valid. -/
theorem countOf_valid {ls : List Numbers.HeapCode} (hls : ∀ v ∈ ls, v.Valid) : (countOf ls).Valid := by
  have h : ∀ e ∈ ls.map (fun (l : Numbers.HeapCode) => (l, (1 : ℕ))), e.1.Valid := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact hls v hv
  exact normalize_valid h

/-- **B2**: `merge` keeps validity. -/
theorem merge_valid {a b : CountTable} (ha : a.Valid) (hb : b.Valid) : (merge a b).Valid := by
  have ha' : ∀ e ∈ a.entries, e.1.Valid := ha
  have hb' : ∀ e ∈ b.entries, e.1.Valid := hb
  have h : ∀ e ∈ a.entries ++ b.entries, e.1.Valid := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ha' e h1
    · exact hb' e h2
  exact normalize_valid h

/-- **B2**: `relabel` along a map sending valid codes to valid codes keeps validity. -/
theorem relabel_valid {f : Numbers.HeapCode → Numbers.HeapCode} (hf : ∀ v : Numbers.HeapCode, v.Valid → (f v).Valid)
    {t : CountTable} (ht : t.Valid) : (relabel f t).Valid := by
  have ht' : ∀ e ∈ t.entries, e.1.Valid := ht
  have h : ∀ e ∈ t.entries.map (fun (e : Numbers.HeapCode × ℕ) => (f e.1, e.2)), e.1.Valid := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hf x.1 (ht' x hx)
  exact normalize_valid h

/-- **B2**: a valid code truncated to any depth is valid. -/
theorem truncateTo_valid (k : ℕ) {v : Numbers.HeapCode} (hv : v.Valid) : (truncateTo k v).Valid := by
  obtain ⟨p, rfl⟩ := exists_enc_of_valid hv
  rw [truncateTo_enc_aux]
  exact Numbers.valid_enc _

/-- **B2**: `coarsen` keeps validity. -/
theorem coarsen_valid (k : ℕ) {t : CountTable} (ht : t.Valid) : (coarsen k t).Valid :=
  relabel_valid (f := truncateTo k) (fun _ hv => truncateTo_valid k hv) ht

/-- **B2**: `mergeSubtree` keeps validity, at any code `a`: a valid code at or below `a` makes `a` valid. -/
theorem mergeSubtree_valid (a : Numbers.HeapCode) {t : CountTable} (ht : t.Valid) : (mergeSubtree a t).Valid := by
  refine relabel_valid (f := collapse a) (fun v hv => ?_) ht
  obtain ⟨p, rfl⟩ := exists_enc_of_valid hv
  have hd : Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc p)) = p.length := Numbers.codeDepth_enc p
  unfold collapse
  by_cases h : Numbers.isAncestorOrSelf a (Numbers.HeapCode.mk (Labels.enc p)) = true
  · rw [if_pos h]
    unfold Numbers.isAncestorOrSelf at h
    rw [Bool.and_eq_true, hd] at h
    have h2 : Labels.enc p / 2 ^ (p.length - Numbers.codeDepth a) = a.val := beq_iff_eq.mp h.2
    have h3 : Labels.enc (Labels.ancestor (p.length - Numbers.codeDepth a) p) =
        Labels.enc p / 2 ^ (p.length - Numbers.codeDepth a) :=
      Labels.enc_ancestor (p.length - Numbers.codeDepth a) p (Nat.sub_le _ _)
    have h5 : Labels.enc (Labels.ancestor (p.length - Numbers.codeDepth a) p) = a.val := h3.trans h2
    have h4 := Labels.enc_pos (Labels.ancestor (p.length - Numbers.codeDepth a) p)
    clear h h2 h3
    show 1 ≤ a.val
    omega
  · rw [if_neg h]
    exact Numbers.valid_enc p

/-! ### C = F on codes: the `enc` bridge (B3) -/

/-- **B3, C = F: truncation.** `truncateTo k` of the encoding of `p` is the encoding of Labels' `truncate k p`, its
ancestor-or-self at depth at most `k`. -/
theorem truncateTo_enc (k : ℕ) (p : Labels.Label) :
    truncateTo k (Numbers.HeapCode.mk (Labels.enc p)) = Numbers.HeapCode.mk (Labels.enc (Labels.truncate k p)) :=
  truncateTo_enc_aux k p

/-- **B3, C = F: the leaf a merge moves.** `collapse` of two encodings is the encoding of CountMap's `collapse`. -/
theorem collapse_enc (a p : Labels.Label) :
    collapse (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc p)) =
      Numbers.HeapCode.mk (Labels.enc (CountMap.collapse a p)) := by
  have hi := Numbers.isAncestorOrSelf_enc a p
  unfold collapse CountMap.collapse
  by_cases h : Labels.AncOrSelf a p
  · have hb : Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc a))
        (Numbers.HeapCode.mk (Labels.enc p)) = true := by
      rw [hi]
      exact decide_eq_true h
    have h' : a.length ≤ p.length ∧ Labels.truncate a.length p = a := h
    rw [if_pos hb, if_pos h']
  · have hb : ¬ (Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc a))
        (Numbers.HeapCode.mk (Labels.enc p)) = true) := by
      rw [hi]
      exact fun h2 => h (of_decide_eq_true h2)
    have h' : ¬ (a.length ≤ p.length ∧ Labels.truncate a.length p = a) := h
    rw [if_neg hb, if_neg h']

/-! ### Helpers (private): every code, the code `0` included, through `truncateTo` and `collapse` -/

/-- `dec ∘ truncateTo k = truncate k ∘ dec` on every code: on a valid code by `truncateTo_enc`, and the code `0`
decodes to the root, which both leave in place. -/
private theorem dec_truncateTo (k : ℕ) (v : Numbers.HeapCode) :
    Labels.dec (truncateTo k v).val = Labels.truncate k (Labels.dec v.val) := by
  by_cases hv : v.Valid
  · obtain ⟨p, rfl⟩ := exists_enc_of_valid hv
    rw [truncateTo_enc]
    show Labels.dec (Labels.enc (Labels.truncate k p)) = Labels.truncate k (Labels.dec (Labels.enc p))
    rw [Labels.dec_enc, Labels.dec_enc]
  · have h0 : v.val = 0 := val_eq_zero_of_not_valid hv
    cases v with
    | mk n =>
      have hn : n = 0 := h0
      subst hn
      rw [truncateTo_zero]
      show Labels.dec 0 = Labels.truncate k (Labels.dec 0)
      rw [dec_zero]
      exact (Labels.truncate_of_le (d := k) (p := []) (Nat.zero_le k)).symm

/-- `collapse (enc a)` leaves the code `0` in place: `0` is below no code. -/
private theorem collapse_zero (a : Labels.Label) :
    collapse (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk 0) = Numbers.HeapCode.mk 0 := by
  have hnot : ¬ (Numbers.isAncestorOrSelf (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk 0) = true) := by
    intro h
    unfold Numbers.isAncestorOrSelf at h
    rw [Bool.and_eq_true] at h
    have h3 : 0 / 2 ^ (Numbers.codeDepth (Numbers.HeapCode.mk 0) -
        Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc a))) = Labels.enc a := beq_iff_eq.mp h.2
    rw [Nat.zero_div] at h3
    have h4 := Labels.enc_pos a
    clear h
    omega
  unfold collapse
  rw [if_neg hnot]

/-- CountMap's `collapse a` leaves the root in place. -/
private theorem collapse_nil (a : Labels.Label) : CountMap.collapse a [] = [] := by
  unfold CountMap.collapse
  by_cases h : a.length ≤ ([] : Labels.Label).length ∧ Labels.truncate a.length ([] : Labels.Label) = a
  · rw [if_pos h]
    have ht : Labels.truncate a.length ([] : Labels.Label) = [] := Labels.truncate_of_le (Nat.zero_le _)
    exact h.2.symm.trans ht
  · rw [if_neg h]

/-- `dec ∘ collapse (enc a) = collapse a ∘ dec` on every code. -/
private theorem dec_collapse (a : Labels.Label) (v : Numbers.HeapCode) :
    Labels.dec (collapse (Numbers.HeapCode.mk (Labels.enc a)) v).val = CountMap.collapse a (Labels.dec v.val) := by
  by_cases hv : v.Valid
  · obtain ⟨p, rfl⟩ := exists_enc_of_valid hv
    rw [collapse_enc]
    show Labels.dec (Labels.enc (CountMap.collapse a p)) = CountMap.collapse a (Labels.dec (Labels.enc p))
    rw [Labels.dec_enc, Labels.dec_enc]
  · have h0 : v.val = 0 := val_eq_zero_of_not_valid hv
    cases v with
    | mk n =>
      have hn : n = 0 := h0
      subst hn
      rw [collapse_zero]
      show Labels.dec 0 = CountMap.collapse a (Labels.dec 0)
      rw [dec_zero, collapse_nil]

/-! ### C = F on tables, read back as count maps (B1, B3) -/

/-- **B1: `normalize` keeps the read-back**: the canonical table of a list of pairs reads back as the pairs do,
summed. -/
theorem normalize_enc (l : List (Numbers.HeapCode × ℕ)) :
    ((countTable (normalize l)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      (l.map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum := by
  show rb (normalize l).entries = rb l
  exact rb_normalize l

/-- **B1, C = F: the empty table** reads back as the empty count map. -/
theorem emptyCT_enc :
    ((countTable emptyCT).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      (0 : CountMap.CountMap) := by
  show rb [] = 0
  exact rb_nil

/-- **B1, C = F: merging** (Prop-Relabel (iv); Spec.hs "countOf: a monoid homomorphism"): `merge` reads back as the
sum of the two count maps, F's merge. -/
theorem merge_enc (a b : CountTable) :
    ((countTable (merge a b)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      ((countTable a).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum +
        ((countTable b).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum := by
  show rb (normalize (a.entries ++ b.entries)).entries = rb a.entries + rb b.entries
  rw [rb_normalize, rb_append]

/-- **B3, C = F: counting a sample** (Dfn-Relabel's `countOf_D`): the count table of the encodings of the labels `xs`
reads back as CountMap's `countOf xs`. -/
theorem countOf_enc (xs : List Labels.Label) :
    ((countTable (countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))).map
        fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.countOf xs := by
  show rb (normalize ((xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)).map
      fun (l : Numbers.HeapCode) => (l, (1 : ℕ)))).entries = CountMap.countOf xs
  rw [rb_normalize]
  exact rb_countOf_enc xs

/-- **B3, C = F: the pushforward** (Dfn-Relabel's `relabel_f`): on a valid table, `relabel` along a map `fC` that is
`fF` on encodings reads back as CountMap's `relabel fF` of the read-back. -/
theorem relabel_enc {fC : Numbers.HeapCode → Numbers.HeapCode} {fF : Labels.Label → Labels.Label}
    (hf : ∀ p : Labels.Label, fC (Numbers.HeapCode.mk (Labels.enc p)) = Numbers.HeapCode.mk (Labels.enc (fF p)))
    {t : CountTable} (ht : t.Valid) :
    ((countTable (relabel fC t)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.relabel fF
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  have ht' : ∀ e ∈ t.entries, e.1.Valid := ht
  show rb (normalize (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (fC e.1, e.2))).entries =
    CountMap.relabel fF (rb t.entries)
  rw [rb_normalize]
  refine rb_relabel fC fF t.entries (fun e he => ?_)
  obtain ⟨p, hp⟩ := exists_enc_of_valid (ht' e he)
  rw [hp]
  show Labels.dec (fC (Numbers.HeapCode.mk (Labels.enc p))).val = fF (Labels.dec (Labels.enc p))
  rw [hf p]
  show Labels.dec (Labels.enc (fF p)) = fF (Labels.dec (Labels.enc p))
  rw [Labels.dec_enc, Labels.dec_enc]

/-- **B3, C = F: coarsening** (Dfn-Relabel's `coarsen_j`; Spec.hs "coarsen"): `coarsen k` reads back as CountMap's
`coarsen k` of the read-back, on any table (a code `0` reads back at the root and stays there). -/
theorem coarsen_enc (k : ℕ) (t : CountTable) :
    ((countTable (coarsen k t)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.coarsen k
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  show rb (normalize (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (truncateTo k e.1, e.2))).entries =
    CountMap.relabel (Labels.truncate k) (rb t.entries)
  rw [rb_normalize]
  exact rb_relabel (truncateTo k) (Labels.truncate k) t.entries (fun e _ => dec_truncateTo k e.1)

/-- **B3, C = F: merging a subtree** (Scala `LeafMap.mergeSubtree(at, _ + _)`): `mergeSubtree` at the encoding of `a`
reads back as CountMap's `mergeSubtree a` of the read-back, on any table (a code `0` reads back at the root and stays
there). -/
theorem mergeSubtree_enc (a : Labels.Label) (t : CountTable) :
    ((countTable (mergeSubtree (Numbers.HeapCode.mk (Labels.enc a)) t)).map
        fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.mergeSubtree a
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  show rb (normalize (t.entries.map fun (e : Numbers.HeapCode × ℕ) =>
      (collapse (Numbers.HeapCode.mk (Labels.enc a)) e.1, e.2))).entries =
    CountMap.relabel (CountMap.collapse a) (rb t.entries)
  rw [rb_normalize]
  exact rb_relabel (collapse (Numbers.HeapCode.mk (Labels.enc a))) (CountMap.collapse a) t.entries
    (fun e _ => dec_collapse a e.1)

/-- **B3, C = F: the count at a code**: on a canonical valid table, the count at the encoding of `p` is the read-back's
value at `p`. -/
theorem countAt_enc {t : CountTable} (hc : t.Canonical) (ht : t.Valid) (p : Labels.Label) :
    countAt t (Numbers.HeapCode.mk (Labels.enc p)) =
      (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) p := by
  have hc' : t.entries.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧
      ∀ e ∈ t.entries, e.2 ≠ 0 := hc
  have ht' : ∀ e ∈ t.entries, e.1.Valid := ht
  exact countAtGo_enc p t.entries hc'.1 ht'

/-- **B3, C = F: the count of a node** (Dfn-Relabel's `#_c(u)`): on a valid table, `mass` at the encoding of `u` is
CountMap's `mass` of the read-back at `u`. -/
theorem mass_enc {t : CountTable} (ht : t.Valid) (u : Labels.Label) :
    mass t (Numbers.HeapCode.mk (Labels.enc u)) =
      CountMap.mass
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) u := by
  have hd : Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc u)) = u.length := Numbers.codeDepth_enc u
  show countAt (coarsen (Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc u))) t)
      (Numbers.HeapCode.mk (Labels.enc u)) =
    CountMap.coarsen u.length
      (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) u
  rw [hd, countAt_enc (coarsen_canonical u.length t) (coarsen_valid u.length ht) u, coarsen_enc]

/-- **B3, C = F: the number of points** (Prop-Relabel (i)'s total; the Haskell's `mass`): `total` is CountMap's `total`
of the read-back. -/
theorem total_enc (t : CountTable) :
    total t =
      CountMap.total
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  show t.entries.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => acc + e.2) 0 = CountMap.total (rb t.entries)
  rw [foldl_total t.entries 0, Nat.zero_add]

/-- **B3, C = F: the largest count**: on a canonical valid table, `maxCnt` is CountMap's `maxCnt` of the read-back. -/
theorem maxCnt_enc {t : CountTable} (hc : t.Canonical) (ht : t.Valid) :
    maxCnt t =
      CountMap.maxCnt
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  have hc' : t.entries.Pairwise (fun (a b : Numbers.HeapCode × ℕ) => a.1.val < b.1.val) ∧
      ∀ e ∈ t.entries, e.2 ≠ 0 := hc
  have ht' : ∀ e ∈ t.entries, e.1.Valid := ht
  have hrb : ∀ q : Labels.Label, rb t.entries q = countAtGo (Numbers.HeapCode.mk (Labels.enc q)) t.entries :=
    fun q => (countAtGo_enc q t.entries hc'.1 ht').symm
  show t.entries.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) 0 = CountMap.maxCnt (rb t.entries)
  apply Nat.le_antisymm
  · apply foldl_max_le _ t.entries 0 (Nat.zero_le _)
    intro e he
    have h1 : countAtGo e.1 t.entries = e.2 := countAtGo_of_mem t.entries hc'.1 e he
    have h2 : e.1 = Numbers.HeapCode.mk (Labels.enc (Labels.dec e.1.val)) := eq_enc_dec (ht' e he)
    have h3 : rb t.entries (Labels.dec e.1.val) = e.2 := by
      rw [hrb, ← h2, h1]
    exact Nat.le_trans (Nat.le_of_eq h3.symm) (CountMap.le_maxCnt (rb t.entries) (Labels.dec e.1.val))
  · have hq : ∀ q ∈ (rb t.entries).support,
        rb t.entries q ≤ t.entries.foldl (fun (acc : ℕ) (e : Numbers.HeapCode × ℕ) => max acc e.2) 0 := by
      intro q _
      rw [hrb q]
      exact countAtGo_le _ _ t.entries (foldl_max_ge t.entries 0).2
    unfold CountMap.maxCnt
    first
    | exact Finset.sup_le hq
    | exact Finset.sup_le_iff.mpr hq

end ProveDog.RegularPaving.CountTables

#print axioms ProveDog.RegularPaving.CountTables.normalize_canonical
#print axioms ProveDog.RegularPaving.CountTables.emptyCT_canonical
#print axioms ProveDog.RegularPaving.CountTables.countOf_canonical
#print axioms ProveDog.RegularPaving.CountTables.merge_canonical
#print axioms ProveDog.RegularPaving.CountTables.relabel_canonical
#print axioms ProveDog.RegularPaving.CountTables.coarsen_canonical
#print axioms ProveDog.RegularPaving.CountTables.mergeSubtree_canonical
#print axioms ProveDog.RegularPaving.CountTables.normalize_countTable_eq_iff
#print axioms ProveDog.RegularPaving.CountTables.countAt_normalize
#print axioms ProveDog.RegularPaving.CountTables.canonical_eq_iff
#print axioms ProveDog.RegularPaving.CountTables.normalize_valid
#print axioms ProveDog.RegularPaving.CountTables.countOf_valid
#print axioms ProveDog.RegularPaving.CountTables.merge_valid
#print axioms ProveDog.RegularPaving.CountTables.relabel_valid
#print axioms ProveDog.RegularPaving.CountTables.truncateTo_valid
#print axioms ProveDog.RegularPaving.CountTables.coarsen_valid
#print axioms ProveDog.RegularPaving.CountTables.mergeSubtree_valid
#print axioms ProveDog.RegularPaving.CountTables.truncateTo_enc
#print axioms ProveDog.RegularPaving.CountTables.collapse_enc
#print axioms ProveDog.RegularPaving.CountTables.normalize_enc
#print axioms ProveDog.RegularPaving.CountTables.emptyCT_enc
#print axioms ProveDog.RegularPaving.CountTables.merge_enc
#print axioms ProveDog.RegularPaving.CountTables.countOf_enc
#print axioms ProveDog.RegularPaving.CountTables.relabel_enc
#print axioms ProveDog.RegularPaving.CountTables.coarsen_enc
#print axioms ProveDog.RegularPaving.CountTables.mergeSubtree_enc
#print axioms ProveDog.RegularPaving.CountTables.countAt_enc
#print axioms ProveDog.RegularPaving.CountTables.mass_enc
#print axioms ProveDog.RegularPaving.CountTables.total_enc
#print axioms ProveDog.RegularPaving.CountTables.maxCnt_enc
