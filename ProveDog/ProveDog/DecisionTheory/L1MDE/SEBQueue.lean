/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBQueue
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Thresholds
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDog.ProveDog.RegularPaving.Numbers
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.CountTables
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Thresholds
public import ProveDog.ProveDog.RegularPaving.Pavings
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Order.Basic

/-!
# L1 of the L1MDE spines, the SEBTreeMC splitting queue: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBQueue. Of the three layers (definitions, statements, proofs), this is the proof layer. The computable splitting queue
(layer C: `psiD`, `maxLeafFrom`, `maxLeaf`, `splitLeaf`, `splitQueueGo`, `pqRun`, `pqSplits`, `pqState`,
`pqThreshold`, `countCrit`, `sebTest`, `sebRun`, `sebSplits`, `sebTerminal`) lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBQueue`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBQueue`,
which this module never imports. It imports the Defs layers the Statements layer imports (Consistency's for its
definition `SEBTerminal` only: no Consistency proof module is imported, none exists at L1), and the proof modules whose
frozen theorems it cites, under their Statements names, never re-proved:
- Numbers: `codeDepth_enc`, `childCode_enc`, `valid_enc`. Labels: `enc_injective`, `enc_dec`, `dec_enc`, `enc_parent`,
  `leftRight_irrefl` (and the Defs' `enc_pos`). CountMap: `atDepth_zero`, `atDepth_add`.
- CountTables: `countAt_normalize`, `countOf_valid`, `coarsen_valid`, `countOf_enc`, `mass_enc`, `total_enc`.
- ThresholdPaving: `card_leavesOf`, `mem_internalSet_iff`, `card_internalSet_le`.
- Thresholds: `countAt_nodeCounts`, `mem_thresholdInternal`, `nodeCounts_canonical`, `thresholdPaving_canonical`,
  `thresholdPaving_enc`, `sStar_enc`, `thresholdPaving_condG`.
- Pavings (its proof module written beside this one, cited by its frozen Statements names): `pavingLeaves_enc` and
  `paving_eq_iff`.
- PQThreshold: `prop_pqThreshold_i`. SEB: `lem_seb_noG`, `sebRun_inv`.
Narrow Mathlib: `Finset`'s empty set, `card`, `toFinset` and `image`, and the order on `ℤ`.

The book: Dfn-SEB, the priority `ψ_D` of sec-seb, Lem-SEB and
Prop-PQThreshold (i). How the proofs go:
- The priority. `psiD_enc` is CountTables' `mass_enc` with `countOf_enc` and Numbers' `codeDepth_enc`. `psiD_mono` is
  proved on C directly, on any table: a code whose truncation one level below a valid `u` is a child of `u` truncates
  to `u`, so every count listed at the child is listed at `u` (`countAt_normalize`). It is the C twin of Consistency's
  frozen `prioMono_psiD`; no F monotonicity of `SEB.psiD` is needed here (Lem-SEB's F theorems take none), so no helper
  holds that content.
- The tie rule (`maxLeaf_spec`): `maxLeafFrom`'s fold keeps one of its inputs, of largest priority, of smallest code
  among those; two such leaves have equal priority and equal code, so the characterisation determines the leaf.
- The queue, on C. Every run is a prefix of the run that always splits, stopped after its own number of splits
  (`sqg_prefix_aux`, which is `sebRun_eq_pqRun`), and the run that always splits, one step longer, is one more split at
  its end (`sqg_true_snoc_aux`). A canonical paving always has a leaf (the root, or the left child of its largest
  internal node), and splitting a leaf keeps it canonical and adds one internal node (`pqState_canonical`, by induction
  on `k`). A run ends because its fuel is spent or its loop test fails (`sqg_end_aux`), and each of its splits passed the
  test (`sqg_trace_aux`); with `j + 1` leaves after `j` splits, SEBTreeMC makes fewer than `mbar` splits, so its fuel
  `mbar` never binds (`sebTerminal_stop`).
- The bridges (B3). A canonical paving's internal nodes encode the finite set of their decodings (`encSet_aux`), which
  is ancestor-closed (Lem-Internal (i), from `internalOk`); with Pavings' `pavingLeaves_enc` the leaf `maxLeaf` finds is
  PQThreshold's `IsMaxLeaf`, and the leaves number `j + 1` (ThresholdPaving's `card_leavesOf`). The run `θ, x` of F's
  queue is read off C's run: `θ j` the decoded internal nodes after `j` splits, `x j` the decoded `j`-th split node.
- The B6 statements transport F's theorems across these bridges: Prop-PQThreshold (i) from PQThreshold's
  `prop_pqThreshold_i` for the priority read on labels (monotone by Numbers' `childCode_enc`); Lem-SEB from SEB's
  `lem_seb_noG` and `sebRun_inv` on the read-back count map of a valid depth-`D` table (its `AtDepth`), with
  Thresholds' theorems for `s*_D` and Pavings' `paving_eq_iff` for the equality of pavings; the `bound` and (G) forms
  from ThresholdPaving's `card_internalSet_le` and Thresholds' `thresholdPaving_condG`.

The private helpers (suffix `_aux`) re-prove the list facts the built release modules re-prove (Thresholds' helpers are
private there), read Pavings' sets of codes and leaves, CountTables' `normalize` and the read-back of a table, and carry
the queue's bookkeeping (`snocStep_aux`, one more split at the end of a run; `pqTheta_aux` and `pqX_aux`, the run read
on labels). `ite_pos_aux` and `ite_neg_aux` replace core's `if_pos` and `if_neg`. Every hypothesis is the statement's
own.

`first` keeps alternatives, each closing its goal on its own, in: `filter_cons_pos_aux`, `filter_cons_neg_aux`,
`flatMap_cons_aux`, `mem_flatMap_aux`, `pairwise_cons_iff_aux` (the constructor's field order), `range_map_succ_aux`
(core's `List.range_succ`, then `simp`), `pairwise_map_range_aux`, `getD_append_aux` (defeq, then `simp`),
`any_true_of_mem_aux`, `childCode_half_aux` (`show`, then `simp`), `truncate_child_aux` (`Nat.pow_one` / `pow_one`,
`Nat.pow_succ` / `pow_succ`), `maxLeaf_spec` and `sqg_end_aux` (`Option.some.inj`, then `cases`),
`codeSetInsert_cons_aux`, `mem_sortLR_aux`, `pavingLeaves_nil_aux`, `pavingLeaves_cons_aux`, `atDepth_readBack_aux`,
`sqg_succ_aux` (`rfl`, then the equation lemmas), and `pq_enc_aux` (`List.toFinset_nil`; `List.range 0`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBQueue

open ProveDog.RegularPaving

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

/-- `Pairwise` of a list with one entry appended. -/
private theorem pairwise_snoc_aux {α : Type} {R : α → α → Prop} {u : α} :
    ∀ L : List α, L.Pairwise R → (∀ a ∈ L, R a u) → (L ++ [u]).Pairwise R
  | [], _, _ => by
    show [u].Pairwise R
    exact pairwise_cons_iff_aux.mpr ⟨fun a ha => (not_mem_nil_aux ha).elim, List.Pairwise.nil⟩
  | a :: L, h, hu => by
    obtain ⟨h1, h2⟩ := pairwise_cons_iff_aux.mp h
    show (a :: (L ++ [u])).Pairwise R
    refine pairwise_cons_iff_aux.mpr ⟨fun b hb => ?_,
      pairwise_snoc_aux L h2 (fun b hb => hu b (List.Mem.tail _ hb))⟩
    rcases (mem_append_iff_aux b L [u]).mp hb with hb' | hb'
    · exact h1 b hb'
    · rcases mem_cons_iff_aux.mp hb' with h' | h'
      · rw [h']
        exact hu a (List.Mem.head _)
      · exact (not_mem_nil_aux h').elim

/-- `List.range (k + 1)`, mapped: the map of `List.range k`, then the value at `k` (core's `List.range_succ`). -/
private theorem range_map_succ_aux {α : Type} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by
  first
  | (rw [List.range_succ, List.map_append]; rfl)
  | (rw [List.range_succ, List.map_append, List.map_cons, List.map_nil])
  | (simp [List.range_succ]; done)

/-- A list of values `f 0, ..., f (n - 1)` is `Pairwise R` when `R (f i) (f j)` for all `i < j < n`. -/
private theorem pairwise_map_range_aux {α : Type} (R : α → α → Prop) (f : ℕ → α) :
    ∀ n : ℕ, (∀ i j : ℕ, i < j → j < n → R (f i) (f j)) → ((List.range n).map f).Pairwise R
  | 0, _ => by
    first
    | exact List.Pairwise.nil
    | simp
  | n + 1, h => by
    rw [range_map_succ_aux]
    refine pairwise_snoc_aux _ (pairwise_map_range_aux R f n (fun i j hij hjn => h i j hij (by omega))) ?_
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact h i n (List.mem_range.mp hi) (by omega)

/-- The entry at index `|L|` of `L ++ [u]` is `u`. -/
private theorem getD_append_aux {α : Type} (u d : α) : ∀ L : List α, (L ++ [u]).getD L.length d = u
  | [] => by
    first
    | rfl
    | simp
  | a :: L => by
    have ih := getD_append_aux u d L
    first
    | exact ih
    | (simp; done)
    | (simp at ih ⊢; exact ih)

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

private theorem decide_false_aux {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by
  cases hd : decide p
  · rfl
  · rw [decide_eq_true_eq] at hd
    exact absurd hd h

/-- An `if` whose condition holds (replaces core's `if_pos`, by cases on the decision). -/
private theorem ite_pos_aux {α : Type} {c : Prop} {h : Decidable c} (hc : c) (a b : α) : @ite α c h a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

/-- An `if` whose condition fails (replaces core's `if_neg`, by cases on the decision). -/
private theorem ite_neg_aux {α : Type} {c : Prop} {h : Decidable c} (hc : ¬ c) (a b : α) : @ite α c h a b = b := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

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

/-- A child's code, halved, is its parent's. -/
private theorem childCode_half_aux (v : Numbers.HeapCode) (b : Bool) : (Numbers.childCode v b).val / 2 = v.val := by
  cases b
  · first
    | (show (2 * v.val + 0) / 2 = v.val
       omega)
    | (simp [Numbers.childCode]; done)
    | (simp [Numbers.childCode]; omega)
  · first
    | (show (2 * v.val + 1) / 2 = v.val
       omega)
    | (simp [Numbers.childCode]; done)
    | (simp [Numbers.childCode]; omega)

/-- A child of a valid node is one level deeper (Numbers' `childCode_enc` and `codeDepth_enc`). -/
private theorem codeDepth_child_aux {u : Numbers.HeapCode} (hu : u.Valid) (b : Bool) :
    Numbers.codeDepth (Numbers.childCode u b) = Numbers.codeDepth u + 1 := by
  obtain ⟨p, hp⟩ : ∃ p : Labels.Label, u = Numbers.HeapCode.mk (Labels.enc p) := ⟨_, code_eq_enc_dec_aux hu⟩
  subst hp
  rw [Numbers.childCode_enc, codeDepth_enc_aux, codeDepth_enc_aux]
  all_goals rfl

/-! ### Helpers (private): the listed counts at a code -/

/-- The counts listed at the code `v`, summed (CountTables' `countAt_normalize`'s right side). -/
private def sumAt_aux (L : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) : ℕ :=
  ((L.filter fun (e : Numbers.HeapCode × ℕ) => e.1 == v).map Prod.snd).sum

/-- CountTables' `countAt_normalize`, through `sumAt_aux`. -/
private theorem countAt_normalize_aux (l : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) :
    CountTables.countAt (CountTables.normalize l) v = sumAt_aux l v :=
  CountTables.countAt_normalize l v

private theorem sumAt_cons_pos_aux {v : Numbers.HeapCode} {e : Numbers.HeapCode × ℕ}
    (L : List (Numbers.HeapCode × ℕ)) (h : e.1 = v) : sumAt_aux (e :: L) v = e.2 + sumAt_aux L v := by
  unfold sumAt_aux
  rw [filter_cons_pos_aux (fun (x : Numbers.HeapCode × ℕ) => x.1 == v) e L (beq_iff_eq.mpr h), List.map_cons,
    List.sum_cons]

private theorem sumAt_cons_neg_aux {v : Numbers.HeapCode} {e : Numbers.HeapCode × ℕ}
    (L : List (Numbers.HeapCode × ℕ)) (h : e.1 ≠ v) : sumAt_aux (e :: L) v = sumAt_aux L v := by
  unfold sumAt_aux
  rw [filter_cons_neg_aux (fun (x : Numbers.HeapCode × ℕ) => x.1 == v) e L (fun h' => h (beq_iff_eq.mp h'))]

/-- `mass t v` is the sum of the counts listed at `v` once every code is truncated to `v`'s depth. -/
private theorem mass_eq_sumAt_aux (t : CountTables.CountTable) (v : Numbers.HeapCode) :
    CountTables.mass t v =
      sumAt_aux
        (t.entries.map fun (e : Numbers.HeapCode × ℕ) => (CountTables.truncateTo (Numbers.codeDepth v) e.1, e.2)) v := by
  show CountTables.countAt (CountTables.normalize (t.entries.map fun (e : Numbers.HeapCode × ℕ) =>
      (CountTables.truncateTo (Numbers.codeDepth v) e.1, e.2))) v = _
  exact countAt_normalize_aux _ v

/-- Relabelling along `f` and `g` with `f x = a → g x = b`: the count at `a` is at most the count at `b`. -/
private theorem sumAt_map_le_aux (f g : Numbers.HeapCode → Numbers.HeapCode) (a b : Numbers.HeapCode)
    (h : ∀ x : Numbers.HeapCode, f x = a → g x = b) : ∀ L : List (Numbers.HeapCode × ℕ),
    sumAt_aux (L.map fun (e : Numbers.HeapCode × ℕ) => (f e.1, e.2)) a ≤
      sumAt_aux (L.map fun (e : Numbers.HeapCode × ℕ) => (g e.1, e.2)) b
  | [] => Nat.le_refl _
  | e :: L => by
    rw [List.map_cons, List.map_cons]
    have ih := sumAt_map_le_aux f g a b h L
    by_cases hf : f e.1 = a
    · rw [sumAt_cons_pos_aux (e := (f e.1, e.2)) _ hf, sumAt_cons_pos_aux (e := (g e.1, e.2)) _ (h e.1 hf)]
      exact Nat.add_le_add_left ih _
    · rw [sumAt_cons_neg_aux (e := (f e.1, e.2)) _ hf]
      by_cases hg : g e.1 = b
      · rw [sumAt_cons_pos_aux (e := (g e.1, e.2)) _ hg]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · rw [sumAt_cons_neg_aux (e := (g e.1, e.2)) _ hg]
        exact ih

/-- A code whose truncation to one level below a valid `u` is the child `uL` or `uR` truncates to `u` itself. -/
private theorem truncate_child_aux {u : Numbers.HeapCode} (hu : u.Valid) (b : Bool) (x : Numbers.HeapCode)
    (h : CountTables.truncateTo (Numbers.codeDepth u + 1) x = Numbers.childCode u b) :
    CountTables.truncateTo (Numbers.codeDepth u) x = u := by
  have hdc := codeDepth_child_aux hu b
  have hhalf := childCode_half_aux u b
  unfold CountTables.truncateTo at h ⊢
  by_cases hx : Numbers.codeDepth x ≤ Numbers.codeDepth u + 1
  · rw [ite_pos_aux hx] at h
    rw [h, hdc, ite_neg_aux (show ¬ Numbers.codeDepth u + 1 ≤ Numbers.codeDepth u by omega),
      show Numbers.codeDepth u + 1 - Numbers.codeDepth u = 1 by omega]
    apply heapCode_ext_aux
    first
    | (show (Numbers.childCode u b).val / 2 = u.val
       exact hhalf)
    | (show (Numbers.childCode u b).val / 2 ^ 1 = u.val
       rw [Nat.pow_one]
       exact hhalf)
    | (show (Numbers.childCode u b).val / 2 ^ 1 = u.val
       rw [pow_one]
       exact hhalf)
  · rw [ite_neg_aux hx] at h
    have hv : x.val / 2 ^ (Numbers.codeDepth x - (Numbers.codeDepth u + 1)) = (Numbers.childCode u b).val :=
      congrArg Numbers.HeapCode.val h
    rw [ite_neg_aux (show ¬ Numbers.codeDepth x ≤ Numbers.codeDepth u by omega)]
    apply heapCode_ext_aux
    show x.val / 2 ^ (Numbers.codeDepth x - Numbers.codeDepth u) = u.val
    rw [show Numbers.codeDepth x - Numbers.codeDepth u = (Numbers.codeDepth x - (Numbers.codeDepth u + 1)) + 1 by omega]
    first
    | (rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hv]
       exact hhalf)
    | (rw [pow_succ, ← Nat.div_div_eq_div_mul, hv]
       exact hhalf)

/-- **A child holds at most its parent's points**, on any table (the C side of ThresholdPaving's `mass_child_le`,
proved from the definitions: every code counted at the child is counted at the parent). -/
private theorem mass_child_le_aux (t : CountTables.CountTable) {u : Numbers.HeapCode} (hu : u.Valid) (b : Bool) :
    CountTables.mass t (Numbers.childCode u b) ≤ CountTables.mass t u := by
  rw [mass_eq_sumAt_aux t (Numbers.childCode u b), mass_eq_sumAt_aux t u, codeDepth_child_aux hu b]
  exact sumAt_map_le_aux (CountTables.truncateTo (Numbers.codeDepth u + 1))
    (CountTables.truncateTo (Numbers.codeDepth u)) (Numbers.childCode u b) u (truncate_child_aux hu b) t.entries

/-! ### Helpers (private): the count at a code, and a sample's count table -/

private theorem countAtGo_of_not_mem_aux (v : Numbers.HeapCode) :
    ∀ L : List (Numbers.HeapCode × ℕ), (∀ e ∈ L, e.1 ≠ v) → CountTables.countAtGo v L = 0
  | [], _ => rfl
  | e :: L, h => by
    show (if e.1 = v then e.2 else CountTables.countAtGo v L) = 0
    rw [ite_neg_aux (h e (List.Mem.head _))]
    exact countAtGo_of_not_mem_aux v L (fun x hx => h x (List.Mem.tail _ hx))

/-- A valid table counts nothing at the code `0`. -/
private theorem countAt_valid_zero_aux {t : CountTables.CountTable} (ht : t.Valid) {v : Numbers.HeapCode}
    (h0 : v.val = 0) : CountTables.countAt t v = 0 :=
  countAtGo_of_not_mem_aux v t.entries (fun e he hev => by
    have h1 : 1 ≤ e.1.val := ht e he
    rw [hev] at h1
    omega)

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
    · rw [ite_pos_aux h1] at he
      rcases mem_cons_iff_aux.mp he with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr ⟨e, h, rfl⟩
    · rw [ite_neg_aux h1] at he
      by_cases h2 : x.1.val = y.1.val
      · rw [ite_pos_aux h2] at he
        rcases mem_cons_iff_aux.mp he with h | h
        · exact Or.inr ⟨y, List.Mem.head _, (congrArg Prod.fst h).symm⟩
        · exact Or.inr ⟨e, List.Mem.tail _ h, rfl⟩
      · rw [ite_neg_aux h2] at he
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

/-! ### Helpers (private): the read-back of a valid table as a count map -/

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

/-- C = F for the priority on a valid table, against its read-back (CountTables' `mass_enc`, Numbers'
`codeDepth_enc`). -/
private theorem psiD_readBack_aux (dD : ℕ) {t : CountTables.CountTable} (hv : t.Valid) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (u : Labels.Label) :
    psiD dD t (Numbers.HeapCode.mk (Labels.enc u)) = SEB.psiD dD c u := by
  show (if Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc u)) < dD then
      ((CountTables.mass t (Numbers.HeapCode.mk (Labels.enc u)) : ℕ) : ℤ) else -1) =
    (if u.length < dD then ((CountMap.mass c u : ℕ) : ℤ) else -1)
  rw [codeDepth_enc_aux u, mass_readBack_aux hv hR u]

/-- F's `ψ_D` at a node of depth `< D` is its count. -/
private theorem seb_psiD_of_lt_aux {D : ℕ} {c : CountMap.CountMap} {l : Labels.Label} (h : l.length < D) :
    SEB.psiD D c l = ((CountMap.mass c l : ℕ) : ℤ) := by
  show (if l.length < D then ((CountMap.mass c l : ℕ) : ℤ) else -1) = _
  rw [ite_pos_aux h]

/-- F's `ψ_D` above `cap` at a leaf contradicts the count criterion. -/
private theorem psiD_gt_cap_aux {D cap : ℕ} {c : CountMap.CountMap} {S : Finset Labels.Label} {l : Labels.Label}
    (hC : SEB.CountCrit D cap c S) (hl : l ∈ ThresholdPaving.leavesOf S) (h : (cap : ℤ) < SEB.psiD D c l) : False := by
  rcases Nat.lt_or_ge l.length D with hd | hd
  · rw [seb_psiD_of_lt_aux hd] at h
    have h1 : CountMap.mass c l ≤ cap := hC l hl hd
    omega
  · have h2 : SEB.psiD D c l = -1 := by
      show (if l.length < D then ((CountMap.mass c l : ℕ) : ℤ) else -1) = -1
      rw [ite_neg_aux (show ¬ l.length < D by omega)]
    rw [h2] at h
    omega

/-! ### The priority `ψ_D` (sec-seb) -/

/-- **B3, C = F: the priority `ψ_D`** (sec-seb, after Dfn-SEB): on the count table of the labels `xs`, `psiD` at the
encoding of `u` is F's `SEB.psiD` of CountMap's `countOf xs` at `u`, at every node and depth cap. -/
theorem psiD_enc (dD : ℕ) (xs : List Labels.Label) (u : Labels.Label) :
    psiD dD (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))
        (Numbers.HeapCode.mk (Labels.enc u)) =
      SEB.psiD dD (CountMap.countOf xs) u := by
  exact psiD_readBack_aux dD (countOf_enc_valid_aux xs) (CountTables.countOf_enc xs) u

/-- **B6: `ψ_D` is monotone** (sec-seb: "This priority `ψ_D` is monotone"; Consistency's `prioMono_psiD`, on C): on any
table, a child of a valid node has priority at most its parent's (a child of depth `< dD` holds at most its parent's
points, and a deeper child has priority `-1`). -/
theorem psiD_mono (dD : ℕ) (t : CountTables.CountTable) (b : Bool) {u : Numbers.HeapCode} (hu : u.Valid) :
    psiD dD t (Numbers.childCode u b) ≤ psiD dD t u := by
  have hdc := codeDepth_child_aux hu b
  have hm := mass_child_le_aux t hu b
  show (if Numbers.codeDepth (Numbers.childCode u b) < dD then
      ((CountTables.mass t (Numbers.childCode u b) : ℕ) : ℤ) else -1) ≤
    (if Numbers.codeDepth u < dD then ((CountTables.mass t u : ℕ) : ℤ) else -1)
  rw [hdc]
  by_cases h1 : Numbers.codeDepth u + 1 < dD
  · rw [ite_pos_aux h1, ite_pos_aux (show Numbers.codeDepth u < dD by omega)]
    all_goals omega
  · rw [ite_neg_aux h1]
    by_cases h2 : Numbers.codeDepth u < dD
    · rw [ite_pos_aux h2]
      all_goals omega
    · rw [ite_neg_aux h2]
      all_goals omega

/-! ### Helpers (private): `maxLeafFrom`'s fold -/

/-- `maxLeafFrom`'s fold from `best` over `rest` returns one of them, of largest priority, and of smallest code among
those of its priority. -/
private theorem maxLeafFrom_spec_aux (ψ : Numbers.HeapCode → ℤ) :
    ∀ (rest : List Numbers.HeapCode) (best : Numbers.HeapCode),
      (maxLeafFrom ψ best rest = best ∨ maxLeafFrom ψ best rest ∈ rest) ∧
        (∀ v : Numbers.HeapCode, (v = best ∨ v ∈ rest) → ψ v ≤ ψ (maxLeafFrom ψ best rest)) ∧
        (∀ v : Numbers.HeapCode, (v = best ∨ v ∈ rest) → ψ v = ψ (maxLeafFrom ψ best rest) →
          (maxLeafFrom ψ best rest).val ≤ v.val)
  | [], best => by
    refine ⟨Or.inl rfl, fun v hv => ?_, fun v hv _ => ?_⟩
    · rcases hv with h | h
      · subst h
        exact Int.le_refl _
      · exact (not_mem_nil_aux h).elim
    · rcases hv with h | h
      · subst h
        exact Nat.le_refl _
      · exact (not_mem_nil_aux h).elim
  | l :: rest, best => by
    have hdef : maxLeafFrom ψ best (l :: rest) =
        maxLeafFrom ψ (if ψ best < ψ l ∨ (ψ best = ψ l ∧ l.val < best.val) then l else best) rest := rfl
    rw [hdef]
    by_cases hc : ψ best < ψ l ∨ (ψ best = ψ l ∧ l.val < best.val)
    · rw [ite_pos_aux hc]
      obtain ⟨h1, h2, h3⟩ := maxLeafFrom_spec_aux ψ rest l
      obtain ⟨m, hm⟩ : ∃ m : Numbers.HeapCode, maxLeafFrom ψ l rest = m := ⟨_, rfl⟩
      rw [hm] at h1 h2 h3 ⊢
      have hbl : ψ best ≤ ψ l := by
        rcases hc with h | ⟨h, _⟩
        · omega
        · omega
      have hlm : ψ l ≤ ψ m := h2 l (Or.inl rfl)
      refine ⟨?_, fun v hv => ?_, fun v hv hvm => ?_⟩
      · rcases h1 with h | h
        · refine Or.inr ?_
          rw [h]
          exact List.Mem.head _
        · exact Or.inr (List.Mem.tail _ h)
      · rcases hv with h | h
        · rw [h]
          omega
        · rcases mem_cons_iff_aux.mp h with h' | h'
          · rw [h']
            exact hlm
          · exact h2 v (Or.inr h')
      · rcases hv with h | h
        · rw [h] at hvm ⊢
          have hml : m.val ≤ l.val := h3 l (Or.inl rfl) (by omega)
          rcases hc with h' | ⟨_, h'⟩
          · omega
          · omega
        · rcases mem_cons_iff_aux.mp h with h' | h'
          · rw [h'] at hvm ⊢
            exact h3 l (Or.inl rfl) hvm
          · exact h3 v (Or.inr h') hvm
    · rw [ite_neg_aux hc]
      obtain ⟨h1, h2, h3⟩ := maxLeafFrom_spec_aux ψ rest best
      obtain ⟨m, hm⟩ : ∃ m : Numbers.HeapCode, maxLeafFrom ψ best rest = m := ⟨_, rfl⟩
      rw [hm] at h1 h2 h3 ⊢
      have hc1 : ¬ ψ best < ψ l := fun h => hc (Or.inl h)
      have hc2 : ¬ (ψ best = ψ l ∧ l.val < best.val) := fun h => hc (Or.inr h)
      have hbm : ψ best ≤ ψ m := h2 best (Or.inl rfl)
      refine ⟨?_, fun v hv => ?_, fun v hv hvm => ?_⟩
      · rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (List.Mem.tail _ h)
      · rcases hv with h | h
        · rw [h]
          exact hbm
        · rcases mem_cons_iff_aux.mp h with h' | h'
          · rw [h']
            omega
          · exact h2 v (Or.inr h')
      · rcases hv with h | h
        · rw [h] at hvm ⊢
          exact h3 best (Or.inl rfl) hvm
        · rcases mem_cons_iff_aux.mp h with h' | h'
          · rw [h'] at hvm ⊢
            have hmb : m.val ≤ best.val := h3 best (Or.inl rfl) (by omega)
            have hle : best.val ≤ l.val := by
              rcases Nat.lt_or_ge l.val best.val with h4 | h4
              · exact (hc2 ⟨by omega, h4⟩).elim
              · exact h4
            omega
          · exact h3 v (Or.inr h') hvm

/-! ### The leaf of largest priority (the tie rule) -/

/-- **B8: the leaf the queue splits, characterised** (the tie rule): `maxLeaf` finds a leaf exactly when there is one,
and the leaf it finds is the one of largest priority with the smallest heap code among those (the shallowest, then the
leftmost: the breadth-first order of the code's rounds), whatever the order of the list. -/
theorem maxLeaf_spec (ψ : Numbers.HeapCode → ℤ) (ls : List Numbers.HeapCode) :
    (maxLeaf ψ ls = none ↔ ls = []) ∧
      ∀ u : Numbers.HeapCode, maxLeaf ψ ls = some u ↔
        u ∈ ls ∧ (∀ v ∈ ls, ψ v ≤ ψ u) ∧ ∀ v ∈ ls, ψ v = ψ u → u.val ≤ v.val := by
  cases ls with
  | nil =>
    refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun u => ⟨fun h => ?_, fun h => (not_mem_nil_aux h.1).elim⟩⟩
    have h' : (none : Option Numbers.HeapCode) = some u := h
    cases h'
  | cons l rest =>
    obtain ⟨h1, h2, h3⟩ := maxLeafFrom_spec_aux ψ rest l
    have hmem : maxLeafFrom ψ l rest ∈ l :: rest := by
      rcases h1 with h4 | h4
      · rw [h4]
        exact List.Mem.head _
      · exact List.Mem.tail _ h4
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h' : some (maxLeafFrom ψ l rest) = none := h
      cases h'
    · cases h
    · have hu : maxLeafFrom ψ l rest = u := by
        have h' : some (maxLeafFrom ψ l rest) = some u := h
        first
        | exact Option.some.inj h'
        | (cases h'; rfl)
      rw [← hu]
      exact ⟨hmem, fun v hv => h2 v (mem_cons_iff_aux.mp hv), fun v hv hvu => h3 v (mem_cons_iff_aux.mp hv) hvu⟩
    · obtain ⟨hu, hmax, hmin⟩ := h
      have e1 : ψ u ≤ ψ (maxLeafFrom ψ l rest) := h2 u (mem_cons_iff_aux.mp hu)
      have e2 : ψ (maxLeafFrom ψ l rest) ≤ ψ u := hmax _ hmem
      have e3 : (maxLeafFrom ψ l rest).val ≤ u.val := h3 u (mem_cons_iff_aux.mp hu) (by omega)
      have e4 : u.val ≤ (maxLeafFrom ψ l rest).val := hmin _ hmem (by omega)
      have he : maxLeafFrom ψ l rest = u := heapCode_ext_aux (by omega)
      show some (maxLeafFrom ψ l rest) = some u
      rw [he]

/-! ### Helpers (private): Pavings' sets of codes and leaves -/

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

/-- Inserting a new code lengthens the set by one. -/
private theorem codeSetInsert_length_aux (c : Numbers.HeapCode) : ∀ L : List Numbers.HeapCode,
    c ∉ L → (Pavings.codeSetInsert c L).length = L.length + 1
  | [], _ => rfl
  | d :: ds, h => by
    rw [codeSetInsert_cons_aux]
    by_cases h1 : c.val < d.val
    · rw [ite_pos_aux h1]
      all_goals rfl
    · rw [ite_neg_aux h1]
      by_cases h2 : c.val = d.val
      · have hcd : c ∈ d :: ds := by
          rw [heapCode_ext_aux h2]
          exact List.Mem.head _
        exact absurd hcd h
      · rw [ite_neg_aux h2]
        show (Pavings.codeSetInsert c ds).length + 1 = ds.length + 1 + 1
        rw [codeSetInsert_length_aux c ds (fun h' => h (List.Mem.tail _ h'))]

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

/-- A leaf of a paving is not internal, and is the root of the empty paving or a child of an internal node. -/
private theorem leaf_cases_aux {s : Pavings.Paving} {u : Numbers.HeapCode} (hu : u ∈ Pavings.pavingLeaves s) :
    u ∉ s.splits ∧
      ((s.splits = [] ∧ u = Numbers.rootCode) ∨ ∃ w ∈ s.splits, ∃ b : Bool, u = Numbers.childCode w b) := by
  obtain ⟨sp⟩ := s
  cases sp with
  | nil =>
    rw [pavingLeaves_nil_aux] at hu
    refine ⟨fun h => not_mem_nil_aux h, Or.inl ⟨rfl, ?_⟩⟩
    rcases mem_cons_iff_aux.mp hu with h | h
    · exact h
    · exact (not_mem_nil_aux h).elim
  | cons x xs =>
    obtain ⟨⟨w, hw, b, hb⟩, hn⟩ := (mem_pavingLeaves_cons_aux x xs u).mp hu
    exact ⟨hn, Or.inr ⟨w, hw, b, hb⟩⟩

/-- The internal nodes of a canonical paving are valid codes (`internalOk`: the root, or a code above `1`). -/
private theorem valid_of_canonical_aux {s : Pavings.Paving} (hs : s.Canonical) {c : Numbers.HeapCode}
    (hc : c ∈ s.splits) : 1 ≤ c.val := by
  have h' : (c.val == 1 || (decide (1 < c.val) &&
      Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) s.splits)) = true := hs.2 c hc
  cases h1 : (c.val == 1)
  · rw [h1] at h'
    have h2 : (decide (1 < c.val) && Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) s.splits) = true := h'
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact Nat.le_of_lt h2.1
  · have h3 : c.val = 1 := beq_iff_eq.mp h1
    omega

/-- `internalOk` only grows with the set it reads. -/
private theorem internalOk_mono_aux {A B : List Numbers.HeapCode} (hAB : ∀ x ∈ A, x ∈ B) {c : Numbers.HeapCode}
    (h : Pavings.internalOk A c = true) : Pavings.internalOk B c = true := by
  have h' : (c.val == 1 || (decide (1 < c.val) && Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) A)) = true := h
  show (c.val == 1 || (decide (1 < c.val) && Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) B)) = true
  cases h1 : (c.val == 1)
  · rw [h1] at h'
    have h2 : (decide (1 < c.val) && Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) A) = true := h'
    rw [Bool.and_eq_true] at h2
    have h3 : Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) B = true :=
      (memCodes_iff_aux _ _).mpr (hAB _ ((memCodes_iff_aux _ _).mp h2.2))
    show (decide (1 < c.val) && Pavings.memCodes (Numbers.HeapCode.mk (c.val / 2)) B) = true
    rw [Bool.and_eq_true]
    exact ⟨h2.1, h3⟩
  · rfl

/-- The leaves of a canonical paving are valid codes. -/
private theorem leaf_valid_aux {s : Pavings.Paving} (hs : s.Canonical) {u : Numbers.HeapCode}
    (hu : u ∈ Pavings.pavingLeaves s) : u.Valid := by
  rcases (leaf_cases_aux hu).2 with ⟨_, hroot⟩ | ⟨w, hw, b, hwb⟩
  · have h1 : u.val = 1 := congrArg Numbers.HeapCode.val hroot
    show 1 ≤ u.val
    omega
  · have hw1 := valid_of_canonical_aux hs hw
    have hh := childCode_half_aux w b
    rw [hwb]
    show 1 ≤ (Numbers.childCode w b).val
    omega

/-- **The split of a leaf keeps a paving canonical** (`codeSetInsert` keeps the set ascending, and the new node is the
root or a child of an internal node). -/
private theorem splitLeaf_canonical_aux {s : Pavings.Paving} (hs : s.Canonical) {u : Numbers.HeapCode}
    (hu : u ∈ Pavings.pavingLeaves s) : (splitLeaf s u).Canonical := by
  have hsub : ∀ x ∈ s.splits, x ∈ Pavings.codeSetInsert u s.splits :=
    fun x hx => (mem_codeSetInsert_aux u x s.splits).mpr (Or.inr hx)
  refine ⟨codeSetInsert_sorted_aux u s.splits hs.1, ?_⟩
  intro c hc
  rcases (mem_codeSetInsert_aux u c s.splits).mp hc with h | h
  · have hok : Pavings.internalOk (Pavings.codeSetInsert u s.splits) u = true := by
      rcases (leaf_cases_aux hu).2 with ⟨_, hroot⟩ | ⟨w, hw, b, hwb⟩
      · have hb : (u.val == 1) = true := beq_iff_eq.mpr (congrArg Numbers.HeapCode.val hroot)
        show (u.val == 1 || (decide (1 < u.val) &&
          Pavings.memCodes (Numbers.HeapCode.mk (u.val / 2)) (Pavings.codeSetInsert u s.splits))) = true
        rw [hb]
        all_goals rfl
      · have hw1 := valid_of_canonical_aux hs hw
        have hh := childCode_half_aux w b
        have hval : u.val / 2 = w.val := by
          rw [hwb]
          exact hh
        have hc1 : (u.val == 1) = false := by
          cases hb : (u.val == 1)
          · rfl
          · have h5 : u.val = 1 := beq_iff_eq.mp hb
            omega
        have hmem : Numbers.HeapCode.mk (u.val / 2) ∈ Pavings.codeSetInsert u s.splits := by
          have hw' : Numbers.HeapCode.mk (u.val / 2) = w := heapCode_ext_aux hval
          rw [hw']
          exact hsub w hw
        show (u.val == 1 || (decide (1 < u.val) &&
          Pavings.memCodes (Numbers.HeapCode.mk (u.val / 2)) (Pavings.codeSetInsert u s.splits))) = true
        rw [hc1, decide_eq_true (show 1 < u.val by omega), (memCodes_iff_aux _ _).mpr hmem]
        all_goals rfl
    rw [h]
    exact hok
  · exact internalOk_mono_aux hsub (hs.2 c h)

/-- A nonempty list of codes has a largest code. -/
private theorem exists_max_aux : ∀ (x : Numbers.HeapCode) (xs : List Numbers.HeapCode),
    ∃ m ∈ x :: xs, ∀ y ∈ x :: xs, y.val ≤ m.val
  | x, [] => ⟨x, List.Mem.head _, fun y hy => by
      rcases mem_cons_iff_aux.mp hy with h | h
      · subst h
        exact Nat.le_refl _
      · exact (not_mem_nil_aux h).elim⟩
  | x, z :: zs => by
    obtain ⟨m, hm, hmax⟩ := exists_max_aux z zs
    rcases Nat.lt_or_ge m.val x.val with h | h
    · refine ⟨x, List.Mem.head _, fun y hy => ?_⟩
      rcases mem_cons_iff_aux.mp hy with h' | h'
      · subst h'
        exact Nat.le_refl _
      · have h2 := hmax y h'
        omega
    · refine ⟨m, List.Mem.tail _ hm, fun y hy => ?_⟩
      rcases mem_cons_iff_aux.mp hy with h' | h'
      · subst h'
        exact h
      · exact hmax y h'

/-- **A canonical paving has a leaf**: the root alone, or the left child of its largest internal node. -/
private theorem exists_leaf_aux {s : Pavings.Paving} (hs : s.Canonical) : ∃ u, u ∈ Pavings.pavingLeaves s := by
  obtain ⟨sp⟩ := s
  cases sp with
  | nil =>
    refine ⟨Numbers.rootCode, ?_⟩
    rw [pavingLeaves_nil_aux]
    exact List.Mem.head _
  | cons x xs =>
    obtain ⟨m, hm, hmax⟩ := exists_max_aux x xs
    have hm1 : 1 ≤ m.val := valid_of_canonical_aux hs hm
    refine ⟨Numbers.childCode m false, (mem_pavingLeaves_cons_aux x xs _).mpr ⟨⟨m, hm, false, rfl⟩, fun h => ?_⟩⟩
    have h1 := hmax _ h
    have h2 := childCode_half_aux m false
    omega

/-- On a canonical paving, `maxLeaf` finds a leaf. -/
private theorem maxLeaf_exists_aux (ψ : Numbers.HeapCode → ℤ) {s : Pavings.Paving} (hs : s.Canonical) :
    ∃ u, maxLeaf ψ (Pavings.pavingLeaves s) = some u := by
  obtain ⟨v, hv⟩ := exists_leaf_aux hs
  cases hL : Pavings.pavingLeaves s with
  | nil =>
    rw [hL] at hv
    exact (not_mem_nil_aux hv).elim
  | cons l rest => exact ⟨maxLeafFrom ψ l rest, rfl⟩

/-! ### Helpers (private): the finite set of labels a canonical paving encodes -/

/-- The labels the internal nodes of a paving decode to, as a finite set. -/
private def encSet_aux (s : Pavings.Paving) : Finset Labels.Label :=
  (s.splits.map fun (c : Numbers.HeapCode) => Labels.dec c.val).toFinset

private theorem mem_encSet_aux {s : Pavings.Paving} (hs : s.Canonical) (l : Labels.Label) :
    l ∈ encSet_aux s ↔ Numbers.HeapCode.mk (Labels.enc l) ∈ s.splits := by
  unfold encSet_aux
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c, hc, hcl⟩
    have hv : c.Valid := valid_of_canonical_aux hs hc
    have hcl' : Labels.dec c.val = l := hcl
    rw [← hcl', ← code_eq_enc_dec_aux hv]
    exact hc
  · intro h
    exact ⟨_, h, Labels.dec_enc l⟩

/-- A canonical paving's internal nodes encode `encSet_aux`. -/
private theorem encSet_spec_aux {s : Pavings.Paving} (hs : s.Canonical) :
    ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ encSet_aux s, c = Numbers.HeapCode.mk (Labels.enc l) := by
  intro c
  constructor
  · intro hc
    have hv : c.Valid := valid_of_canonical_aux hs hc
    refine ⟨Labels.dec c.val, (mem_encSet_aux hs _).mpr ?_, code_eq_enc_dec_aux hv⟩
    rw [← code_eq_enc_dec_aux hv]
    exact hc
  · rintro ⟨l, hl, rfl⟩
    exact (mem_encSet_aux hs l).mp hl

/-- **The internal nodes of a canonical paving encode an ancestor-closed set** (Lem-Internal (i): each node is the
root or a child of a node of the set, so the set is closed under taking parents, hence under `truncate`). -/
private theorem ancClosed_of_canonical_aux {s : Pavings.Paving} (hs : s.Canonical) {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    ThresholdPaving.AncClosed (· ∈ S) := by
  have hpar : ∀ (b : Bool) (p : Labels.Label), (b :: p) ∈ S → p ∈ S := by
    intro b p hbp
    have hc : Numbers.HeapCode.mk (Labels.enc (b :: p)) ∈ s.splits := (hS _).mpr ⟨b :: p, hbp, rfl⟩
    have hok : ((Labels.enc (b :: p) == 1) || (decide (1 < Labels.enc (b :: p)) &&
        Pavings.memCodes (Numbers.HeapCode.mk (Labels.enc (b :: p) / 2)) s.splits)) = true := hs.2 _ hc
    have hge : 2 ≤ Labels.enc (b :: p) := by
      have h0 := Labels.enc_pos p
      have h1 : Labels.enc (b :: p) = 2 * Labels.enc p + Labels.bit b := rfl
      omega
    have h1 : (Labels.enc (b :: p) == 1) = false := by
      cases h : (Labels.enc (b :: p) == 1)
      · rfl
      · have h5 : Labels.enc (b :: p) = 1 := beq_iff_eq.mp h
        omega
    rw [h1] at hok
    have hok' : (decide (1 < Labels.enc (b :: p)) &&
        Pavings.memCodes (Numbers.HeapCode.mk (Labels.enc (b :: p) / 2)) s.splits) = true := hok
    rw [Bool.and_eq_true] at hok'
    have hmem := (memCodes_iff_aux _ _).mp hok'.2
    have hhalf : Labels.enc (b :: p) / 2 = Labels.enc p := (Labels.enc_parent b p).symm
    rw [hhalf] at hmem
    obtain ⟨l, hl, hle⟩ := (hS _).mp hmem
    have he : Labels.enc p = Labels.enc l := congrArg Numbers.HeapCode.val hle
    rw [Labels.enc_injective he]
    exact hl
  have hdrop : ∀ (n : ℕ) (u : Labels.Label), u ∈ S → u.drop n ∈ S := by
    intro n
    induction n with
    | zero =>
      intro u hu
      exact hu
    | succ n ih =>
      intro u hu
      cases u with
      | nil => exact hu
      | cons b p => exact ih p (hpar b p hu)
  intro k u hu
  exact hdrop (u.length - k) u hu

/-- A list of distinct codes has the length of the finite set of labels it encodes. -/
private theorem length_eq_card_nodup_aux {s : List Numbers.HeapCode} (hnd : s.Nodup) {F : Finset Labels.Label}
    (hsF : ∀ x : Numbers.HeapCode, x ∈ s ↔ ∃ l ∈ F, x = Numbers.HeapCode.mk (Labels.enc l)) :
    s.length = F.card := by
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
  exact length_eq_card_nodup_aux hne hsF

/-- **A canonical paving with `j` internal nodes has `j + 1` leaves** (Pavings' `pavingLeaves_enc`, its leaves
distinct by Labels' `leftRight_irrefl`; ThresholdPaving's `card_leavesOf`, Lem-Internal (ii)). -/
private theorem leaves_card_aux {s : Pavings.Paving} (hs : s.Canonical) {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    (Pavings.pavingLeaves s).length = (ThresholdPaving.leavesOf S).card ∧
      (ThresholdPaving.leavesOf S).card = s.splits.length + 1 := by
  obtain ⟨hmem, hpw⟩ := Pavings.pavingLeaves_enc hs hS
  have hne : (Pavings.pavingLeaves s).Pairwise fun (a b : Numbers.HeapCode) => a ≠ b :=
    pairwise_imp_aux
      (R := fun (x y : Numbers.HeapCode) => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val))
      (S := fun (a b : Numbers.HeapCode) => a ≠ b)
      (fun (a b : Numbers.HeapCode) (h : Labels.IsStrictLeftOf (Labels.dec a.val) (Labels.dec b.val)) (hab : a = b) => by
        rw [hab] at h
        exact Labels.leftRight_irrefl _ h) _ hpw
  refine ⟨length_eq_card_nodup_aux hne hmem, ?_⟩
  rw [ThresholdPaving.card_leavesOf (ancClosed_of_canonical_aux hs hS), length_eq_card_aux hs.1 hS]

/-- **The leaf `maxLeaf` finds is a leaf of largest priority of F** (Pavings' `pavingLeaves_enc`; PQThreshold's
`IsMaxLeaf`). -/
private theorem isMaxLeaf_aux {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) {s : Pavings.Paving}
    (hs : s.Canonical) {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) {u : Labels.Label}
    (hm : maxLeaf ψC (Pavings.pavingLeaves s) = some (Numbers.HeapCode.mk (Labels.enc u))) :
    PQThreshold.IsMaxLeaf ψF S u := by
  have hspec := ((maxLeaf_spec ψC _).2 _).mp hm
  have hL := (Pavings.pavingLeaves_enc hs hS).1
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨l, hl, hle⟩ := (hL _).mp hspec.1
    have he : Labels.enc u = Labels.enc l := congrArg Numbers.HeapCode.val hle
    rw [Labels.enc_injective he]
    exact hl
  · have hv' : Numbers.HeapCode.mk (Labels.enc v) ∈ Pavings.pavingLeaves s := (hL _).mpr ⟨v, hv, rfl⟩
    have h1 : ψC (Numbers.HeapCode.mk (Labels.enc v)) ≤ ψC (Numbers.HeapCode.mk (Labels.enc u)) := hspec.2.1 _ hv'
    rw [hψ, hψ] at h1
    exact h1

/-- **B3, C = F: the queue's step splits a leaf of largest priority** (PQThreshold's `IsMaxLeaf`): for a canonical
paving whose internal nodes encode the finite set `S`, and a priority `ψC` that is `ψF` on encodings, `maxLeaf` on the
paving's leaves finds the encoding of a leaf of `S` of largest `ψF`. -/
theorem maxLeaf_enc {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) {s : Pavings.Paving}
    (hs : s.Canonical) {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    ∃ u : Labels.Label, maxLeaf ψC (Pavings.pavingLeaves s) = some (Numbers.HeapCode.mk (Labels.enc u)) ∧
      PQThreshold.IsMaxLeaf ψF S u := by
  obtain ⟨w, hw⟩ := maxLeaf_exists_aux ψC hs
  have hwl : w ∈ Pavings.pavingLeaves s := (((maxLeaf_spec ψC _).2 w).mp hw).1
  obtain ⟨u, _, hu⟩ := ((Pavings.pavingLeaves_enc hs hS).1 w).mp hwl
  rw [hu] at hw
  exact ⟨u, hw, isMaxLeaf_aux hψ hs hS hw⟩

/-! ### Helpers (private): the splitting queue, step by step -/

/-- `splitQueueGo`'s step, unfolded (its second equation). -/
private theorem sqg_succ_aux (ψ : Numbers.HeapCode → ℤ) (go : Pavings.Paving → Numbers.HeapCode → Bool) (f : ℕ)
    (s : Pavings.Paving) :
    splitQueueGo ψ go (f + 1) s =
      match maxLeaf ψ (Pavings.pavingLeaves s) with
      | some u =>
          if go s u = true then
            ((splitQueueGo ψ go f (splitLeaf s u)).1, u :: (splitQueueGo ψ go f (splitLeaf s u)).2)
          else (s, [])
      | none => (s, []) := by
  first
  | rfl
  | (simp only [splitQueueGo]; done)
  | (rw [splitQueueGo]; rfl)
  | (unfold splitQueueGo; rfl)

/-- No leaf: the queue stops. -/
private theorem sqg_none_aux {ψ : Numbers.HeapCode → ℤ} {go : Pavings.Paving → Numbers.HeapCode → Bool} {f : ℕ}
    {s : Pavings.Paving} (h : maxLeaf ψ (Pavings.pavingLeaves s) = none) : splitQueueGo ψ go (f + 1) s = (s, []) := by
  rw [sqg_succ_aux, h]
  all_goals rfl

/-- A leaf `u`: the queue splits it when the loop test holds, else it stops. -/
private theorem sqg_some_aux {ψ : Numbers.HeapCode → ℤ} {go : Pavings.Paving → Numbers.HeapCode → Bool} {f : ℕ}
    {s : Pavings.Paving} {u : Numbers.HeapCode} (h : maxLeaf ψ (Pavings.pavingLeaves s) = some u) :
    splitQueueGo ψ go (f + 1) s =
      if go s u = true then
        ((splitQueueGo ψ go f (splitLeaf s u)).1, u :: (splitQueueGo ψ go f (splitLeaf s u)).2)
      else (s, []) := by
  rw [sqg_succ_aux, h]
  all_goals rfl

private theorem sqg_true_aux {ψ : Numbers.HeapCode → ℤ} {go : Pavings.Paving → Numbers.HeapCode → Bool} {f : ℕ}
    {s : Pavings.Paving} {u : Numbers.HeapCode} (h : maxLeaf ψ (Pavings.pavingLeaves s) = some u)
    (hg : go s u = true) :
    splitQueueGo ψ go (f + 1) s =
      ((splitQueueGo ψ go f (splitLeaf s u)).1, u :: (splitQueueGo ψ go f (splitLeaf s u)).2) := by
  rw [sqg_some_aux h, ite_pos_aux hg]

private theorem sqg_false_aux {ψ : Numbers.HeapCode → ℤ} {go : Pavings.Paving → Numbers.HeapCode → Bool} {f : ℕ}
    {s : Pavings.Paving} {u : Numbers.HeapCode} (h : maxLeaf ψ (Pavings.pavingLeaves s) = some u)
    (hg : ¬ go s u = true) : splitQueueGo ψ go (f + 1) s = (s, []) := by
  rw [sqg_some_aux h, ite_neg_aux hg]

/-- One more split at the end of a run: the leaf of largest priority of the last state, split (no leaf: no step). -/
private def snocStep_aux (ψ : Numbers.HeapCode → ℤ) (r : Pavings.Paving × List Numbers.HeapCode) :
    Pavings.Paving × List Numbers.HeapCode :=
  match maxLeaf ψ (Pavings.pavingLeaves r.1) with
  | some u => (splitLeaf r.1 u, r.2 ++ [u])
  | none => r

private theorem snocStep_some_aux {ψ : Numbers.HeapCode → ℤ} {r : Pavings.Paving × List Numbers.HeapCode}
    {u : Numbers.HeapCode} (h : maxLeaf ψ (Pavings.pavingLeaves r.1) = some u) :
    snocStep_aux ψ r = (splitLeaf r.1 u, r.2 ++ [u]) := by
  unfold snocStep_aux
  rw [h]
  all_goals rfl

private theorem snocStep_none_aux {ψ : Numbers.HeapCode → ℤ} {r : Pavings.Paving × List Numbers.HeapCode}
    (h : maxLeaf ψ (Pavings.pavingLeaves r.1) = none) : snocStep_aux ψ r = r := by
  unfold snocStep_aux
  rw [h]
  all_goals rfl

/-- **The run that always splits, one step longer, is one more split at its end.** -/
private theorem sqg_true_snoc_aux (ψ : Numbers.HeapCode → ℤ) : ∀ (k : ℕ) (s : Pavings.Paving),
    splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) (k + 1) s =
      snocStep_aux ψ (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k s)
  | 0, s => by
    cases hm : maxLeaf ψ (Pavings.pavingLeaves s) with
    | none =>
      rw [sqg_none_aux hm]
      exact (snocStep_none_aux (r := (s, [])) hm).symm
    | some u =>
      rw [sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) hm rfl]
      exact (snocStep_some_aux (r := (s, [])) hm).symm
  | k + 1, s => by
    cases hm : maxLeaf ψ (Pavings.pavingLeaves s) with
    | none =>
      rw [sqg_none_aux (f := k + 1) hm, sqg_none_aux (f := k) hm]
      exact (snocStep_none_aux (r := (s, [])) hm).symm
    | some u =>
      rw [sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) (f := k + 1) hm rfl,
        sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) (f := k) hm rfl,
        sqg_true_snoc_aux ψ k (splitLeaf s u)]
      cases hm2 : maxLeaf ψ (Pavings.pavingLeaves
          (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)).1) with
      | none =>
        rw [snocStep_none_aux
            (r := splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)) hm2,
          snocStep_none_aux
            (r := ((splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)).1,
              u :: (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)).2))
            hm2]
      | some w =>
        rw [snocStep_some_aux
            (r := splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)) hm2,
          snocStep_some_aux
            (r := ((splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)).1,
              u :: (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) k (splitLeaf s u)).2))
            hm2]
        all_goals rfl

/-- **Every run is a prefix of the run that always splits** (whatever the loop test): it is that run, stopped after its
own number of splits. -/
private theorem sqg_prefix_aux (ψ : Numbers.HeapCode → ℤ) (go : Pavings.Paving → Numbers.HeapCode → Bool) :
    ∀ (f : ℕ) (s : Pavings.Paving), splitQueueGo ψ go f s =
      splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) (splitQueueGo ψ go f s).2.length s
  | 0, s => rfl
  | f + 1, s => by
    cases hm : maxLeaf ψ (Pavings.pavingLeaves s) with
    | none =>
      rw [sqg_none_aux hm]
      all_goals rfl
    | some u =>
      by_cases hg : go s u = true
      · rw [sqg_true_aux hm hg]
        show _ = splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true)
          ((splitQueueGo ψ go f (splitLeaf s u)).2.length + 1) s
        rw [sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) hm rfl,
          ← sqg_prefix_aux ψ go f (splitLeaf s u)]
      · rw [sqg_false_aux hm hg]
        all_goals rfl

/-- **A run ends because its fuel is spent or its loop test fails at the leaf of largest priority.** -/
private theorem sqg_end_aux (ψ : Numbers.HeapCode → ℤ) (go : Pavings.Paving → Numbers.HeapCode → Bool) :
    ∀ (f : ℕ) (s : Pavings.Paving), (splitQueueGo ψ go f s).2.length = f ∨
      ∀ u : Numbers.HeapCode, maxLeaf ψ (Pavings.pavingLeaves (splitQueueGo ψ go f s).1) = some u →
        go (splitQueueGo ψ go f s).1 u = false
  | 0, _ => Or.inl rfl
  | f + 1, s => by
    cases hm : maxLeaf ψ (Pavings.pavingLeaves s) with
    | none =>
      rw [sqg_none_aux hm]
      refine Or.inr (fun w hw => ?_)
      have hw' : maxLeaf ψ (Pavings.pavingLeaves s) = some w := hw
      rw [hm] at hw'
      cases hw'
    | some u =>
      by_cases hg : go s u = true
      · rw [sqg_true_aux hm hg]
        rcases sqg_end_aux ψ go f (splitLeaf s u) with h | h
        · refine Or.inl ?_
          show (splitQueueGo ψ go f (splitLeaf s u)).2.length + 1 = f + 1
          omega
        · exact Or.inr h
      · rw [sqg_false_aux hm hg]
        refine Or.inr (fun w hw => ?_)
        have huw : u = w := by
          have hw' : maxLeaf ψ (Pavings.pavingLeaves s) = some w := hw
          rw [hm] at hw'
          first
          | exact Option.some.inj hw'
          | (cases hw'; rfl)
        rw [← huw]
        show go s u = false
        cases h : go s u
        · rfl
        · exact absurd h hg

/-- **Each split of a run passed the loop test** at the state of the run that always splits, after as many splits. -/
private theorem sqg_trace_aux (ψ : Numbers.HeapCode → ℤ) (go : Pavings.Paving → Numbers.HeapCode → Bool) :
    ∀ (f : ℕ) (s : Pavings.Paving) (j : ℕ), j < (splitQueueGo ψ go f s).2.length →
      ∃ u : Numbers.HeapCode,
        maxLeaf ψ (Pavings.pavingLeaves
          (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) j s).1) = some u ∧
        go (splitQueueGo ψ (fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) j s).1 u = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | f + 1, s, j, hj => by
    cases hm : maxLeaf ψ (Pavings.pavingLeaves s) with
    | none =>
      rw [sqg_none_aux hm] at hj
      exact absurd hj (Nat.not_lt_zero j)
    | some u =>
      by_cases hg : go s u = true
      · rw [sqg_true_aux hm hg] at hj
        have hj' : j < (splitQueueGo ψ go f (splitLeaf s u)).2.length + 1 := hj
        cases j with
        | zero => exact ⟨u, hm, hg⟩
        | succ i =>
          obtain ⟨w, hw1, hw2⟩ := sqg_trace_aux ψ go f (splitLeaf s u) i (by omega)
          refine ⟨w, ?_, ?_⟩
          · rw [sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) hm rfl]
            exact hw1
          · rw [sqg_true_aux (go := fun (_ : Pavings.Paving) (_ : Numbers.HeapCode) => true) hm rfl]
            exact hw2
      · rw [sqg_false_aux hm hg] at hj
        exact absurd hj (Nat.not_lt_zero j)

/-- `pqRun`, one step longer, is one more split at its end. -/
private theorem pqRun_succ_aux (ψ : Numbers.HeapCode → ℤ) (k : ℕ) : pqRun ψ (k + 1) = snocStep_aux ψ (pqRun ψ k) :=
  sqg_true_snoc_aux ψ k Pavings.rootPaving

/-- From a canonical state, the queue's next step splits the leaf `maxLeaf` finds. -/
private theorem pq_step_aux (ψ : Numbers.HeapCode → ℤ) (k : ℕ) (hc : (pqState ψ k).Canonical) :
    ∃ u : Numbers.HeapCode, maxLeaf ψ (Pavings.pavingLeaves (pqState ψ k)) = some u ∧
      pqState ψ (k + 1) = splitLeaf (pqState ψ k) u ∧ pqSplits ψ (k + 1) = pqSplits ψ k ++ [u] := by
  obtain ⟨u, hu⟩ := maxLeaf_exists_aux ψ hc
  have hrun : pqRun ψ (k + 1) = (splitLeaf (pqState ψ k) u, pqSplits ψ k ++ [u]) := by
    rw [pqRun_succ_aux]
    exact snocStep_some_aux (r := pqRun ψ k) hu
  exact ⟨u, hu, congrArg Prod.fst hrun, congrArg Prod.snd hrun⟩

/-! ### The splitting queue of a priority (Prop-PQThreshold (i)) -/

/-- **B2: the queue's states are canonical pavings, one split per step**: after `k` steps from the root, whatever the
priority, the state is a canonical paving whose internal nodes are exactly the split nodes, `k` of them, each split once
(a paving always has a leaf, so the fuel `k` is never cut short). -/
theorem pqState_canonical (ψ : Numbers.HeapCode → ℤ) (k : ℕ) :
    (pqState ψ k).Canonical ∧ (∀ c : Numbers.HeapCode, c ∈ (pqState ψ k).splits ↔ c ∈ pqSplits ψ k) ∧
      (pqSplits ψ k).length = k ∧ (pqState ψ k).splits.length = k := by
  induction k with
  | zero =>
    refine ⟨⟨List.Pairwise.nil, fun c hc => ?_⟩, fun c => Iff.rfl, rfl, rfl⟩
    exact (not_mem_nil_aux (show c ∈ ([] : List Numbers.HeapCode) from hc)).elim
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨u, hu, hs, hl⟩ := pq_step_aux ψ k h1
    have hul : u ∈ Pavings.pavingLeaves (pqState ψ k) := (((maxLeaf_spec ψ _).2 u).mp hu).1
    have hnot : u ∉ (pqState ψ k).splits := (leaf_cases_aux hul).1
    rw [hs, hl]
    refine ⟨splitLeaf_canonical_aux h1 hul, fun c => ?_, ?_, ?_⟩
    · show c ∈ Pavings.codeSetInsert u (pqState ψ k).splits ↔ c ∈ pqSplits ψ k ++ [u]
      rw [mem_codeSetInsert_aux, mem_append_iff_aux, h2, mem_cons_iff_aux]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr h
        · exact Or.inl h
        · exact (not_mem_nil_aux h).elim
    · rw [List.length_append, h3]
      all_goals rfl
    · show (Pavings.codeSetInsert u (pqState ψ k).splits).length = k + 1
      rw [codeSetInsert_length_aux u _ hnot, h4]

/-- The queue's state after `j` splits, read as the finite set of labels its internal nodes encode. -/
private def pqTheta_aux (ψ : Numbers.HeapCode → ℤ) (j : ℕ) : Finset Labels.Label := encSet_aux (pqState ψ j)

/-- The queue's `j`-th split node, read as a label. -/
private def pqX_aux (ψ : Numbers.HeapCode → ℤ) (j : ℕ) : Labels.Label :=
  Labels.dec ((pqSplits ψ (j + 1)).getD j Numbers.rootCode).val

/-- The `j`-th step of the queue, with its split node read back through `enc`. -/
private theorem pq_u_aux (ψ : Numbers.HeapCode → ℤ) (j : ℕ) :
    maxLeaf ψ (Pavings.pavingLeaves (pqState ψ j)) = some (Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j))) ∧
      pqState ψ (j + 1) = splitLeaf (pqState ψ j) (Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j))) ∧
      pqSplits ψ (j + 1) = pqSplits ψ j ++ [Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j))] ∧
      (pqSplits ψ (j + 1)).getD j Numbers.rootCode = Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j)) := by
  have hcan := pqState_canonical ψ j
  obtain ⟨u, hu, hs, hl⟩ := pq_step_aux ψ j hcan.1
  have hul : u ∈ Pavings.pavingLeaves (pqState ψ j) := (((maxLeaf_spec ψ _).2 u).mp hu).1
  have hv : u.Valid := leaf_valid_aux hcan.1 hul
  have hg : (pqSplits ψ (j + 1)).getD j Numbers.rootCode = u := by
    have h0 := getD_append_aux u Numbers.rootCode (pqSplits ψ j)
    rw [hcan.2.2.1] at h0
    rw [hl]
    exact h0
  have hx : Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j)) = u := by
    show Numbers.HeapCode.mk (Labels.enc (Labels.dec ((pqSplits ψ (j + 1)).getD j Numbers.rootCode).val)) = u
    rw [hg]
    exact (code_eq_enc_dec_aux hv).symm
  rw [hx]
  exact ⟨hu, hs, hl, hg⟩

/-- The queue of `ψC` is a run of the splitting queue of `ψF`, with the states and split nodes read back through `enc`. -/
private theorem pq_enc_aux {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) (k : ℕ) :
    PQThreshold.SplitRun ψF ∅ k (pqTheta_aux ψC) (pqX_aux ψC) ∧
      pqSplits ψC k = (List.range k).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (pqX_aux ψC j))) := by
  refine ⟨⟨?_, fun j _ => ?_⟩, ?_⟩
  · show ((([] : List Numbers.HeapCode).map fun (c : Numbers.HeapCode) => Labels.dec c.val).toFinset) = ∅
    first
    | rfl
    | (simp; done)
    | exact List.toFinset_nil
  · obtain ⟨hu, hs, _, _⟩ := pq_u_aux ψC j
    have hcan := (pqState_canonical ψC j).1
    have hcan1 := (pqState_canonical ψC (j + 1)).1
    refine ⟨isMaxLeaf_aux hψ hcan (encSet_spec_aux hcan) hu, ?_⟩
    show encSet_aux (pqState ψC (j + 1)) = insert (pqX_aux ψC j) (encSet_aux (pqState ψC j))
    apply Finset.ext
    intro l
    rw [mem_encSet_aux hcan1, Finset.mem_insert, mem_encSet_aux hcan, hs]
    show Numbers.HeapCode.mk (Labels.enc l) ∈
        Pavings.codeSetInsert (Numbers.HeapCode.mk (Labels.enc (pqX_aux ψC j))) (pqState ψC j).splits ↔ _
    rw [mem_codeSetInsert_aux]
    constructor
    · rintro (h | h)
      · have he : Labels.enc l = Labels.enc (pqX_aux ψC j) := congrArg Numbers.HeapCode.val h
        exact Or.inl (Labels.enc_injective he)
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]
        exact Or.inl rfl
      · exact Or.inr h
  · induction k with
    | zero =>
      first
      | rfl
      | (simp; done)
    | succ k ih =>
      obtain ⟨_, _, hl, _⟩ := pq_u_aux ψC k
      rw [hl, ih, range_map_succ_aux]

/-- **B3, C = F: the splitting queue is a run of PQThreshold's queue** (`SplitRun` from the root, `θ 0 = ∅`, every
state of it): for a priority `ψC` that is `ψF` on encodings, the `k` split nodes of `pqRun` are the encodings of the
split nodes `x 0, ..., x (k - 1)` of a run of `ψF`'s splitting queue, and the state's internal nodes encode its state
`θ k`. With F's `prop_pqThreshold_iii` (cited) it carries Prop-PQThreshold (iii)'s combinatorial half to C. -/
theorem pqRun_enc {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) (k : ℕ) :
    ∃ (θ : ℕ → Finset Labels.Label) (x : ℕ → Labels.Label), PQThreshold.SplitRun ψF ∅ k θ x ∧
      pqSplits ψC k = (List.range k).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (x j))) ∧
      ∀ c : Numbers.HeapCode,
        c ∈ (pqState ψC k).splits ↔ ∃ l ∈ θ k, c = Numbers.HeapCode.mk (Labels.enc l) := by
  obtain ⟨h1, h2⟩ := pq_enc_aux hψ k
  exact ⟨pqTheta_aux ψC, pqX_aux ψC, h1, h2, encSet_spec_aux (pqState_canonical ψC k).1⟩

/-- **B6: Prop-PQThreshold (i)** (F's `prop_pqThreshold_i`, on C). Let `ψ` be monotone (a child of a valid node has
priority at most its parent's), and run the queue from the root for `k = n + 1` splits, with `t = p_k` its threshold.
Then the split priorities do not increase, `{u : ψ(u) > t} ⊆ I(s_k) ⊆ {u : ψ(u) ≥ t}` (over valid codes, the nodes),
and `t` is the `k`-th largest value of `ψ` over all nodes, counted with multiplicity (PQThreshold's `IsKthLargest` of
`ψ` read on labels through `enc`). `I(s_k)` has `k` nodes by `pqState_canonical`. -/
theorem prop_pqThreshold_i {ψ : Numbers.HeapCode → ℤ}
    (hψ : ∀ (b : Bool) (u : Numbers.HeapCode), u.Valid → ψ (Numbers.childCode u b) ≤ ψ u) (n : ℕ) :
    (pqSplits ψ (n + 1)).Pairwise (fun (a b : Numbers.HeapCode) => ψ b ≤ ψ a) ∧
      (∀ v : Numbers.HeapCode, v.Valid → pqThreshold ψ n < ψ v → v ∈ (pqState ψ (n + 1)).splits) ∧
      (∀ v ∈ (pqState ψ (n + 1)).splits, pqThreshold ψ n ≤ ψ v) ∧
      PQThreshold.IsKthLargest (fun (l : Labels.Label) => ψ (Numbers.HeapCode.mk (Labels.enc l))) (n + 1)
        (pqThreshold ψ n) := by
  have hmono : PQThreshold.PrioMono (fun (l : Labels.Label) => ψ (Numbers.HeapCode.mk (Labels.enc l))) := by
    intro b u
    show ψ (Numbers.HeapCode.mk (Labels.enc (b :: u))) ≤ ψ (Numbers.HeapCode.mk (Labels.enc u))
    rw [← Numbers.childCode_enc u b]
    exact hψ b _ (Numbers.valid_enc u)
  obtain ⟨hrun, hlist⟩ :=
    pq_enc_aux (ψC := ψ) (ψF := fun (l : Labels.Label) => ψ (Numbers.HeapCode.mk (Labels.enc l))) (fun _ => rfl) (n + 1)
  obtain ⟨hord, hgt, hge, _, hkth⟩ := PQThreshold.prop_pqThreshold_i hmono hrun
  have hthr : pqThreshold ψ n = ψ (Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ n))) := by
    show ψ ((pqSplits ψ (n + 1)).getD n Numbers.rootCode) = _
    rw [(pq_u_aux ψ n).2.2.2]
  have hcan := (pqState_canonical ψ (n + 1)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlist]
    exact pairwise_map_range_aux (fun (a b : Numbers.HeapCode) => ψ b ≤ ψ a)
      (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ j))) (n + 1)
      (fun i j hij hjn => hord i j (Nat.le_of_lt hij) (by omega))
  · intro v hv hlt
    rw [hthr] at hlt
    have hv' := code_eq_enc_dec_aux hv
    have hlt' : ψ (Numbers.HeapCode.mk (Labels.enc (pqX_aux ψ n))) <
        ψ (Numbers.HeapCode.mk (Labels.enc (Labels.dec v.val))) := by
      rw [← hv']
      exact hlt
    have hmem : Labels.dec v.val ∈ pqTheta_aux ψ (n + 1) := hgt (Labels.dec v.val) hlt'
    rw [hv']
    exact (mem_encSet_aux hcan _).mp hmem
  · intro v hv
    rw [hthr]
    obtain ⟨l, hl, rfl⟩ := (encSet_spec_aux hcan v).mp hv
    exact hge l hl
  · rw [hthr]
    exact hkth

/-! ### Helpers (private): the count criterion and the loop test -/

/-- C = F for Dfn-SEB's count criterion on a valid table, against its read-back (Pavings' `pavingLeaves_enc`,
CountTables' `mass_enc`). -/
private theorem countCrit_gen_aux {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) {s : Pavings.Paving} (hs : s.Canonical)
    {S : Finset Labels.Label}
    (hS : ∀ x : Numbers.HeapCode, x ∈ s.splits ↔ ∃ l ∈ S, x = Numbers.HeapCode.mk (Labels.enc l)) :
    countCrit dD cap t s = true ↔ SEB.CountCrit dD cap c S := by
  have hL := (Pavings.pavingLeaves_enc hs hS).1
  constructor
  · intro h v hvS hvD
    have h' : ((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
        decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l)) = false := by
      have h2 : (!((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
          decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l))) = true := h
      cases ha : ((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
          decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l))
      · rfl
      · rw [ha] at h2
        exact absurd h2 (by decide)
    have hmem : Numbers.HeapCode.mk (Labels.enc v) ∈ Pavings.pavingLeaves s := (hL _).mpr ⟨v, hvS, rfl⟩
    rcases Nat.lt_or_ge cap (CountMap.mass c v) with hlt | hge
    · exfalso
      have hp : (decide (Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc v)) < dD) &&
          decide (cap < CountTables.mass t (Numbers.HeapCode.mk (Labels.enc v)))) = true := by
        rw [codeDepth_enc_aux, mass_readBack_aux hv hR, decide_eq_true hvD, decide_eq_true hlt]
        all_goals rfl
      have hany := any_true_of_mem_aux (fun (l : Numbers.HeapCode) =>
        decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l)) hp _ hmem
      rw [h'] at hany
      exact absurd hany (by decide)
    · exact hge
  · intro hC
    have hany : ((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
        decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l)) = false := by
      apply any_false_aux
      intro l hl
      obtain ⟨v, hvS, rfl⟩ := (hL l).mp hl
      show (decide (Numbers.codeDepth (Numbers.HeapCode.mk (Labels.enc v)) < dD) &&
        decide (cap < CountTables.mass t (Numbers.HeapCode.mk (Labels.enc v)))) = false
      rw [codeDepth_enc_aux, mass_readBack_aux hv hR]
      rcases Nat.lt_or_ge v.length dD with hd | hd
      · have hle : CountMap.mass c v ≤ cap := hC v hvS hd
        rw [decide_eq_true hd, decide_false_aux (show ¬ cap < CountMap.mass c v by omega)]
        all_goals rfl
      · rw [decide_false_aux (show ¬ v.length < dD by omega)]
        all_goals rfl
    show (!((Pavings.pavingLeaves s).any fun (l : Numbers.HeapCode) =>
      decide (Numbers.codeDepth l < dD) && decide (cap < CountTables.mass t l))) = true
    rw [hany]
    all_goals rfl

/-- The loop test, passed. -/
private theorem sebTest_true_aux {dD cap mbar : ℕ} {t : CountTables.CountTable} {s : Pavings.Paving}
    {u : Numbers.HeapCode} (h : sebTest dD cap mbar t s u = true) :
    (Pavings.pavingLeaves s).length < mbar ∧ (cap : ℤ) < psiD dD t u := by
  have h' : (decide ((Pavings.pavingLeaves s).length < mbar) && decide ((cap : ℤ) < psiD dD t u)) = true := h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
  exact h'

/-- The loop test, failed. -/
private theorem sebTest_false_aux {dD cap mbar : ℕ} {t : CountTables.CountTable} {s : Pavings.Paving}
    {u : Numbers.HeapCode} (h : sebTest dD cap mbar t s u = false) :
    ¬ ((Pavings.pavingLeaves s).length < mbar ∧ (cap : ℤ) < psiD dD t u) := by
  rintro ⟨h1, h2⟩
  have h3 : sebTest dD cap mbar t s u = true := by
    show (decide ((Pavings.pavingLeaves s).length < mbar) && decide ((cap : ℤ) < psiD dD t u)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    all_goals rfl
  rw [h] at h3
  exact absurd h3 (by decide)

/-- SEBTreeMC is the queue of `ψ_D` after its own number `K` of splits (the prefix property, `sqg_prefix_aux`). -/
private theorem seb_K_aux (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    ∃ K : ℕ, sebTerminal dD cap mbar t = pqState (psiD dD t) K ∧
      sebSplits dD cap mbar t = pqSplits (psiD dD t) K ∧ (sebSplits dD cap mbar t).length = K :=
  ⟨(sebSplits dD cap mbar t).length,
    congrArg Prod.fst (sqg_prefix_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving),
    congrArg Prod.snd (sqg_prefix_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving), rfl⟩

/-- The leaves of the queue's state after `j` splits: `j + 1` of them. -/
private theorem pq_leaves_aux (ψ : Numbers.HeapCode → ℤ) (j : ℕ) :
    (Pavings.pavingLeaves (pqState ψ j)).length = j + 1 := by
  have hcan := pqState_canonical ψ j
  obtain ⟨h1, h2⟩ := leaves_card_aux hcan.1 (encSet_spec_aux hcan.1)
  rw [h1, h2, hcan.2.2.2]

/-- Each split of SEBTreeMC passed its loop test, at the queue's state after as many splits. -/
private theorem seb_trace_aux (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    ∀ j < (sebSplits dD cap mbar t).length, ∃ u : Numbers.HeapCode,
      maxLeaf (psiD dD t) (Pavings.pavingLeaves (pqState (psiD dD t) j)) = some u ∧
        sebTest dD cap mbar t (pqState (psiD dD t) j) u = true :=
  fun j hj => sqg_trace_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving j hj

/-- With leaf cap `mbar ≥ 1`, SEBTreeMC makes fewer than `mbar` splits (each with fewer than `mbar` leaves). -/
private theorem seb_len_lt_aux (dD cap mbar : ℕ) (t : CountTables.CountTable) (hm : 0 < mbar) :
    (sebSplits dD cap mbar t).length < mbar := by
  rcases Nat.eq_zero_or_pos (sebSplits dD cap mbar t).length with h0 | hpos
  · omega
  · obtain ⟨u, _, hu⟩ := seb_trace_aux dD cap mbar t ((sebSplits dD cap mbar t).length - 1) (by omega)
    have h1 := (sebTest_true_aux hu).1
    have h2 := pq_leaves_aux (psiD dD t) ((sebSplits dD cap mbar t).length - 1)
    omega

/-! ### SEBTreeMC (Dfn-SEB, sec-seb) -/

/-- **B3, C = F: Dfn-SEB's count criterion**: on the count table of the labels `xs`, at a canonical paving whose
internal nodes encode the finite set `S`, `countCrit` decides F's `SEB.CountCrit` of CountMap's `countOf xs` at `S`. -/
theorem countCrit_enc (dD cap : ℕ) (xs : List Labels.Label) {s : Pavings.Paving} (hs : s.Canonical)
    {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    countCrit dD cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) s =
        true ↔
      SEB.CountCrit dD cap (CountMap.countOf xs) S :=
  countCrit_gen_aux (countOf_enc_valid_aux xs) (CountTables.countOf_enc xs) hs hS

/-- **B2: the terminal state is a canonical paving** whose internal nodes are exactly the path's split nodes, each split
once, on any table. -/
theorem sebRun_canonical (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    (sebTerminal dD cap mbar t).Canonical ∧
      (∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔ c ∈ sebSplits dD cap mbar t) ∧
      (sebTerminal dD cap mbar t).splits.length = (sebSplits dD cap mbar t).length := by
  obtain ⟨K, h1, h2, _⟩ := seb_K_aux dD cap mbar t
  obtain ⟨c1, c2, c3, c4⟩ := pqState_canonical (psiD dD t) K
  rw [h1, h2]
  exact ⟨c1, c2, c4.trans c3.symm⟩

/-- **B6: SEBTreeMC is the splitting queue of `ψ_D`** (sec-seb: "as long as a splittable leaf exists, a splittable leaf
of largest count is a leaf of largest `ψ_D`"; F's `isMaxLeaf_psiD_iff`): its run is the queue of `ψ_D` stopped after
its own number of splits, so its path `S₀, ..., S_T` is `pqState (psiD dD t) j`, `j ≤ T`, on any table. -/
theorem sebRun_eq_pqRun (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    sebRun dD cap mbar t = pqRun (psiD dD t) (sebSplits dD cap mbar t).length :=
  sqg_prefix_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving

/-- **B6: the run ends at its own stopping rule** (Dfn-SEB's stops; the fuel `mbar` never binds): at the terminal
state, Algorithm 1's loop test fails at the leaf of largest `ψ_D`, so the count criterion holds or the paving has
`mbar` leaves, on any table and leaf cap. -/
theorem sebTerminal_stop (dD cap mbar : ℕ) (t : CountTables.CountTable) {u : Numbers.HeapCode}
    (hu : maxLeaf (psiD dD t) (Pavings.pavingLeaves (sebTerminal dD cap mbar t)) = some u) :
    sebTest dD cap mbar t (sebTerminal dD cap mbar t) u = false := by
  rcases sqg_end_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving with h | h
  · rcases Nat.eq_zero_or_pos mbar with h0 | hpos
    · show (decide ((Pavings.pavingLeaves (sebTerminal dD cap mbar t)).length < mbar) &&
        decide ((cap : ℤ) < psiD dD t u)) = false
      rw [decide_false_aux (show ¬ (Pavings.pavingLeaves (sebTerminal dD cap mbar t)).length < mbar by omega)]
      all_goals rfl
    · have h2 := seb_len_lt_aux dD cap mbar t hpos
      have h3 : (sebSplits dD cap mbar t).length = mbar := h
      exfalso
      omega
  · exact h u hu

/-- SEBTreeMC on a valid table, against its read-back `c`: a run of F's `ψ_D` queue with its stops (Lem-SEB's
setting, SEB's and Consistency's model of Dfn-SEB). -/
private theorem seb_enc_gen_aux (dD cap mbar : ℕ) {t : CountTables.CountTable} (hv : t.Valid) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) :
    ∃ (θ : ℕ → Finset Labels.Label) (x : ℕ → Labels.Label),
      PQThreshold.SplitRun (SEB.psiD dD c) ∅ (sebSplits dD cap mbar t).length θ x ∧
      (∀ j < (sebSplits dD cap mbar t).length,
        ¬ SEB.CountCrit dD cap c (θ j) ∧ (ThresholdPaving.leavesOf (θ j)).card < mbar) ∧
      (SEB.CountCrit dD cap c (θ (sebSplits dD cap mbar t).length) ∨
        mbar ≤ (ThresholdPaving.leavesOf (θ (sebSplits dD cap mbar t).length)).card) ∧
      sebSplits dD cap mbar t =
        (List.range (sebSplits dD cap mbar t).length).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (x j))) ∧
      ∀ y : Numbers.HeapCode, y ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ θ (sebSplits dD cap mbar t).length, y = Numbers.HeapCode.mk (Labels.enc l) := by
  have hψ : ∀ l : Labels.Label, psiD dD t (Numbers.HeapCode.mk (Labels.enc l)) = SEB.psiD dD c l :=
    psiD_readBack_aux dD hv hR
  have htrace := seb_trace_aux dD cap mbar t
  have hend := sqg_end_aux (psiD dD t) (sebTest dD cap mbar t) mbar Pavings.rootPaving
  obtain ⟨K, h1, h2, h3⟩ := seb_K_aux dD cap mbar t
  have hend' : (sebSplits dD cap mbar t).length = mbar ∨ ∀ u : Numbers.HeapCode,
      maxLeaf (psiD dD t) (Pavings.pavingLeaves (sebTerminal dD cap mbar t)) = some u →
        sebTest dD cap mbar t (sebTerminal dD cap mbar t) u = false := hend
  rw [h3, h1] at hend'
  rw [h3] at htrace
  rw [h3, h2, h1]
  have hcanK := pqState_canonical (psiD dD t) K
  obtain ⟨hrun, hlist⟩ := pq_enc_aux (ψF := SEB.psiD dD c) hψ K
  refine ⟨pqTheta_aux (psiD dD t), pqX_aux (psiD dD t), hrun, ?_, ?_, hlist, encSet_spec_aux hcanK.1⟩
  · intro j hj
    obtain ⟨u, hu, htest⟩ := htrace j hj
    obtain ⟨hlen, hcap⟩ := sebTest_true_aux htest
    have hcanj := (pqState_canonical (psiD dD t) j).1
    have hSj := encSet_spec_aux hcanj
    obtain ⟨hc1, _⟩ := leaves_card_aux hcanj hSj
    refine ⟨fun hC => ?_, ?_⟩
    · have hul : u ∈ Pavings.pavingLeaves (pqState (psiD dD t) j) := (((maxLeaf_spec _ _).2 u).mp hu).1
      obtain ⟨l, hl, hlu⟩ := ((Pavings.pavingLeaves_enc hcanj hSj).1 u).mp hul
      rw [hlu, hψ] at hcap
      exact psiD_gt_cap_aux hC hl hcap
    · show (ThresholdPaving.leavesOf (encSet_aux (pqState (psiD dD t) j))).card < mbar
      rw [← hc1]
      exact hlen
  · obtain ⟨_, hc2⟩ := leaves_card_aux hcanK.1 (encSet_spec_aux hcanK.1)
    have hleavesK : (ThresholdPaving.leavesOf (pqTheta_aux (psiD dD t) K)).card = K + 1 := by
      show (ThresholdPaving.leavesOf (encSet_aux (pqState (psiD dD t) K))).card = K + 1
      rw [hc2, hcanK.2.2.2]
    rcases Nat.lt_or_ge (K + 1) mbar with hlt | hge
    · refine Or.inl ?_
      rcases hend' with hK | hstop
      · exfalso
        omega
      · obtain ⟨u, hu⟩ := maxLeaf_exists_aux (psiD dD t) hcanK.1
        have hnot := sebTest_false_aux (hstop u hu)
        have hlenK := pq_leaves_aux (psiD dD t) K
        have hcapu : ¬ ((cap : ℤ) < psiD dD t u) := fun hc => hnot ⟨by omega, hc⟩
        intro v hvS hvD
        have hvl : Numbers.HeapCode.mk (Labels.enc v) ∈ Pavings.pavingLeaves (pqState (psiD dD t) K) :=
          ((Pavings.pavingLeaves_enc hcanK.1 (encSet_spec_aux hcanK.1)).1 _).mpr ⟨v, hvS, rfl⟩
        have hle : psiD dD t (Numbers.HeapCode.mk (Labels.enc v)) ≤ psiD dD t u :=
          (((maxLeaf_spec _ _).2 u).mp hu).2.1 _ hvl
        rw [hψ, seb_psiD_of_lt_aux hvD] at hle
        omega
    · refine Or.inr ?_
      rw [hleavesK]
      exact hge

/-- **B3, C = F: SEBTreeMC's run is F's `ψ_D` queue** (SEB's and Consistency's model of Dfn-SEB): on the count table
`t` of the labels `xs`, with `k` the number of splits of `sebRun`, there is a run `θ, x` of PQThreshold's `SplitRun`
for F's `SEB.psiD` from the root that splits while the count criterion fails and the paving has fewer than `mbar` leaves
and stops when the count criterion holds or the paving has `mbar` leaves, whose split nodes encode to `sebSplits` and
whose last state `θ k` the terminal state's internal nodes encode. -/
theorem sebRun_enc (dD cap mbar : ℕ) (xs : List Labels.Label) {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) :
    ∃ (θ : ℕ → Finset Labels.Label) (x : ℕ → Labels.Label),
      PQThreshold.SplitRun (SEB.psiD dD (CountMap.countOf xs)) ∅ (sebSplits dD cap mbar t).length θ x ∧
      (∀ j < (sebSplits dD cap mbar t).length,
        ¬ SEB.CountCrit dD cap (CountMap.countOf xs) (θ j) ∧ (ThresholdPaving.leavesOf (θ j)).card < mbar) ∧
      (SEB.CountCrit dD cap (CountMap.countOf xs) (θ (sebSplits dD cap mbar t).length) ∨
        mbar ≤ (ThresholdPaving.leavesOf (θ (sebSplits dD cap mbar t).length)).card) ∧
      sebSplits dD cap mbar t =
        (List.range (sebSplits dD cap mbar t).length).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (x j))) ∧
      ∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ θ (sebSplits dD cap mbar t).length, c = Numbers.HeapCode.mk (Labels.enc l) := by
  subst ht
  exact seb_enc_gen_aux dD cap mbar (countOf_enc_valid_aux xs) (CountTables.countOf_enc xs)

/-- **B3, C = F: the terminal state is a terminal state of F's SEBTreeMC** (Consistency's `SEBTerminal`, the object of
Thm-Consistency's `hT`): on the count table `t` of the labels `xs`, the internal nodes of `sebTerminal` encode a set
`S` with `SEBTerminal dD cap mbar (countOf xs) S`, any leaf cap. -/
theorem sebTerminal_enc (dD cap mbar : ℕ) (xs : List Labels.Label) {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) :
    ∃ S : Finset Labels.Label, Consistency.SEBTerminal dD cap mbar (CountMap.countOf xs) S ∧
      ∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l) := by
  obtain ⟨θ, x, hrun, hgo, hstop, _, hterm⟩ := sebRun_enc dD cap mbar xs ht
  exact ⟨θ (sebSplits dD cap mbar t).length, ⟨(sebSplits dD cap mbar t).length, θ, x, hrun, hgo, hstop, rfl⟩, hterm⟩

/-! ### Helpers (private): Thresholds' `s*_D` on a valid depth-`D` table, against its read-back -/

/-- C = F for the internal nodes of `thresholdPaving`, on any valid depth-`dD` table (Thresholds' `countAt_nodeCounts`,
`mem_thresholdInternal` and `nodeCounts_canonical`; ThresholdPaving's `mem_internalSet_iff`). -/
private theorem thresholdPaving_enc_gen_aux {dD : ℕ} (cap : ℕ) {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {c : CountMap.CountMap}
    (hR : ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c) (y : Numbers.HeapCode) :
    y ∈ (Thresholds.thresholdPaving dD cap t).splits ↔
      ∃ l ∈ ThresholdPaving.internalSet cap c dD, y = Numbers.HeapCode.mk (Labels.enc l) := by
  have hc : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  have hy : y ∈ (Thresholds.thresholdPaving dD cap t).splits ↔
      cap < CountTables.mass t y ∧ Numbers.codeDepth y < dD := by
    rw [← Thresholds.countAt_nodeCounts hv hd y]
    exact Thresholds.mem_thresholdInternal (dD := dD) (cap := cap) (Thresholds.nodeCounts_canonical dD t) y
  rw [hy]
  constructor
  · rintro ⟨hlt, hdep⟩
    have hyv : y.Valid := valid_of_mass_ne_zero_aux hv (show CountTables.mass t y ≠ 0 by omega)
    have hy' := code_eq_enc_dec_aux hyv
    refine ⟨Labels.dec y.val, ?_, hy'⟩
    rw [ThresholdPaving.mem_internalSet_iff hc]
    refine ⟨?_, ?_⟩
    · show cap < CountMap.mass c (Labels.dec y.val)
      rw [← mass_readBack_aux hv hR, ← hy']
      exact hlt
    · show (Labels.dec y.val).length < dD
      rw [← codeDepth_dec_aux hyv]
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

/-! ### Lem-SEB: SEBTreeMC reaches the threshold paving `s*_D` -/

/-- **B6: Lem-SEB, without (G)** (F's `lem_seb_noG`, on C against Thresholds' `s*_D`). On a table of valid codes of
depth `dD`, with leaf cap `mbar ≥ 1`, whatever the tie-breaking: the run stops by its count criterion exactly when
`mbar > |S_{cap,D}|` (the internal nodes of `thresholdPaving`), and its terminal state is then `s*_D`; if
`mbar ≤ |S_{cap,D}|`, the leaf cap stops it after `mbar - 1` splits, its internal nodes strictly inside `S_{cap,D}`. In
every case it makes fewer than `mbar` and at most `|S_{cap,D}|` splits. -/
theorem lem_seb {dD cap mbar : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hmbar : 0 < mbar) :
    (countCrit dD cap t (sebTerminal dD cap mbar t) = true ↔
        (Thresholds.thresholdPaving dD cap t).splits.length < mbar) ∧
      (countCrit dD cap t (sebTerminal dD cap mbar t) = true →
        sebTerminal dD cap mbar t = Thresholds.thresholdPaving dD cap t) ∧
      (mbar ≤ (Thresholds.thresholdPaving dD cap t).splits.length →
        (sebSplits dD cap mbar t).length + 1 = mbar ∧
          (∀ c ∈ (sebTerminal dD cap mbar t).splits, c ∈ (Thresholds.thresholdPaving dD cap t).splits) ∧
          (sebTerminal dD cap mbar t).splits.length < (Thresholds.thresholdPaving dD cap t).splits.length) ∧
      (sebSplits dD cap mbar t).length < mbar ∧
      (sebSplits dD cap mbar t).length ≤ (Thresholds.thresholdPaving dD cap t).splits.length := by
  obtain ⟨c, hR⟩ : ∃ c : CountMap.CountMap, ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c := ⟨_, rfl⟩
  have hAt : CountMap.AtDepth dD c := atDepth_of_readBack_aux hv hd hR
  obtain ⟨θ, x, hrun, hgo, hstop, _, hterm⟩ := seb_enc_gen_aux dD cap mbar hv hR
  obtain ⟨F1, F2, F3, F4⟩ := SEB.lem_seb_noG hAt hmbar hrun hgo hstop
  have hsub : θ (sebSplits dD cap mbar t).length ⊆ ThresholdPaving.internalSet cap c dD :=
    (SEB.sebRun_inv (cap := cap) hAt hrun (fun j hj => (hgo j hj).1) _ (Nat.le_refl _)).2.1
  have hcan := sebRun_canonical dD cap mbar t
  have hthr := thresholdPaving_enc_gen_aux cap hv hd hR
  have hTcan := Thresholds.thresholdPaving_canonical cap hv hd
  have hTlen : (Thresholds.thresholdPaving dD cap t).splits.length = (ThresholdPaving.internalSet cap c dD).card :=
    length_eq_card_aux hTcan.1 hthr
  have hcc : countCrit dD cap t (sebTerminal dD cap mbar t) = true ↔
      SEB.CountCrit dD cap c (θ (sebSplits dD cap mbar t).length) :=
    countCrit_gen_aux hv hR hcan.1 hterm
  refine ⟨?_, ?_, ?_, seb_len_lt_aux dD cap mbar t hmbar, ?_⟩
  · rw [hcc, F1, hTlen]
  · intro h
    have hθ := F2 (hcc.mp h)
    refine (Pavings.paving_eq_iff hcan.1 hTcan).mpr (fun y => ?_)
    rw [hterm y, hthr y, hθ]
  · intro hm
    rw [hTlen] at hm
    obtain ⟨G1, _⟩ := F3 hm
    refine ⟨G1, fun y hy => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := (hterm y).mp hy
      exact (hthr _).mpr ⟨l, hsub hl, rfl⟩
    · rw [hcan.2.2, hTlen]
      omega
  · rw [hTlen]
    exact F4

/-- **B6: Lem-SEB, "in particular"** (F's `lem_seb_noG_bound`, on C; the leaf cap does not bind). On a table of valid
codes of depth `dD`, with `mbar > D ⌊n / (cap + 1)⌋` (`n` the table's `total`; Lem-Threshold (i)), the run stops by its
count criterion and its terminal state is `s*_D`: Thresholds' `thresholdPaving`, its leaves Thresholds' `sStar`. -/
theorem lem_seb_bound {dD cap mbar : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hm : dD * (CountTables.total t / (cap + 1)) < mbar) :
    countCrit dD cap t (sebTerminal dD cap mbar t) = true ∧
      sebTerminal dD cap mbar t = Thresholds.thresholdPaving dD cap t ∧
      Thresholds.leavesOf (sebTerminal dD cap mbar t).splits = Thresholds.sStar dD cap t := by
  obtain ⟨c, hR⟩ : ∃ c : CountMap.CountMap, ((CountTables.countTable t).map fun (e : Numbers.HeapCode × ℕ) =>
      Finsupp.single (Labels.dec e.1.val) e.2).sum = c := ⟨_, rfl⟩
  have hthr := thresholdPaving_enc_gen_aux cap hv hd hR
  have hTlen : (Thresholds.thresholdPaving dD cap t).splits.length = (ThresholdPaving.internalSet cap c dD).card :=
    length_eq_card_aux (Thresholds.thresholdPaving_canonical cap hv hd).1 hthr
  have htot : CountTables.total t = CountMap.total c := by
    rw [← hR]
    exact CountTables.total_enc t
  have hcard : (ThresholdPaving.internalSet cap c dD).card ≤ dD * (CountMap.total c / (cap + 1)) :=
    ThresholdPaving.card_internalSet_le cap c dD
  rw [htot] at hm
  have hlt : (Thresholds.thresholdPaving dD cap t).splits.length < mbar := by
    rw [hTlen]
    exact Nat.lt_of_le_of_lt hcard hm
  have hmbar : 0 < mbar := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  obtain ⟨L1, L2, _, _, _⟩ := lem_seb (cap := cap) hv hd hmbar
  have hcc : countCrit dD cap t (sebTerminal dD cap mbar t) = true := L1.mpr hlt
  have heq : sebTerminal dD cap mbar t = Thresholds.thresholdPaving dD cap t := L2 hcc
  refine ⟨hcc, heq, ?_⟩
  rw [heq]
  all_goals rfl

/-- **B6: Lem-SEB, under (G) at `D`** (F's `lem_seb_noG_threshold_bound`, on C): on a canonical table of valid codes of
depth `dD` that satisfies (G), with `mbar > D ⌊n / (cap + 1)⌋`, the terminal state is the threshold paving `s*`: its
internal nodes are exactly the nodes holding more than `cap` points. -/
theorem lem_seb_condG {dD cap mbar : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : Thresholds.condG cap t = true)
    (hm : dD * (CountTables.total t / (cap + 1)) < mbar) (u : Numbers.HeapCode) :
    u ∈ (sebTerminal dD cap mbar t).splits ↔ cap < CountTables.mass t u := by
  obtain ⟨_, heq, _⟩ := lem_seb_bound (cap := cap) hv hd hm
  rw [heq]
  exact Thresholds.thresholdPaving_condG hc hv hd hG u

/-- **B3, C = F: Lem-SEB on F's threshold paving** (F's `lem_seb_noG_bound` and ThresholdPaving's `leafSet`): on the
count table `t` of a sample's depth-`dD` labels `xs`, with `mbar > D ⌊n / (cap + 1)⌋` (`n` the sample's size, CountMap's
`total`), the terminal state's internal nodes encode ThresholdPaving's `internalSet cap (countOf xs) dD`
(`S_{cap,D}`), and its leaves encode ThresholdPaving's `leafSet dD cap (countOf xs)`. -/
theorem sebTerminal_enc_threshold (dD cap mbar : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD)
    {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))
    (hm : dD * (CountMap.total (CountMap.countOf xs) / (cap + 1)) < mbar) :
    (∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ ThresholdPaving.internalSet cap (CountMap.countOf xs) dD, c = Numbers.HeapCode.mk (Labels.enc l)) ∧
      ∀ c : Numbers.HeapCode, c ∈ Thresholds.leavesOf (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ ThresholdPaving.leafSet dD cap (CountMap.countOf xs), c = Numbers.HeapCode.mk (Labels.enc l) := by
  subst ht
  have htot : CountTables.total
      (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) =
        CountMap.total (CountMap.countOf xs) := by
    rw [CountTables.total_enc, CountTables.countOf_enc]
  obtain ⟨_, heq, hleaves⟩ := lem_seb_bound (cap := cap) (mbar := mbar) (countOf_enc_valid_aux xs)
    (countOf_enc_depth_aux hxs) (by rw [htot]; exact hm)
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [heq]
    exact Thresholds.thresholdPaving_enc dD cap xs hxs y
  · rw [hleaves]
    exact Thresholds.sStar_enc dD cap xs hxs y

end ProveDog.DecisionTheory.L1MDE.SEBQueue

#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.psiD_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.psiD_mono
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.maxLeaf_spec
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.maxLeaf_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.pqState_canonical
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.pqRun_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.prop_pqThreshold_i
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.countCrit_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebRun_canonical
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebRun_eq_pqRun
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebTerminal_stop
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebRun_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebTerminal_enc
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.lem_seb
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.lem_seb_bound
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.lem_seb_condG
#print axioms ProveDog.DecisionTheory.L1MDE.SEBQueue.sebTerminal_enc_threshold
