/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.PropBlock
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Raise, the code's raising is the modelled raising: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Raise. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`clamp`, `deeper`, `raiseAt`, `midLoop`, `decreaseDepth`, `StrictSorted`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Raise`, which
this module never imports. It imports the Defs layers of Raise, MergeWalk and Labels; the proof modules of MergeWalk,
PropBlock and Labels, for their frozen theorems (MergeWalk's `raise_props`, `raiseD_props`, `raiseD_anc` and
`raiseD_not_nested`; PropBlock's `strictLeft_of_ancOrSelf`, `exists_turn_below_join`, `turns_differ` and
`strictLeft_iff_left_join`; Labels' `truncate_of_le`, `truncate_length`, `leftRight_total_on_antichain`,
`leftRight_asymm`, `leftRight_irrefl`, `ancOrSelf_refl`, `ancOrSelf_iff`, `eq_of_ancOrSelf_of_length_le`,
`ancOrSelf_between`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `ancOrSelf_iff_suffix`, `join_ancOrSelf_left`,
`join_ancOrSelf_right`, `join_greatest`, `strictLeft_not_nested` and `ancOrSelf_comparable`), cited, never re-proved;
and exactly the Statements' three Mathlib files (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/Raise.lean` (namespace
`IasCert.L1MDE.Raise`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.MergeWalk` and `IasCert.L1MDE.PropBlock` read as
the release's `ProveDog.RegularPaving.Labels`, `ProveDog.DecisionTheory.L1MDE.MergeWalk` and
`ProveDog.RegularPaving.PropBlock`. The `open` line is the Statements' own: PropBlock's namespace is not opened, and its
four theorems are cited by their full names. Every hypothesis is the statement's own. Where a proof differs from the
source's:
- The definitions moved to the Defs layer; the source's `#print axioms` lines (eight, inside the namespace) become one
  per theorem after `end`.
- Private helpers (prefix `raise_`, suffix `_aux`): `raise_ite_pos_aux`, `raise_ite_neg_aux`, `raise_dite_pos_aux` and
  `raise_dite_neg_aux` (by cases on the decision, as SEBQueue's `ite_pos_aux`), for core's `if_pos`, `if_neg`, `dif_pos`
  and `dif_neg`; `raise_mem_cons_aux`, `raise_mem_head_aux` and `raise_mem_singleton_aux` (as MergeWalk's), for the
  source's `simp only [Set.mem_setOf_eq, List.mem_singleton]` and `by simp` in `raise_singleton`;
  `raise_truncate_zero_aux` (MergeWalk's `merge_truncate_zero_aux`), for the source's closing `simp [truncate]` in
  `raise_singleton`; `raise_getD_cons_zero_aux` and `raise_getD_cons_succ_aux` (`rfl`, else `simp`), with the
  induction helpers `raise_getD_eq_aux`, `raise_getD_mem_aux` and `raise_exists_index_aux`, the direct proofs of
  `getD_eq`, `getD_mem` and `exists_index`; `raise_range'_snoc_aux`, `raise_range_eq_aux` (`List.range k` is
  `List.range' 0 k`, from core's `List.range_succ`) and `raise_map_range'_aux`, the direct proofs of `decreaseDepth_eq`
  and `decreaseDepth_eq_raiseD`.
- Tactics outside the imports are replaced: `by_contra` and `push_neg` (`join_length_lt_left`, `alone_truncate_iff`,
  `raise_singleton`, `getD_injective`) by case splits on `Nat.lt_or_ge` / `Nat.eq_zero_or_pos`; `split_ifs`
  (`clamp_truncate`, `deeper_truncate`) by `by_cases` with the `if` helpers; `simp only [List.length_cons] at h1'`
  (`lem_raise`) by a type ascription; `congr 1` with `funext` (`lem_raise`) by a `funext` term rewritten in; `congr 1`
  with `omega` (`raiseAt_eq_raiseD`, the middle subtree) by a `have` proved by `omega` and rewritten in.
- Order lemmas on `ℕ` become `omega` or `Nat.` forms: `le_antisymm` (`raiseD_eq_of_max`, `raiseD_zero`), `le_max_left`
  (`raiseD_eq_of_max`), `min_eq_left` (`clamp_truncate`, `deeper_truncate`) and `le_trans`, `le_max_left`,
  `le_max_right`, `le_total`, `max_eq_left`, `max_eq_right` (`raiseAt_eq_raiseD`) by `omega` after `Nat.lt_or_ge`;
  `le_of_lt` (`alone_truncate_iff`) by `show _ ≤ _ by omega`; `lt_trichotomy` (`nonNested_of_sorted`) and
  `Nat.lt_or_gt_of_ne` (`getD_injective`, `raiseAt_eq_raiseD`) by two `Nat.lt_or_ge` splits; `le_rfl`
  (`join_le_left_neighbour`, `join_le_right_neighbour`) by `Nat.le_refl`.
- `left_right_join` reads the suffixes through Labels' `ancOrSelf_iff_suffix`, in place of the source's
  `suffix_iff_truncate` and `List.IsSuffix.length_le`; `strictLeft_of_desc` proves `u ≠ v` by `rw ... at` in place of a
  `rw` inside a term.
- Where the source left a `by omega` argument for unification to type, it is given its type: `alone_truncate_iff`
  (`show k ≤ e.length`), `raiseAt_eq_raiseD` (`show 0 < k`, `show k < i`). In `raiseAt_eq_raiseD` the local `finish`
  is named `hfin` and its `apply` is a `refine`.
- `first` keeps alternatives, each closing its goal on its own (the source's step first wherever it is kept), in:
  `left_right_join` (the anonymous pair by definitional unfolding, against `rw` of `List.length` by `rfl` equations);
  `raiseD_eq_of_max` (`omega` on `max`, against `Nat.le_max_left`, `Nat.le_max_right`, and `Nat.le_antisymm` with
  `Nat.max_le`; the dependent `if` by `dif_pos`, the helper, `rw` or `simp only`); `raiseD_zero` (`omega` against
  `Nat.le_antisymm`; the dependent `if`s by `dif_pos` / `dif_neg`, the helpers, `rw` or `simp only`);
  `clamp_truncate` and `deeper_truncate` (the `if` helpers against `simp [h]`); `midLoop_eq` (`simp`, against `rfl`
  and a `show` with `List.reverse_cons`, `List.append_assoc`, `List.singleton_append`); `decreaseDepth_eq` (the
  source's `List.range_eq_range'`, `List.range'_succ`, `List.range'_concat`, `if_neg` and `simp`, against the range
  helpers with `List.range_succ`, `List.map_append`, `List.reverse_cons`, `List.reverse_append`,
  `List.reverse_reverse` and `rfl`, its `if` by the helper, then `if_neg`); `getD_eq` (`simp [hi]` against its
  helper); `getD_mem` (`List.getElem_mem` against its helper); `exists_index` (`List.getElem_of_mem` against its
  helper); `raiseAt_eq_raiseD` (`if_pos` / `if_neg` against the `if` helpers, three times);
  `decreaseDepth_eq_raiseD` (`List.ext_getElem`, `simp`, `List.getElem_map`, `List.getElem_range`, against the range
  helpers); `lem_raise` (`rfl` against the `if` helper); and the helpers `raise_truncate_zero_aux` (`simp` against
  `truncate_length`), `raise_getD_cons_zero_aux` and `raise_getD_cons_succ_aux` (`rfl` against `simp`),
  `raise_getD_eq_aux` (`rfl` against `simp`, twice), `raise_range'_snoc_aux` (`rfl` and a `show`, against
  `List.range'_concat` and `simp`), `raise_range_eq_aux` (`rfl` and `List.range_succ`, against `simp` and
  `List.range_eq_range'`) and `raise_map_range'_aux` (`rfl` and a `show`, against `simp` and `List.range'_succ`).
- `join_swap`, `join_length_lt_right`, `join_length_le_of_between`, `join_length_le_of_between'`,
  `eq_of_ancOrSelf_same_length`, `ancOrSelf_truncate_iff`, `getD_memS`, `lem_raise_props` and the rest of the proofs
  above are the source's, unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Raise

open ProveDog.RegularPaving.Labels ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### Helpers (private to this proof module) -/

/-- An `if` whose condition holds (replaces core's `if_pos`, by cases on the decision). -/
private theorem raise_ite_pos_aux {α : Type} {c : Prop} {h : Decidable c} (hc : c) (a b : α) :
    @ite α c h a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

/-- An `if` whose condition fails (replaces core's `if_neg`, by cases on the decision). -/
private theorem raise_ite_neg_aux {α : Type} {c : Prop} {h : Decidable c} (hc : ¬ c) (a b : α) :
    @ite α c h a b = b := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

/-- A dependent `if` whose condition holds (replaces core's `dif_pos`, by cases on the decision). -/
private theorem raise_dite_pos_aux {α : Type} {c : Prop} {h : Decidable c} (hc : c) (a : c → α) (b : ¬ c → α) :
    @dite α c h a b = a hc := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

/-- A dependent `if` whose condition fails (replaces core's `dif_neg`, by cases on the decision). -/
private theorem raise_dite_neg_aux {α : Type} {c : Prop} {h : Decidable c} (hc : ¬ c) (a : c → α) (b : ¬ c → α) :
    @dite α c h a b = b hc := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

/-- Membership in a cons (core's `List.mem_cons`, re-proved as in MergeWalk). -/
private theorem raise_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem raise_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem raise_mem_singleton_aux {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  rcases raise_mem_cons_aux h with h1 | h1
  · exact h1
  · cases h1

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step). -/
private theorem raise_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-- The entry at index `0` of `a :: l` is `a`. -/
private theorem raise_getD_cons_zero_aux (a : Label) (l : List Label) : (a :: l).getD 0 [] = a := by
  first
  | rfl
  | (simp; done)

/-- The entry at index `i + 1` of `a :: l` is the entry at index `i` of `l`. -/
private theorem raise_getD_cons_succ_aux (a : Label) (l : List Label) (i : ℕ) :
    (a :: l).getD (i + 1) [] = l.getD i [] := by
  first
  | rfl
  | (simp; done)

/-- Below the length, `ts.getD i []` is the entry `ts[i]` (the direct proof of `getD_eq`). -/
private theorem raise_getD_eq_aux : ∀ (ts : List Label) (i : ℕ) (hi : i < ts.length), ts.getD i [] = ts[i]
  | [], i, hi => by
    exfalso
    have h' : i < 0 := hi
    omega
  | a :: l, 0, _ => by
    rw [raise_getD_cons_zero_aux]
    all_goals first | rfl | (simp; done)
  | a :: l, i + 1, hi => by
    have ih := raise_getD_eq_aux l i (by
      have h' : i + 1 < l.length + 1 := hi
      omega)
    rw [raise_getD_cons_succ_aux, ih]
    all_goals first | rfl | (simp; done)

/-- Below the length, `ts.getD i []` is a member of `ts` (the direct proof of `getD_mem`). -/
private theorem raise_getD_mem_aux : ∀ (ts : List Label) (i : ℕ), i < ts.length → ts.getD i [] ∈ ts
  | [], i, hi => by
    exfalso
    have h' : i < 0 := hi
    omega
  | a :: l, 0, _ => by
    rw [raise_getD_cons_zero_aux]
    exact List.Mem.head _
  | a :: l, i + 1, hi => by
    rw [raise_getD_cons_succ_aux]
    exact List.Mem.tail _ (raise_getD_mem_aux l i (by
      have h' : i + 1 < l.length + 1 := hi
      omega))

/-- Every member of `ts` sits at some index below the length (the direct proof of `exists_index`). -/
private theorem raise_exists_index_aux {e : Label} :
    ∀ ts : List Label, e ∈ ts → ∃ i < ts.length, ts.getD i [] = e
  | [], he => by cases he
  | a :: l, he => by
    rcases raise_mem_cons_aux he with h | h
    · refine ⟨0, ?_, ?_⟩
      · show 0 < l.length + 1
        omega
      · rw [raise_getD_cons_zero_aux, h]
    · obtain ⟨i, hi, hie⟩ := raise_exists_index_aux l h
      refine ⟨i + 1, ?_, ?_⟩
      · show i + 1 < l.length + 1
        omega
      · rw [raise_getD_cons_succ_aux, hie]

/-- `List.range' s (n + 1)` is `List.range' s n` followed by `s + n`. -/
private theorem raise_range'_snoc_aux : ∀ (s n : ℕ), List.range' s (n + 1) = List.range' s n ++ [s + n]
  | s, 0 => by
    first
    | rfl
    | (simp; done)
  | s, n + 1 => by
    first
    | (show s :: List.range' (s + 1) (n + 1) = s :: (List.range' (s + 1) n ++ [s + (n + 1)])
       rw [raise_range'_snoc_aux (s + 1) n, show s + 1 + n = s + (n + 1) by omega]
       done)
    | (rw [List.range'_concat, Nat.one_mul]
       done)
    | (simp [List.range'_concat]; done)

/-- `List.range k` is `List.range' 0 k` (from core's `List.range_succ`). -/
private theorem raise_range_eq_aux : ∀ k : ℕ, List.range k = List.range' 0 k
  | 0 => by
    first
    | rfl
    | (simp; done)
  | k + 1 => by
    first
    | (rw [List.range_succ, raise_range'_snoc_aux 0 k, raise_range_eq_aux k, show 0 + k = k by omega]
       done)
    | (rw [List.range_eq_range']
       done)

/-- Mapping `f` over `s, ..., s + |ts| - 1` is mapping `g` over `ts` when `f (s + i) = g (ts.getD i [])` at every
index `i` (the direct proof of `decreaseDepth_eq_raiseD`). -/
private theorem raise_map_range'_aux (f : ℕ → Label) (g : Label → Label) :
    ∀ (ts : List Label) (s : ℕ), (∀ i < ts.length, f (s + i) = g (ts.getD i [])) →
      (List.range' s ts.length).map f = ts.map g
  | [], _, _ => by
    first
    | rfl
    | (simp; done)
  | a :: l, s, h => by
    have h0 : f s = g a := by
      have h0' := h 0 (by
        show 0 < l.length + 1
        omega)
      rw [raise_getD_cons_zero_aux, Nat.add_zero] at h0'
      exact h0'
    have ih := raise_map_range'_aux f g l (s + 1) (fun i hi => by
      have h1 := h (i + 1) (by
        show i + 1 < l.length + 1
        omega)
      rw [raise_getD_cons_succ_aux, show s + (i + 1) = s + 1 + i by omega] at h1
      exact h1)
    first
    | (show f s :: (List.range' (s + 1) l.length).map f = g a :: l.map g
       rw [h0, ih]
       done)
    | (rw [List.length_cons, List.range'_succ, List.map_cons, List.map_cons, h0, ih]
       done)

/-! ### Joins -/

/-- `join` is symmetric. -/
theorem join_swap (a b : Label) : join a b = join b a :=
  eq_of_ancOrSelf_of_length_le (join_greatest (join_ancOrSelf_right a b) (join_ancOrSelf_left a b))
    (join_greatest (join_ancOrSelf_right b a) (join_ancOrSelf_left b a)).1

/-- If `a` is not at or above `b`, their join is strictly shallower than `a`. -/
theorem join_length_lt_left {a b : Label} (h : ¬ AncOrSelf a b) : (join a b).length < a.length := by
  rcases Nat.lt_or_ge (join a b).length a.length with hlt | hge
  · exact hlt
  · exfalso
    have he : join a b = a := eq_of_ancOrSelf_of_length_le (join_ancOrSelf_left a b) hge
    apply h
    rw [← he]
    exact join_ancOrSelf_right a b

/-- If `b` is not at or above `a`, their join is strictly shallower than `b`. -/
theorem join_length_lt_right {a b : Label} (h : ¬ AncOrSelf b a) : (join a b).length < b.length := by
  rw [join_swap a b]
  exact join_length_lt_left h

/-- **The two sides of a join.** If `a ≺ b`, the left child of `join a b` is the ancestor of `a` one level below the
join, and the right child is the ancestor of `b` one level below it (Scala `join(a, b).left`, `.right`). -/
theorem left_right_join {a b : Label} (h : IsStrictLeftOf a b) :
    left (join a b) = truncate ((join a b).length + 1) a ∧
    right (join a b) = truncate ((join a b).length + 1) b := by
  obtain ⟨hab, hba⟩ := strictLeft_not_nested h
  have hl : AncOrSelf (false :: join a b) a :=
    (ProveDog.RegularPaving.PropBlock.strictLeft_iff_left_join hab hba).1 h
  obtain ⟨c, hc⟩ := ProveDog.RegularPaving.PropBlock.exists_turn_below_join hba
  rw [join_swap b a] at hc
  have hl' : (false :: join a b) <:+ a := (ancOrSelf_iff_suffix _ _).1 hl
  have hc1 : c = true := by
    cases c with
    | true => rfl
    | false => exact (ProveDog.RegularPaving.PropBlock.turns_differ hl' hc rfl).elim
  subst hc1
  have hr : AncOrSelf (true :: join a b) b := (ancOrSelf_iff_suffix _ _).2 hc
  first
  | exact ⟨hl.2.symm, hr.2.symm⟩
  | (have e1 : (false :: join a b).length = (join a b).length + 1 := rfl
     have e2 : (true :: join a b).length = (join a b).length + 1 := rfl
     have h1 := hl.2
     have h2 := hr.2
     rw [e1] at h1
     rw [e2] at h2
     exact ⟨h1.symm, h2.symm⟩)

/-- In left-right order `x ≺ y ≺ z`, the join of `x` and `z` lies at or above the join of `y` and `z`. -/
theorem join_length_le_of_between {x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z) :
    (join x z).length ≤ (join y z).length :=
  (join_greatest (ancOrSelf_between hxy hyz (join_ancOrSelf_left x z) (join_ancOrSelf_right x z))
    (join_ancOrSelf_right x z)).1

/-- In left-right order `x ≺ y ≺ z`, the join of `x` and `z` lies at or above the join of `x` and `y`. -/
theorem join_length_le_of_between' {x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z) :
    (join x z).length ≤ (join x y).length :=
  (join_greatest (join_ancOrSelf_left x z)
    (ancOrSelf_between hxy hyz (join_ancOrSelf_left x z) (join_ancOrSelf_right x z))).1

/-- Left-right order passes to non-nested ancestors: if `a ≺ b`, `u` contains `a`, `v` contains `b`, and `u`, `v` are
not nested, then `u ≺ v`. -/
theorem strictLeft_of_desc {a b u v : Label} (h : IsStrictLeftOf a b) (hua : AncOrSelf u a)
    (hvb : AncOrSelf v b) (huv : ¬ AncOrSelf u v) (hvu : ¬ AncOrSelf v u) : IsStrictLeftOf u v := by
  have hne : u ≠ v := by
    intro e
    rw [e] at huv
    exact huv (ancOrSelf_refl v)
  rcases leftRight_total_on_antichain hne (fun hc => huv ((ancOrSelf_iff u v).2 (Or.inr hc)))
      (fun hc => hvu ((ancOrSelf_iff v u).2 (Or.inr hc))) with hl | hl
  · exact hl
  · exact absurd (ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hl hvb hua) (leftRight_asymm h)

/-! ### Raising, by depth -/

/-- Two ancestors-or-self of one label at the same depth are equal. -/
theorem eq_of_ancOrSelf_same_length {u w l : Label} (hu : AncOrSelf u l) (hw : AncOrSelf w l)
    (h : u.length = w.length) : u = w := by
  rcases ancOrSelf_comparable hu hw with h1 | h1
  · exact eq_of_ancOrSelf_of_length_le h1 (by omega)
  · exact (eq_of_ancOrSelf_of_length_le h1 (by omega)).symm

/-- The ancestor of `e` at depth `k <= |e|` contains `e'` exactly when `k <= |join e e'|`. -/
theorem ancOrSelf_truncate_iff {e e' : Label} {k : ℕ} (hk : k ≤ e.length) :
    AncOrSelf (truncate k e) e' ↔ k ≤ (join e e').length := by
  have hlen : (truncate k e).length = k := by
    rw [truncate_length]
    omega
  constructor
  · intro h
    have := (join_greatest (ancOrSelf_truncate k e) h).1
    omega
  · intro h
    have hj := ancOrSelf_truncate k (join e e')
    have hjl : (truncate k (join e e')).length = k := by
      rw [truncate_length]
      omega
    have he : truncate k e = truncate k (join e e') :=
      eq_of_ancOrSelf_same_length (ancOrSelf_truncate k e)
        (ancOrSelf_trans hj (join_ancOrSelf_left e e')) (by omega)
    rw [he]
    exact ancOrSelf_trans hj (join_ancOrSelf_right e e')

/-- **When an ancestor is alone.** In a non-nested family `E`, the ancestor of `e ∈ E` at depth `k` overlaps no other
member exactly when every join of `e` with another member is shallower than `k`. -/
theorem alone_truncate_iff {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (k : ℕ) :
    Alone E e (truncate k e) ↔ ∀ e' ∈ E, e' ≠ e → (join e e').length < k := by
  unfold Alone
  constructor
  · intro h e' he' hne
    have hlt := join_length_lt_left (hE e he e' he' (Ne.symm hne))
    rcases Nat.lt_or_ge (join e e').length k with hjk | hge
    · exact hjk
    · exfalso
      exact h e' he' hne ((ancOrSelf_truncate_iff (show k ≤ e.length by omega)).2 hge)
  · intro h e' he' hne hanc
    have hlt := join_length_lt_left (hE e he e' he' (Ne.symm hne))
    have hk := h e' he' hne
    rcases Nat.lt_or_ge e.length k with hke | hke
    · rw [truncate_of_le (show e.length ≤ k by omega)] at hanc
      exact hE e he e' he' (Ne.symm hne) hanc
    · have := (ancOrSelf_truncate_iff hke).1 hanc
      omega

/-- **`raiseD` by depth.** If every join of `e` with another member of `E` has depth at most `m`, and one has depth
exactly `m`, then `raiseD δ E e` is `e` truncated to `max δ (m + 1)`. -/
theorem raiseD_eq_of_max {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) {m : ℕ} (hbound : ∀ e' ∈ E, e' ≠ e → (join e e').length ≤ m)
    (hattain : ∃ e' ∈ E, e' ≠ e ∧ (join e e').length = m) :
    raiseD δ E e = truncate (max δ (m + 1)) e := by
  classical
  have hiff : ∀ k, Alone E e (truncate k e) ↔ m < k := by
    intro k
    rw [alone_truncate_iff hE he k]
    constructor
    · intro h
      obtain ⟨e', he', hne, hm⟩ := hattain
      have := h e' he' hne
      omega
    · intro h e' he' hne
      have := hbound e' he' hne
      omega
  have hmax1 : δ ≤ max δ (m + 1) := by
    first
    | omega
    | exact Nat.le_max_left _ _
  have hmax2 : m < max δ (m + 1) := by
    first
    | omega
    | exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right _ _)
  have h : ∃ k, δ ≤ k ∧ Alone E e (truncate k e) := ⟨max δ (m + 1), hmax1, (hiff _).2 hmax2⟩
  have hfind : Nat.find h = max δ (m + 1) := by
    have h1 : Nat.find h ≤ max δ (m + 1) := Nat.find_min' h ⟨hmax1, (hiff _).2 hmax2⟩
    obtain ⟨h2, h3⟩ := Nat.find_spec h
    have h4 := (hiff _).1 h3
    first
    | omega
    | exact Nat.le_antisymm h1 (Nat.max_le.2 ⟨h2, h4⟩)
  have hr : raiseD δ E e = truncate (Nat.find h) e := by
    unfold raiseD
    first
    | exact dif_pos h
    | exact raise_dite_pos_aux h _ _
    | (rw [dif_pos h]; done)
    | (simp only [dif_pos h]; done)
  rw [hr, hfind]

/-- With depth limit `0`, `raiseD` is `raise`. -/
theorem raiseD_zero (E : Set Label) (e : Label) : raiseD 0 E e = raise E e := by
  classical
  by_cases h : ∃ k, Alone E e (truncate k e)
  · have h' : ∃ k, 0 ≤ k ∧ Alone E e (truncate k e) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, Nat.zero_le k, hk⟩
    have hfind : Nat.find h' = Nat.find h := by
      have h1 : Nat.find h' ≤ Nat.find h := Nat.find_min' h' ⟨Nat.zero_le _, Nat.find_spec h⟩
      have h2 : Nat.find h ≤ Nat.find h' := Nat.find_min' h (Nat.find_spec h').2
      first
      | omega
      | exact Nat.le_antisymm h1 h2
    have r1 : raiseD 0 E e = truncate (Nat.find h') e := by
      unfold raiseD
      first
      | exact dif_pos h'
      | exact raise_dite_pos_aux h' _ _
      | (rw [dif_pos h']; done)
      | (simp only [dif_pos h']; done)
    have r2 : raise E e = truncate (Nat.find h) e := by
      unfold raise
      first
      | exact dif_pos h
      | exact raise_dite_pos_aux h _ _
      | (rw [dif_pos h]; done)
      | (simp only [dif_pos h]; done)
    rw [r1, r2, hfind]
  · have h' : ¬ ∃ k, 0 ≤ k ∧ Alone E e (truncate k e) := fun ⟨k, _, hk⟩ => h ⟨k, hk⟩
    have r1 : raiseD 0 E e = e := by
      unfold raiseD
      first
      | exact dif_neg h'
      | exact raise_dite_neg_aux h' _ _
      | (rw [dif_neg h']; done)
      | (simp only [dif_neg h']; done)
    have r2 : raise E e = e := by
      unfold raise
      first
      | exact dif_neg h
      | exact raise_dite_neg_aux h _ _
      | (rw [dif_neg h]; done)
      | (simp only [dif_neg h]; done)
    rw [r1, r2]

/-- A single emitted subtree is raised to the root. -/
theorem raise_singleton (t : Label) : raise {e | e ∈ [t]} t = [] := by
  have hE : ∀ e ∈ {e | e ∈ [t]}, ∀ e' ∈ {e | e ∈ [t]}, e ≠ e' → ¬ AncOrSelf e e' := by
    intro e he e' he' hne
    have h1 : e ∈ [t] := he
    have h2 : e' ∈ [t] := he'
    exact absurd ((raise_mem_singleton_aux h1).trans (raise_mem_singleton_aux h2).symm) hne
  have ht : t ∈ {e | e ∈ [t]} := raise_mem_head_aux t []
  obtain ⟨k, -, hr, -, hmin⟩ := raise_props hE ht
  have hk : k = 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exact h0
    · exfalso
      apply hmin 0 hpos
      intro e' he' hne
      have h1 : e' ∈ [t] := he'
      exact absurd (raise_mem_singleton_aux h1) hne
  rw [hr, hk, raise_truncate_zero_aux t]

/-! ### The code: `maximalSubtreesDecreaseDepth` -/

/-- For `K ≤ t.length`, clamping the candidate `truncate K t` at the depth limit `δ` gives `truncate (max δ K) t`. -/
theorem clamp_truncate {δ K : ℕ} {t : Label} (hK : K ≤ t.length) :
    clamp δ (truncate K t) t = truncate (max δ K) t := by
  have hlen : (truncate K t).length = K := by
    rw [truncate_length]
    omega
  unfold clamp
  rw [hlen]
  by_cases h : δ ≤ K
  · have hm : max δ K = K := by omega
    rw [hm]
    first
    | exact raise_ite_pos_aux h _ _
    | (simp [h]; done)
  · have hm : max δ K = δ := by omega
    rw [hm]
    first
    | exact raise_ite_neg_aux h _ _
    | (simp [h]; done)

/-- For `K ≤ t.length` and `L ≤ t.length`, the deeper of `truncate K t` and `truncate L t` is `truncate (max K L) t`. -/
theorem deeper_truncate {K L : ℕ} {t : Label} (hK : K ≤ t.length) (hL : L ≤ t.length) :
    deeper (truncate K t) (truncate L t) = truncate (max K L) t := by
  have hlK : (truncate K t).length = K := by
    rw [truncate_length]
    omega
  have hlL : (truncate L t).length = L := by
    rw [truncate_length]
    omega
  unfold deeper
  rw [hlK, hlL]
  by_cases h : K < L
  · have hm : max K L = L := by omega
    rw [hm]
    first
    | exact raise_ite_pos_aux h _ _
    | (simp [h]; done)
  · have hm : max K L = K := by omega
    rw [hm]
    first
    | exact raise_ite_neg_aux h _ _
    | (simp [h]; done)

/-- `k` iterations of the loop from index `i` prepend to `acc` the outputs `raiseAt δ ts` at the indices
`i, ..., i + k - 1`, last first: `((List.range' i k).map (raiseAt δ ts)).reverse ++ acc`. -/
theorem midLoop_eq (δ : ℕ) (ts : List Label) :
    ∀ (k i : ℕ) (acc : List Label),
      midLoop δ ts i k acc = ((List.range' i k).map (raiseAt δ ts)).reverse ++ acc
  | 0, i, acc => by
    first
    | (simp [midLoop]; done)
    | rfl
  | k + 1, i, acc => by
    first
    | (simp only [midLoop]
       rw [midLoop_eq δ ts k (i + 1), List.range'_succ]
       simp
       done)
    | (show midLoop δ ts (i + 1) k (raiseAt δ ts i :: acc) =
         (raiseAt δ ts i :: (List.range' (i + 1) k).map (raiseAt δ ts)).reverse ++ acc
       rw [midLoop_eq δ ts k (i + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
       done)

/-- **The loop and the reverse give the outputs in index order.** -/
theorem decreaseDepth_eq (δ : ℕ) {ts : List Label} (h2 : 2 ≤ ts.length) :
    decreaseDepth δ ts = (List.range ts.length).map (raiseAt δ ts) := by
  obtain ⟨m, hm⟩ : ∃ m, ts.length = m + 1 + 1 := ⟨ts.length - 2, by omega⟩
  first
  | (have hr : List.range (m + 1 + 1) = 0 :: (List.range' 1 m ++ [m + 1]) := by
       rw [List.range_eq_range', List.range'_succ, List.range'_concat]
       simp only [Nat.zero_add, Nat.one_mul, Nat.add_comm 1 m]
     unfold decreaseDepth
     rw [if_neg (show ts.length ≠ 1 by omega), midLoop_eq, hm, hr, show m + 1 + 1 - 1 = m + 1 by omega,
       show m + 1 + 1 - 2 = m by omega]
     simp
     done)
  | (have hD : decreaseDepth δ ts =
         (raiseAt δ ts (ts.length - 1) :: midLoop δ ts 1 (ts.length - 2) [raiseAt δ ts 0]).reverse := by
       unfold decreaseDepth
       first
       | exact raise_ite_neg_aux (show ¬ ts.length = 1 by omega) _ _
       | (rw [if_neg (show ts.length ≠ 1 by omega)]; done)
     rw [hD, midLoop_eq, hm, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
       List.range_succ, List.map_append, raise_range_eq_aux (m + 1), List.reverse_cons, List.reverse_append,
       List.reverse_reverse]
     all_goals rfl)

/-! ### Sorted inputs -/

/-- For `i < ts.length`, `ts.getD i []` is the entry `ts[i]`. -/
theorem getD_eq {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] = ts[i] := by
  first
  | (simp [hi]; done)
  | exact raise_getD_eq_aux ts i hi

/-- For `i < ts.length`, `ts.getD i []` is a member of `ts`. -/
theorem getD_mem {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] ∈ ts := by
  first
  | (rw [getD_eq hi]
     exact List.getElem_mem hi)
  | exact raise_getD_mem_aux ts i hi

/-- For `i < ts.length`, `ts.getD i []` lies in the set `{e | e ∈ ts}`. -/
theorem getD_memS {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] ∈ {e | e ∈ ts} :=
  getD_mem hi

/-- Every member `e` of `ts` is `ts.getD i []` for some index `i < ts.length`. -/
theorem exists_index {ts : List Label} {e : Label} (he : e ∈ ts) : ∃ i < ts.length, ts.getD i [] = e := by
  first
  | (obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
     exact ⟨i, hi, by rw [getD_eq hi]; exact hie⟩)
  | exact raise_exists_index_aux ts he

/-- If `StrictSorted ts`, two indices `i`, `j` below `ts.length` with `ts.getD i [] = ts.getD j []` are equal. -/
theorem getD_injective {ts : List Label} (hs : StrictSorted ts) {i j : ℕ} (hi : i < ts.length)
    (hj : j < ts.length) (h : ts.getD i [] = ts.getD j []) : i = j := by
  rcases Nat.lt_or_ge i j with hij | hij
  · exfalso
    have hl := hs i j hij hj
    rw [h] at hl
    exact leftRight_irrefl _ hl
  · rcases Nat.lt_or_ge j i with hji | hji
    · exfalso
      have hl := hs j i hji hi
      rw [h] at hl
      exact leftRight_irrefl _ hl
    · omega

/-- If `StrictSorted ts`, distinct members of `ts` are never ancestor-or-self of one another. -/
theorem nonNested_of_sorted {ts : List Label} (hs : StrictSorted ts) :
    ∀ e ∈ {e | e ∈ ts}, ∀ e' ∈ {e | e ∈ ts}, e ≠ e' → ¬ AncOrSelf e e' := by
  intro e he e' he' hne
  obtain ⟨i, hi, rfl⟩ := exists_index (show e ∈ ts from he)
  obtain ⟨j, hj, rfl⟩ := exists_index (show e' ∈ ts from he')
  rcases Nat.lt_or_ge i j with hij | hij
  · exact (strictLeft_not_nested (hs i j hij hj)).1
  · rcases Nat.lt_or_ge j i with hji | hji
    · exact (strictLeft_not_nested (hs j i hji hi)).2
    · have hij' : i = j := by omega
      exact absurd (congrArg (fun k => ts.getD k []) hij') hne

/-- Among the subtrees left of `t_i`, the deepest join with `t_i` is the left neighbour's. -/
theorem join_le_left_neighbour {ts : List Label} (hs : StrictSorted ts) {i k : ℕ} (hki : k < i)
    (hi : i < ts.length) :
    (join (ts.getD i []) (ts.getD k [])).length ≤ (join (ts.getD i []) (ts.getD (i - 1) [])).length := by
  rw [join_swap (ts.getD i []) (ts.getD k []), join_swap (ts.getD i []) (ts.getD (i - 1) [])]
  rcases Nat.lt_or_ge k (i - 1) with hk | hk
  · exact join_length_le_of_between (hs k (i - 1) hk (by omega)) (hs (i - 1) i (by omega) hi)
  · have e : k = i - 1 := by omega
    subst e
    exact Nat.le_refl _

/-- Among the subtrees right of `t_i`, the deepest join with `t_i` is the right neighbour's. -/
theorem join_le_right_neighbour {ts : List Label} (hs : StrictSorted ts) {i k : ℕ} (hik : i < k)
    (hk : k < ts.length) :
    (join (ts.getD i []) (ts.getD k [])).length ≤ (join (ts.getD i []) (ts.getD (i + 1) [])).length := by
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · exact join_length_le_of_between' (hs i (i + 1) (by omega) (by omega)) (hs (i + 1) k h hk)
  · have e : k = i + 1 := by omega
    subst e
    exact Nat.le_refl _

/-- **Each output of the code is the modelled raising.** For `S >= 2` subtrees in strictly left-right order and any
depth limit `δ`, the `i`-th output of `maximalSubtreesDecreaseDepth` is `raiseD δ E t_i`. -/
theorem raiseAt_eq_raiseD (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length) {i : ℕ}
    (hi : i < ts.length) : raiseAt δ ts i = raiseD δ {e | e ∈ ts} (ts.getD i []) := by
  have hE := nonNested_of_sorted hs
  have hfin : ∀ m, (∀ k < ts.length, k ≠ i → (join (ts.getD i []) (ts.getD k [])).length ≤ m) →
      (∃ k < ts.length, k ≠ i ∧ (join (ts.getD i []) (ts.getD k [])).length = m) →
      raiseD δ {e | e ∈ ts} (ts.getD i []) = truncate (max δ (m + 1)) (ts.getD i []) := by
    intro m hb ha
    refine raiseD_eq_of_max hE (getD_memS hi) ?_ ?_
    · intro e' he' hne
      obtain ⟨k, hk, rfl⟩ := exists_index (show e' ∈ ts from he')
      exact hb k hk (fun hki => hne (by rw [hki]))
    · obtain ⟨k, hk, hki, hm⟩ := ha
      exact ⟨ts.getD k [], getD_memS hk, fun he => hki (getD_injective hs hk hi he), hm⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · -- the first subtree (lines 244--250)
    subst h0
    have hst := hs 0 1 (by omega) (by omega)
    have hl := (left_right_join hst).1
    have hlt := join_length_lt_left (strictLeft_not_nested hst).1
    have hA : raiseAt δ ts 0 = clamp δ (left (join (ts.getD 0 []) (ts.getD 1 []))) (ts.getD 0 []) := by
      unfold raiseAt
      first
      | (rw [if_pos (rfl : (0 : ℕ) = 0)]; done)
      | exact raise_ite_pos_aux (rfl : (0 : ℕ) = 0) _ _
    have hc := clamp_truncate (δ := δ) (t := ts.getD 0 [])
      (K := (join (ts.getD 0 []) (ts.getD 1 [])).length + 1) (by omega)
    have hb : ∀ k < ts.length, k ≠ 0 →
        (join (ts.getD 0 []) (ts.getD k [])).length ≤ (join (ts.getD 0 []) (ts.getD 1 [])).length :=
      fun k hk hk0 => join_le_right_neighbour hs (show 0 < k by omega) hk
    have ha : ∃ k < ts.length, k ≠ 0 ∧
        (join (ts.getD 0 []) (ts.getD k [])).length = (join (ts.getD 0 []) (ts.getD 1 [])).length :=
      ⟨1, by omega, by omega, rfl⟩
    rw [hA, hl, hc, hfin _ hb ha]
  · by_cases hlast : i + 1 = ts.length
    · -- the last subtree (lines 278--282)
      have hst := hs (i - 1) i (by omega) hi
      have hr := (left_right_join hst).2
      have hlt := join_length_lt_right (strictLeft_not_nested hst).2
      rw [join_swap (ts.getD (i - 1) []) (ts.getD i [])] at hr hlt
      have hA : raiseAt δ ts i =
          clamp δ (right (join (ts.getD i []) (ts.getD (i - 1) []))) (ts.getD i []) := by
        unfold raiseAt
        first
        | (rw [if_neg (show i ≠ 0 by omega), if_pos hlast, join_swap (ts.getD (i - 1) []) (ts.getD i [])]
           done)
        | (rw [raise_ite_neg_aux (show ¬ i = 0 by omega), raise_ite_pos_aux hlast,
             join_swap (ts.getD (i - 1) []) (ts.getD i [])]
           done)
      have hc := clamp_truncate (δ := δ) (t := ts.getD i [])
        (K := (join (ts.getD i []) (ts.getD (i - 1) [])).length + 1) (by omega)
      have hb : ∀ k < ts.length, k ≠ i →
          (join (ts.getD i []) (ts.getD k [])).length ≤ (join (ts.getD i []) (ts.getD (i - 1) [])).length :=
        fun k hk hki => join_le_left_neighbour hs (show k < i by omega) hi
      have ha : ∃ k < ts.length, k ≠ i ∧
          (join (ts.getD i []) (ts.getD k [])).length = (join (ts.getD i []) (ts.getD (i - 1) [])).length :=
        ⟨i - 1, by omega, by omega, rfl⟩
      rw [hA, hr, hc, hfin _ hb ha]
    · -- a middle subtree (lines 254--273)
      have hst1 := hs (i - 1) i (by omega) hi
      have hst2 := hs i (i + 1) (by omega) (by omega)
      have hr1 := (left_right_join hst1).2
      have hl2 := (left_right_join hst2).1
      have hlt1 := join_length_lt_right (strictLeft_not_nested hst1).2
      have hlt2 := join_length_lt_left (strictLeft_not_nested hst2).1
      rw [join_swap (ts.getD (i - 1) []) (ts.getD i [])] at hr1 hlt1
      have hA : raiseAt δ ts i = clamp δ (deeper (right (join (ts.getD i []) (ts.getD (i - 1) [])))
          (left (join (ts.getD i []) (ts.getD (i + 1) [])))) (ts.getD i []) := by
        unfold raiseAt
        first
        | (rw [if_neg (show i ≠ 0 by omega), if_neg hlast, join_swap (ts.getD (i - 1) []) (ts.getD i [])]
           done)
        | (rw [raise_ite_neg_aux (show ¬ i = 0 by omega), raise_ite_neg_aux hlast,
             join_swap (ts.getD (i - 1) []) (ts.getD i [])]
           done)
      have hd := deeper_truncate (t := ts.getD i [])
        (K := (join (ts.getD i []) (ts.getD (i - 1) [])).length + 1)
        (L := (join (ts.getD i []) (ts.getD (i + 1) [])).length + 1) (by omega) (by omega)
      have hc := clamp_truncate (δ := δ) (t := ts.getD i [])
        (K := max ((join (ts.getD i []) (ts.getD (i - 1) [])).length + 1)
          ((join (ts.getD i []) (ts.getD (i + 1) [])).length + 1)) (by omega)
      have hb : ∀ k < ts.length, k ≠ i →
          (join (ts.getD i []) (ts.getD k [])).length ≤
            max (join (ts.getD i []) (ts.getD (i - 1) [])).length
              (join (ts.getD i []) (ts.getD (i + 1) [])).length := by
        intro k hk hki
        rcases Nat.lt_or_ge k i with h | h
        · have h1 := join_le_left_neighbour hs h hi
          omega
        · have h1 := join_le_right_neighbour hs (show i < k by omega) hk
          omega
      have ha : ∃ k < ts.length, k ≠ i ∧
          (join (ts.getD i []) (ts.getD k [])).length =
            max (join (ts.getD i []) (ts.getD (i - 1) [])).length
              (join (ts.getD i []) (ts.getD (i + 1) [])).length := by
        rcases Nat.lt_or_ge (join (ts.getD i []) (ts.getD (i + 1) [])).length
            (join (ts.getD i []) (ts.getD (i - 1) [])).length with h | h
        · exact ⟨i - 1, by omega, by omega, by omega⟩
        · exact ⟨i + 1, by omega, by omega, by omega⟩
      have hmx : max δ (max ((join (ts.getD i []) (ts.getD (i - 1) [])).length + 1)
            ((join (ts.getD i []) (ts.getD (i + 1) [])).length + 1)) =
          max δ (max (join (ts.getD i []) (ts.getD (i - 1) [])).length
            (join (ts.getD i []) (ts.getD (i + 1) [])).length + 1) := by
        omega
      rw [hA, hr1, hl2, hd, hc, hmx, hfin _ hb ha]

/-- **Lem-Raise, the code is the model.** For `S >= 2` subtrees in strictly left-right order and any depth limit `δ`,
`maximalSubtreesDecreaseDepth` returns `raiseD δ E` of each subtree, in order. -/
theorem decreaseDepth_eq_raiseD (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length) :
    decreaseDepth δ ts = ts.map (raiseD δ {e | e ∈ ts}) := by
  rw [decreaseDepth_eq δ h2]
  first
  | (apply List.ext_getElem
     · simp
     · intro n h1 _
       have hn : n < ts.length := by simpa using h1
       simp only [List.getElem_map, List.getElem_range]
       rw [raiseAt_eq_raiseD δ hs h2 hn, getD_eq hn])
  | (rw [raise_range_eq_aux]
     exact raise_map_range'_aux _ _ ts 0 (fun i hi => by
       rw [show 0 + i = i by omega]
       exact raiseAt_eq_raiseD δ hs h2 hi))

/-- **Lem-Raise with depth limit `0`** (the driver pass, `mergeLeavesRDD`): for `S >= 1` subtrees in strictly left-right
order, `maximalSubtreesDecreaseDepth` returns `raise E` of each subtree, in order; for `S = 1`, the root. -/
theorem lem_raise {ts : List Label} (hs : StrictSorted ts) (hne : ts ≠ []) :
    decreaseDepth 0 ts = ts.map (raise {e | e ∈ ts}) := by
  rcases Nat.lt_or_ge ts.length 2 with h1 | h2
  · obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := by
      cases ts with
      | nil => exact absurd rfl hne
      | cons t rest =>
        cases rest with
        | nil => exact ⟨t, rfl⟩
        | cons a l =>
          exfalso
          have h1' : l.length + 1 + 1 < 2 := h1
          omega
    have hd : decreaseDepth 0 [t] = [[]] := by
      first
      | rfl
      | (unfold decreaseDepth
         exact raise_ite_pos_aux (show [t].length = 1 from rfl) _ _)
    rw [hd, List.map_cons, List.map_nil, raise_singleton]
  · have hf : raiseD 0 {e | e ∈ ts} = raise {e | e ∈ ts} := funext fun e => raiseD_zero _ e
    rw [decreaseDepth_eq_raiseD 0 hs h2, hf]

/-- **Lem-Raise, as stated.** For `S >= 2` subtrees `t_1 ≺ ... ≺ t_S` and a depth limit `δ` at or above every `t_j`,
the outputs `u_j` of `maximalSubtreesDecreaseDepth` satisfy `t_j ⊑ u_j`, no `u_j` contains `t_k` for `k ≠ j`, and
`u_1 ≺ ... ≺ u_S` (so they are pairwise disjoint, `Labels.leftRight_asymm`). -/
theorem lem_raise_props (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length)
    (hδ : ∀ t ∈ ts, δ ≤ t.length) :
    (∀ i < ts.length, AncOrSelf (raiseAt δ ts i) (ts.getD i [])) ∧
    (∀ i < ts.length, ∀ k < ts.length, k ≠ i → ¬ AncOrSelf (raiseAt δ ts i) (ts.getD k [])) ∧
    (∀ i j, i < j → j < ts.length → IsStrictLeftOf (raiseAt δ ts i) (raiseAt δ ts j)) := by
  have hE := nonNested_of_sorted hs
  have hanc : ∀ i < ts.length, AncOrSelf (raiseAt δ ts i) (ts.getD i []) := by
    intro i hi
    rw [raiseAt_eq_raiseD δ hs h2 hi]
    exact raiseD_anc hE (getD_memS hi) (hδ _ (getD_mem hi))
  refine ⟨hanc, ?_, ?_⟩
  · intro i hi k hk hki
    rw [raiseAt_eq_raiseD δ hs h2 hi]
    obtain ⟨k', -, -, hr, halone⟩ := raiseD_props hE (getD_memS hi) (hδ _ (getD_mem hi))
    rw [hr]
    exact halone _ (getD_memS hk) (fun h => hki (getD_injective hs hk hi h))
  · intro i j hij hj
    have hi : i < ts.length := by omega
    have hne : ts.getD i [] ≠ ts.getD j [] := fun h => absurd (getD_injective hs hi hj h) (by omega)
    have n1 : ¬ AncOrSelf (raiseAt δ ts i) (raiseAt δ ts j) := by
      rw [raiseAt_eq_raiseD δ hs h2 hi, raiseAt_eq_raiseD δ hs h2 hj]
      exact raiseD_not_nested hE (getD_memS hi) (getD_memS hj) (hδ _ (getD_mem hi)) (hδ _ (getD_mem hj)) hne
    have n2 : ¬ AncOrSelf (raiseAt δ ts j) (raiseAt δ ts i) := by
      rw [raiseAt_eq_raiseD δ hs h2 hi, raiseAt_eq_raiseD δ hs h2 hj]
      exact raiseD_not_nested hE (getD_memS hj) (getD_memS hi) (hδ _ (getD_mem hj)) (hδ _ (getD_mem hi))
        (Ne.symm hne)
    exact strictLeft_of_desc (hs i j hij hj) (hanc i hi) (hanc j hj) n1 n2

end ProveDog.DecisionTheory.L1MDE.Raise

#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_swap
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_left
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_right
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.left_right_join
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between'
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.strictLeft_of_desc
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.eq_of_ancOrSelf_same_length
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.ancOrSelf_truncate_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.alone_truncate_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.raiseD_eq_of_max
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.raiseD_zero
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.raise_singleton
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.clamp_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.deeper_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.midLoop_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.decreaseDepth_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.getD_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.getD_mem
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.getD_memS
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.exists_index
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.getD_injective
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.nonNested_of_sorted
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_le_left_neighbour
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.join_le_right_neighbour
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.raiseAt_eq_raiseD
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.decreaseDepth_eq_raiseD
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.lem_raise
#print axioms ProveDog.DecisionTheory.L1MDE.Raise.lem_raise_props
