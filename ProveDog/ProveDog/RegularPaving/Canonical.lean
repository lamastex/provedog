/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.PropBlock
public import ProveDog.ProveDog.RegularPaving.SparseUnion
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Nat
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.SplitIfs

/-!
# The canonical form of a mapped regular paving: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Canonical. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`Scheme`, `ConstOn`, `NSet`, `InF`, `Represents`, `mergeAt`, `minimiseAt`, `minimiseLeaves`, `SibEq` with its
`Decidable` instance, `stackReduce`, `stackPass`, `minimiseStack`, `StackInv`, `ancSet`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Canonical`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Canonical`, which
this module never imports. It imports the Defs layers of Canonical, Labels, ThresholdPaving and SparseUnion, the proof
modules of Labels, ThresholdPaving, PropBlock and SparseUnion (for their frozen theorems `truncate_length`,
`truncate_truncate`, `truncate_succ_of_lt`, `suffix_iff_truncate`, `join_suffix_left`, `join_suffix_right`,
`suffix_join`, `ancOrSelf_refl`, `eq_of_ancOrSelf_of_length_le`, `ancOrSelf_between`, `leftRight_asymm`,
`ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_truncate`, `join_ancOrSelf_left`, `join_ancOrSelf_right`,
`join_greatest`, `strictLeft_not_nested`, `strictLeft_of_ext_right`, `strictLeft_of_ext_left`,
`ancOrSelf_comparable` (Labels); `truncate_length_cons`, `exists_leafOf`, `mem_leavesOf`, `card_leavesOf`,
`ancOrSelf_child`, `exists_cherry_below`, `ancClosed_erase_cherry` (ThresholdPaving); `strictLeft_of_ancOrSelf`,
`left_strictLeft_right`, `exists_turn_below_join`, `turns_differ` (PropBlock); `length_lt_of_below`,
`ancOrSelf_parent_of_below` (SparseUnion), cited, never re-proved), the Mathlib files of the Statements layer, and one
tactic file, `Mathlib.Tactic.SplitIfs`. It imports no DecisionTheory module.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/Canonical.lean`
(namespace `ProveDog.L1MDE.Canonical`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.MergeWalk` (its generic label lemmas), `IasCert.L1MDE.PropBlock` and `IasCert.L1MDE.SparseUnion` read as
the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.PropBlock` and `ProveDog.RegularPaving.SparseUnion`. The source's four names from
`IasCert.L1MDE.Exact` (`IsCherry`, `ancOrSelf_child`, `exists_cherry_below`, `ancClosed_erase_cherry`) are
ThresholdPaving's in the release; Exact is not imported. The source's definitions are the Defs layer's and are not
repeated here. Every hypothesis is the statement's own. Where a proof differs from the source's:
- The `open` line is the Statements': PropBlock and SparseUnion are not opened, and their names are cited with their
  namespace prefix (`PropBlock.exists_turn_below_join`, `SparseUnion.length_lt_of_below`, ...).
- Private helpers (suffix `_aux`): `canonical_truncate_zero_aux` (`truncate 0 l = []`, the source's inline
  `simp [truncate]` of `ancOrSelf_nil`, kept first, a direct proof from `truncate_length` second); the list facts
  `canonical_mem_cons_aux`, `canonical_mem_head_aux`, `canonical_mem_tail_aux`, `canonical_mem_singleton_aux`,
  `canonical_not_mem_nil_aux`, `canonical_pairwise_cons_aux`, `canonical_pairwise_cons_mk_aux`,
  `canonical_mem_reverse_aux` and `canonical_pairwise_reverse_aux`, which stand for the source's `List.mem_cons`,
  `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.mem_singleton`, its `simp at h` on `h : _ ∈ []`,
  `List.pairwise_cons`, `List.mem_reverse` and `List.pairwise_reverse` (as Labels' neighbours MergeWalk and MergeNoG
  do: the argument kinds of the core list lemmas moved between the Lean pins); and the subset facts
  `canonical_subset_refl_aux`, `canonical_subset_trans_aux` and `canonical_erase_subset_aux`, which stand for the
  source's `Finset.Subset.refl`, `.trans` and `Finset.erase_subset`.
- Tactics outside the imports are replaced: `by_contra` (`nset_subset`, `thm_canonical_i`, `thm_canonical_ii`,
  `thm_canonical_ii_min`, `stack_leaf_eq`, `stack_canonical`, `prop_minimiseStack_dense`) by `by_cases` with `exfalso`
  in the negative case; `by_contra` with `push_neg` (`Scheme.nested_of_mem`) by two `by_cases`; `push_neg` on a negated
  existential (`stack_canonical`, `prop_minimiseStack_sparse`, `prop_minimiseStack_dense`) by the universal stated by
  hand (`fun p hp e => hex ⟨p, hp, e⟩`); `right` (`below_cases`, `mergeAt_represents`, `stack_leaf`) by
  `refine Or.inr ?_`. `split_ifs` is kept, with its tactic file imported; in `reduce_spec` the source's `by_cases` with
  the deprecated `rw [if_pos _]` / `rw [if_neg _]` becomes `split_ifs with hsib`.
- Length and order steps: `rw [List.length_cons] at h` with `omega` (`not_anc_child`, `terminal_eq_canonical`,
  `mergeAt_noCherry`) becomes a typed `have` of the unfolded length; `le_of_eq rfl` (`not_anc_both`) a `show` of the
  unfolded lengths with `Nat.le_refl`; `rw [truncate_length, min_eq_left (le_of_lt hk)]` (`stack_leaf`,
  `stack_leaf_eq`, `stack_canonical`) becomes `rw [truncate_length]` with `omega` on `min`;
  `lt_of_le_of_lt (min_le_right j k) hk` (`ancClosed_ancSet`) becomes `omega`.
- `mem_ancSet` rewrites its list memberships through `List.mem_toFinset.mp` / `.mpr` and `List.mem_map.mp` / `.mpr`
  (the source's `rw` of the same two lemmas).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in: the
  helpers (`simp [truncate]` against `truncate_length`; `List.pairwise_cons.mp` against `cases`; `List.Pairwise.cons`
  against `List.pairwise_cons.mpr`; `List.mem_reverse` against `simp`; `List.pairwise_reverse.2` and `.mpr` against
  `simpa`; `Finset.Subset.refl`, `.trans` and `Finset.erase_subset` against direct subset proofs through
  `Finset.mem_erase`); `Scheme.nested_of_mem`'s step `join b a = join a b` (`List.IsSuffix.eq_of_length` with
  `le_antisymm` and `List.IsSuffix.length_le`, against Labels' `join_greatest`, `join_ancOrSelf_left`,
  `join_ancOrSelf_right` and `eq_of_ancOrSelf_of_length_le`); `not_anc_both` and `not_sibEq_self` (`List.cons.inj`
  against `cases`, and `simp at` last); `thm_canonical_ii_min` (`Finset.ssubset_iff_subset_ne` with
  `Finset.card_lt_card`, against `Finset.eq_of_subset_of_card_le` and `Finset.eq_of_superset_of_card_ge`);
  `minimiseAt_succ`, `reduce_nil`, `reduce_cons`, `pass_nil` and `pass_cons` (`rfl` against the equation lemma and
  `simp only` with the definition); `upd_self` and `upd_ne` (`Function.update_self` / `Function.update_of_ne`, the
  release names, first; the source's `rw [Function.update_apply, if_pos rfl]` / `if_neg` with the deprecated `if_pos` /
  `if_neg` second; `simp` last); `thm_canonical_iii` (`Finset.le_sup (f := List.length)` against `Finset.le_sup` at a
  stated type); `stack_leaf_eq` (`simp at hlt` against a typed `have` and `omega`).
- `#print axioms` is printed for every theorem (the source printed twenty-eight of them).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Canonical

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

variable {X A B : Type*}

/-! ### Helpers (private to this proof module) -/

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step). -/
private theorem canonical_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-- Membership in a cons (core's `List.mem_cons`, one way). -/
private theorem canonical_mem_cons_aux {α : Type*} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem canonical_mem_head_aux {α : Type*} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem canonical_mem_tail_aux {α : Type*} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The empty list has no member. -/
private theorem canonical_not_mem_nil_aux {α : Type*} {x : α} (h : x ∈ ([] : List α)) : False := by
  cases h

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem canonical_mem_singleton_aux {α : Type*} {x y : α} (h : x ∈ [y]) : x = y := by
  rcases canonical_mem_cons_aux h with h1 | h1
  · exact h1
  · exact (canonical_not_mem_nil_aux h1).elim

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem canonical_pairwise_cons_aux {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  first
  | exact List.pairwise_cons.mp h
  | (cases h with
     | cons h1 h2 => exact ⟨h1, h2⟩)

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem canonical_pairwise_cons_mk_aux {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.mpr ⟨h1, h2⟩

/-- Membership in a reversed list (core's `List.mem_reverse`). -/
private theorem canonical_mem_reverse_aux {α : Type*} {x : α} {l : List α} : x ∈ l.reverse ↔ x ∈ l := by
  first
  | exact List.mem_reverse
  | simp

/-- Reversing a list reverses the relation it is pairwise related by (core's `List.pairwise_reverse`, one way). -/
private theorem canonical_pairwise_reverse_aux {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise fun a b => R b a) : l.reverse.Pairwise R := by
  first
  | exact List.pairwise_reverse.2 h
  | exact List.pairwise_reverse.mpr h
  | simpa using h

/-- Every finite set of labels is a subset of itself (Mathlib's `Finset.Subset.refl`). -/
private theorem canonical_subset_refl_aux (s : Finset Label) : s ⊆ s := by
  first
  | exact Finset.Subset.refl s
  | exact fun _ h => h

/-- Inclusion of finite sets of labels is transitive (the source's `.trans`). -/
private theorem canonical_subset_trans_aux {s t r : Finset Label} (h1 : s ⊆ t) (h2 : t ⊆ r) : s ⊆ r := by
  first
  | exact h1.trans h2
  | exact fun _ hx => h2 (h1 hx)

/-- Erasing a label gives a subset (Mathlib's `Finset.erase_subset`). -/
private theorem canonical_erase_subset_aux (u : Label) (s : Finset Label) : s.erase u ⊆ s := by
  first
  | exact Finset.erase_subset u s
  | (intro x hx
     exact (Finset.mem_erase.1 hx).2)

/-! ### The root box, functions on it, and `𝒩(φ)` -/

/-- A point in the cell of `b :: u` lies in the cell of `u`. -/
theorem Scheme.mem_parent (K : Scheme X) {b : Bool} {u : Label} {x : X} (hx : x ∈ K.cell (b :: u)) :
    x ∈ K.cell u := by
  cases b
  · exact (K.cell_split u x).2 (Or.inl hx)
  · exact (K.cell_split u x).2 (Or.inr hx)

/-- For every label `t`, a point in the cell of `t ++ a` lies in the cell of `a`. -/
theorem Scheme.mem_of_suffix (K : Scheme X) {a : Label} {x : X} :
    ∀ t : Label, x ∈ K.cell (t ++ a) → x ∈ K.cell a
  | [], hx => hx
  | b :: t, hx => by
    have hx' : x ∈ K.cell (b :: (t ++ a)) := hx
    exact Scheme.mem_of_suffix K t (Scheme.mem_parent K hx')

/-- Cells along a path are nested. -/
theorem Scheme.mem_of_ancOrSelf (K : Scheme X) {a u : Label} {x : X} (h : AncOrSelf a u) (hx : x ∈ K.cell u) :
    x ∈ K.cell a := by
  obtain ⟨t, rfl⟩ := (suffix_iff_truncate a u).2 h.2
  exact Scheme.mem_of_suffix K t hx

/-- Two cells with a common point are nested. -/
theorem Scheme.nested_of_mem (K : Scheme X) {a b : Label} {x : X} (ha : x ∈ K.cell a) (hb : x ∈ K.cell b) :
    AncOrSelf a b ∨ AncOrSelf b a := by
  by_cases hab : AncOrSelf a b
  · exact Or.inl hab
  by_cases hba : AncOrSelf b a
  · exact Or.inr hba
  exfalso
  obtain ⟨c, hc⟩ := PropBlock.exists_turn_below_join hab
  obtain ⟨d, hd⟩ := PropBlock.exists_turn_below_join hba
  have hjj : join b a = join a b := by
    first
    | (have h1 : join b a <:+ join a b := suffix_join (join_suffix_right b a) (join_suffix_left b a)
       have h2 : join a b <:+ join b a := suffix_join (join_suffix_right a b) (join_suffix_left a b)
       exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le))
    | (have h1 : AncOrSelf (join b a) (join a b) :=
         join_greatest (join_ancOrSelf_right b a) (join_ancOrSelf_left b a)
       obtain ⟨hl, _⟩ := join_greatest (join_ancOrSelf_right a b) (join_ancOrSelf_left a b)
       exact eq_of_ancOrSelf_of_length_le h1 hl)
  rw [hjj] at hd
  have hxc := K.mem_of_ancOrSelf (ancOrSelf_of_truncate_eq ((suffix_iff_truncate _ _).1 hc)) ha
  have hxd := K.mem_of_ancOrSelf (ancOrSelf_of_truncate_eq ((suffix_iff_truncate _ _).1 hd)) hb
  cases c <;> cases d
  · exact PropBlock.turns_differ hc hd rfl
  · exact K.cell_disj _ x hxc hxd
  · exact K.cell_disj _ x hxd hxc
  · exact PropBlock.turns_differ hc hd rfl

/-! ### Labels -/

/-- The root `[]` is an ancestor-or-self of every label. -/
theorem ancOrSelf_nil (w : Label) : AncOrSelf [] w := ⟨Nat.zero_le _, canonical_truncate_zero_aux w⟩

/-- A child `b :: u` is not an ancestor-or-self of `u`. -/
theorem not_anc_child (b : Bool) (u : Label) : ¬ AncOrSelf (b :: u) u := by
  intro h
  have h1 : u.length + 1 ≤ u.length := h.1
  omega

/-- No node lies below both children of `u`. -/
theorem not_anc_both {u v : Label} (h1 : AncOrSelf (false :: u) v) (h2 : AncOrSelf (true :: u) v) : False := by
  have hl1 : (true :: u).length ≤ (false :: u).length := by
    show u.length + 1 ≤ u.length + 1
    exact Nat.le_refl _
  have hl2 : (false :: u).length ≤ (true :: u).length := by
    show u.length + 1 ≤ u.length + 1
    exact Nat.le_refl _
  rcases ancOrSelf_comparable h1 h2 with h | h
  · have e := eq_of_ancOrSelf_of_length_le h hl1
    first
    | exact absurd (List.cons.inj e).1 (by decide)
    | cases e
    | (simp at e; done)
  · have e := eq_of_ancOrSelf_of_length_le h hl2
    first
    | exact absurd (List.cons.inj e).1 (by decide)
    | cases e
    | (simp at e; done)

/-- If `a = b :: u`, then `u` is an ancestor-or-self of `a`. -/
theorem anc_of_eq_cons {a u : Label} {b : Bool} (h : a = b :: u) : AncOrSelf u a := by
  rw [h]
  exact ancOrSelf_child b u

/-- A node at or below `u` is `u` or lies at or below one of its children. -/
theorem below_cases {u r : Label} (h : AncOrSelf u r) :
    r = u ∨ AncOrSelf (false :: u) r ∨ AncOrSelf (true :: u) r := by
  by_cases hru : r = u
  · exact Or.inl hru
  refine Or.inr ?_
  have hlt : u.length < r.length := SparseUnion.length_lt_of_below ⟨h, fun e => hru e.symm⟩
  obtain ⟨b, hb⟩ := truncate_succ_of_lt hlt
  rw [h.2] at hb
  have hbr : AncOrSelf (b :: u) r := ancOrSelf_of_truncate_eq hb
  cases b
  · exact Or.inl hbr
  · exact Or.inr hbr

/-! ### Lem-Terminal and Thm-Canonical (i), (ii) -/

/-- If `φ` is constant on the cell of `a` and `a` is an ancestor-or-self of `u`, then `φ` is constant on the cell of
`u`. -/
theorem constOn_of_ancOrSelf {K : Scheme X} {φ : X → A} {a u : Label} (h : AncOrSelf a u)
    (hc : ConstOn K φ a) : ConstOn K φ u :=
  fun x hx y hy => hc x (K.mem_of_ancOrSelf h hx) y (K.mem_of_ancOrSelf h hy)

/-- If the MRP `(I, f)` represents `φ`, then `φ` is constant on the cell of every leaf `l ∈ leavesOf I`. -/
theorem constOn_of_represents {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A}
    (hrep : Represents K φ I f) {l : Label} (hl : l ∈ leavesOf I) : ConstOn K φ l :=
  fun x hx y hy => (hrep l hl x hx).trans (hrep l hl y hy).symm

/-- **Thm-Canonical (i), ancestors.** If `φ` is not constant on a cell, it is not constant on any larger cell:
`𝒩(φ)` is closed under taking ancestors. -/
theorem nset_ancClosed (K : Scheme X) (φ : X → A) : AncClosed (NSet K φ) :=
  fun k u hu hc => hu (constOn_of_ancOrSelf (ancOrSelf_truncate k u) hc)

/-- **Lem-Terminal, first part.** If `φ` is constant on the leaves of `s`, then `𝒩(φ) ⊆ I(s)`. -/
theorem nset_subset {K : Scheme X} {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l) {u : Label} (hu : NSet K φ u) : u ∈ I := by
  by_cases hnot : u ∈ I
  · exact hnot
  · exfalso
    obtain ⟨k, -, hleaf⟩ := exists_leafOf hI hnot
    exact hu (constOn_of_ancOrSelf (ancOrSelf_truncate k u) (hrep _ ((mem_leavesOf hI).2 hleaf)))

/-- **Lem-Terminal (`terminal_eq_canonical`).** If `φ` is constant on the leaves of `s` and no cherry of `s` has two
leaves on which `φ` takes the same value, then `I(s) = 𝒩(φ)`. -/
theorem terminal_eq_canonical (K : Scheme X) {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l)
    (hcherry : ∀ u, IsCherry I u →
      ¬ ∃ a, (∀ x ∈ K.cell (false :: u), φ x = a) ∧ ∀ x ∈ K.cell (true :: u), φ x = a) :
    ∀ u, u ∈ I ↔ NSet K φ u := by
  classical
  intro u
  refine ⟨fun huI hc => ?_, nset_subset hI hrep⟩
  -- a deepest node of `I` on whose cell `φ` is constant is a cherry with one value on both leaves
  have hne : (I.filter fun v => ConstOn K φ v).Nonempty := ⟨u, Finset.mem_filter.2 ⟨huI, hc⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ List.length hne
  rw [Finset.mem_filter] at hv
  have hchild : ∀ b : Bool, (b :: v) ∉ I := by
    intro b hb
    have hle := hmax (b :: v) (Finset.mem_filter.2 ⟨hb, constOn_of_ancOrSelf (ancOrSelf_child b v) hv.2⟩)
    have hle' : v.length + 1 ≤ v.length := hle
    omega
  obtain ⟨x0, hx0⟩ := K.cell_nonempty v
  exact hcherry v ⟨hv.1, hchild false, hchild true⟩ ⟨φ x0, fun x hx => hv.2 x (K.mem_parent hx) x0 hx0,
    fun x hx => hv.2 x (K.mem_parent hx) x0 hx0⟩

/-- **Thm-Canonical (i).** For `φ ∈ F_A`, `𝒩(φ)` is a finite set closed under ancestors, so it is the internal-node set
of exactly one paving `s*(φ)`, and `φ` is constant on each leaf of `s*(φ)`. -/
theorem thm_canonical_i {K : Scheme X} {φ : X → A} (hF : InF K φ) :
    ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧ AncClosed (· ∈ N) ∧ (∀ l ∈ leavesOf N, ConstOn K φ l) ∧
      ∀ N' : Finset Label, (∀ u, u ∈ N' ↔ NSet K φ u) → N' = N := by
  classical
  obtain ⟨I, hI, hrep⟩ := hF
  have hmem : ∀ u, u ∈ I.filter (NSet K φ) ↔ NSet K φ u := fun u => by
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨nset_subset hI hrep h, h⟩⟩
  have hN : AncClosed (· ∈ I.filter (NSet K φ)) := by
    intro k u hu
    change u ∈ I.filter (NSet K φ) at hu
    show truncate k u ∈ I.filter (NSet K φ)
    rw [hmem] at hu ⊢
    exact nset_ancClosed K φ k u hu
  refine ⟨I.filter (NSet K φ), hmem, hN, fun l hl => ?_, fun N' hN' => ?_⟩
  · have hL := (mem_leavesOf hN).1 hl
    by_cases hc : ConstOn K φ l
    · exact hc
    · exfalso
      exact hL.1 ((hmem l).2 hc)
  · ext u
    exact (hN' u).trans (hmem u).symm

/-- **Thm-Canonical (ii).** A paving `s` represents `φ` exactly when `I(s) ⊇ 𝒩(φ)`. -/
theorem thm_canonical_ii {K : Scheme X} {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I)) :
    (∀ l ∈ leavesOf I, ConstOn K φ l) ↔ ∀ u, NSet K φ u → u ∈ I := by
  classical
  constructor
  · intro hrep u hu
    exact nset_subset hI hrep hu
  · intro hsub l hl
    by_cases hc : ConstOn K φ l
    · exact hc
    · exfalso
      exact ((mem_leavesOf hI).1 hl).1 (hsub l hc)

/-- **Thm-Canonical (ii), fewest leaves.** Every paving that represents `φ` refines `s*(φ)` and has at least as many
leaves, with equality only for `s*(φ)` itself. -/
theorem thm_canonical_ii_min {K : Scheme X} {φ : X → A} {N I : Finset Label} (hN : ∀ u, u ∈ N ↔ NSet K φ u)
    (hNc : AncClosed (· ∈ N)) (hI : AncClosed (· ∈ I)) (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l) :
    N ⊆ I ∧ (leavesOf N).card ≤ (leavesOf I).card ∧ ((leavesOf I).card = (leavesOf N).card → I = N) := by
  have hsub : N ⊆ I := fun u hu => nset_subset hI hrep ((hN u).1 hu)
  have h1 := card_leavesOf hNc
  have h2 := card_leavesOf hI
  have h3 := Finset.card_le_card hsub
  refine ⟨hsub, by omega, fun heq => ?_⟩
  have hle : I.card ≤ N.card := by omega
  first
  | (by_cases hne : I = N
     · exact hne
     · exfalso
       have hss : N ⊂ I := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hne e.symm⟩
       have h4 := Finset.card_lt_card hss
       omega)
  | exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  | exact Finset.eq_of_superset_of_card_ge hsub hle

/-! ### MinimiseLeaves, pointer form: the post-order pass -/

/-- With `n + 1` levels, the call at `u` returns `st` unchanged when `u ∉ st.1`; otherwise it runs the calls with `n`
levels on `false :: u` and then `true :: u`, then the merge at `u`. -/
theorem minimiseAt_succ [DecidableEq A] (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) :
    minimiseAt (n + 1) u st =
      if u ∈ st.1 then mergeAt u (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)) else st := by
  first
  | rfl
  | exact minimiseAt.eq_2 n u st
  | simp only [minimiseAt]

/-- `Function.update f u a` takes the value `a` at `u`. -/
theorem upd_self (f : Label → A) (u : Label) (a : A) : Function.update f u a u = a := by
  first
  | exact Function.update_self u a f
  | (rw [Function.update_apply, if_pos rfl]; done)
  | simp

/-- `Function.update f u a` agrees with `f` at every `v ≠ u`. -/
theorem upd_ne {f : Label → A} {u v : Label} {a : A} (h : v ≠ u) : Function.update f u a v = f v := by
  first
  | exact Function.update_of_ne h a f
  | (rw [Function.update_apply, if_neg h]; done)
  | simp [h]

/-- The merge at `u` only removes internal nodes: `(mergeAt u st).1 ⊆ st.1`. -/
theorem mergeAt_sub [DecidableEq A] (u : Label) (st : Finset Label × (Label → A)) : (mergeAt u st).1 ⊆ st.1 := by
  unfold mergeAt
  split_ifs
  · exact canonical_erase_subset_aux u st.1
  · exact canonical_subset_refl_aux st.1

/-- For `v ≠ u`, the merge at `u` changes neither whether `v` is an internal node nor the value at `v`. -/
theorem mergeAt_frame [DecidableEq A] {u v : Label} (st : Finset Label × (Label → A)) (hv : v ≠ u) :
    (v ∈ (mergeAt u st).1 ↔ v ∈ st.1) ∧ (mergeAt u st).2 v = st.2 v := by
  unfold mergeAt
  split_ifs
  · refine ⟨?_, ?_⟩
    · show v ∈ st.1.erase u ↔ v ∈ st.1
      rw [Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    · show Function.update st.2 u (st.2 (false :: u)) v = st.2 v
      exact upd_ne hv
  · exact ⟨Iff.rfl, rfl⟩

/-- An internal node `w` that survives the merge at `u` keeps its value: `(mergeAt u st).2 w = st.2 w`. -/
theorem mergeAt_vals [DecidableEq A] {u w : Label} (st : Finset Label × (Label → A))
    (hw : w ∈ (mergeAt u st).1) : (mergeAt u st).2 w = st.2 w := by
  unfold mergeAt at hw ⊢
  split_ifs at hw ⊢
  · have hw' : w ∈ st.1.erase u := hw
    rw [Finset.mem_erase] at hw'
    show Function.update st.2 u (st.2 (false :: u)) w = st.2 w
    exact upd_ne hw'.1
  · rfl

/-- If the internal-node set `st.1` is ancestor-closed and contains `u`, the merge at `u` keeps it ancestor-closed. -/
theorem mergeAt_ancClosed [DecidableEq A] {u : Label} {st : Finset Label × (Label → A)}
    (hI : AncClosed (· ∈ st.1)) (hu : u ∈ st.1) : AncClosed (· ∈ (mergeAt u st).1) := by
  unfold mergeAt
  split_ifs with h
  · exact ancClosed_erase_cherry hI ⟨hu, h.1, h.2.1⟩
  · exact hI

/-- A merge keeps the represented function. -/
theorem mergeAt_represents [DecidableEq A] {K : Scheme X} {φ : X → A} {u : Label}
    {st : Finset Label × (Label → A)} (hI : AncClosed (· ∈ st.1)) (hu : u ∈ st.1)
    (hrep : Represents K φ st.1 st.2) : Represents K φ (mergeAt u st).1 (mergeAt u st).2 := by
  unfold mergeAt
  split_ifs with h
  · have hI' := ancClosed_erase_cherry hI ⟨hu, h.1, h.2.1⟩
    have hL0 : (false :: u) ∈ leavesOf st.1 := (mem_leavesOf hI).2 ⟨h.1, Or.inr hu⟩
    have hL1 : (true :: u) ∈ leavesOf st.1 := (mem_leavesOf hI).2 ⟨h.2.1, Or.inr hu⟩
    intro l hl x hx
    have hL := (mem_leavesOf hI').1 hl
    show φ x = Function.update st.2 u (st.2 (false :: u)) l
    by_cases hlu : l = u
    · rw [hlu, upd_self]
      rw [hlu] at hx
      rcases (K.cell_split u x).1 hx with h0 | h1
      · exact hrep _ hL0 x h0
      · exact (hrep _ hL1 x h1).trans h.2.2.symm
    · rw [upd_ne hlu]
      refine hrep l ((mem_leavesOf hI).2 ⟨fun h' => hL.1 (Finset.mem_erase.2 ⟨hlu, h'⟩), ?_⟩) x hx
      rcases hL.2 with h0 | hp
      · exact Or.inl h0
      · refine Or.inr ?_
        change parent l ∈ st.1.erase u at hp
        exact (Finset.mem_erase.1 hp).2
  · exact hrep

/-- If no cherry strictly below `u` has equal leaf values, none at or below `u` has after the test at `u`. -/
theorem mergeAt_noCherry [DecidableEq A] {u : Label} {st : Finset Label × (Label → A)}
    (hreg : ∀ v, v ≠ u → AncOrSelf u v → IsCherry st.1 v → st.2 (false :: v) ≠ st.2 (true :: v))
    {w : Label} (huw : AncOrSelf u w) (hw : IsCherry (mergeAt u st).1 w) :
    (mergeAt u st).2 (false :: w) ≠ (mergeAt u st).2 (true :: w) := by
  unfold mergeAt at hw ⊢
  split_ifs at hw ⊢ with hm
  · have hw' : w ∈ st.1.erase u ∧ (false :: w) ∉ st.1.erase u ∧ (true :: w) ∉ st.1.erase u := hw
    have hwu : w ≠ u := (Finset.mem_erase.1 hw'.1).1
    have hlen := huw.1
    have hc : ∀ b : Bool, (b :: w) ≠ u := fun b e => by
      have he : w.length + 1 = u.length := congrArg List.length e
      omega
    have hcw : IsCherry st.1 w := ⟨(Finset.mem_erase.1 hw'.1).2,
      fun h => hw'.2.1 (Finset.mem_erase.2 ⟨hc false, h⟩),
      fun h => hw'.2.2 (Finset.mem_erase.2 ⟨hc true, h⟩)⟩
    show Function.update st.2 u (st.2 (false :: u)) (false :: w) ≠
      Function.update st.2 u (st.2 (false :: u)) (true :: w)
    rw [upd_ne (hc false), upd_ne (hc true)]
    exact hreg w hwu huw hcw
  · by_cases hwu : w = u
    · rw [hwu] at hw ⊢
      exact fun he => hm ⟨hw.2.1, hw.2.2, he⟩
    · exact hreg w hwu huw hw

/-- The call at `u` with `n` levels only removes internal nodes: `(minimiseAt n u st).1 ⊆ st.1`. -/
theorem minimiseAt_sub [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), (minimiseAt n u st).1 ⊆ st.1
  | 0, _, st => canonical_subset_refl_aux st.1
  | n + 1, u, st => by
    rw [minimiseAt_succ]
    split_ifs
    · exact canonical_subset_trans_aux (mergeAt_sub u _)
        (canonical_subset_trans_aux (minimiseAt_sub n (true :: u) _) (minimiseAt_sub n (false :: u) st))
    · exact canonical_subset_refl_aux st.1

/-- The call at `u` changes nothing outside the subtree at `u`. -/
theorem minimiseAt_frame [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) (v : Label), ¬ AncOrSelf u v →
      (v ∈ (minimiseAt n u st).1 ↔ v ∈ st.1) ∧ (minimiseAt n u st).2 v = st.2 v
  | 0, _, _, _, _ => ⟨Iff.rfl, rfl⟩
  | n + 1, u, st, v, hv => by
    rw [minimiseAt_succ]
    split_ifs
    · have hvu : v ≠ u := fun e => hv (by rw [e]; exact ancOrSelf_refl u)
      have h1 := minimiseAt_frame n (false :: u) st v
        (fun h => hv (ancOrSelf_trans (ancOrSelf_child false u) h))
      have h2 := minimiseAt_frame n (true :: u) (minimiseAt n (false :: u) st) v
        (fun h => hv (ancOrSelf_trans (ancOrSelf_child true u) h))
      have h3 := mergeAt_frame (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)) hvu
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
    · exact ⟨Iff.rfl, rfl⟩

/-- The surviving internal nodes keep their values. -/
theorem minimiseAt_vals [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) (w : Label),
      w ∈ (minimiseAt n u st).1 → (minimiseAt n u st).2 w = st.2 w
  | 0, _, _, _, _ => rfl
  | n + 1, u, st, w, hw => by
    rw [minimiseAt_succ] at hw ⊢
    split_ifs at hw ⊢
    · have h3 := mergeAt_vals _ hw
      have hw2 := mergeAt_sub u _ hw
      have h2 := minimiseAt_vals n (true :: u) _ w hw2
      have h1 := minimiseAt_vals n (false :: u) st w (minimiseAt_sub n (true :: u) _ hw2)
      exact h3.trans (h2.trans h1)
    · rfl

/-- If the internal-node set `st.1` is ancestor-closed, so is the internal-node set of `minimiseAt n u st`. -/
theorem minimiseAt_ancClosed [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      AncClosed (· ∈ (minimiseAt n u st).1)
  | 0, _, _, h => h
  | n + 1, u, st, h => by
    rw [minimiseAt_succ]
    split_ifs with hu
    · have h1 := minimiseAt_ancClosed n (false :: u) st h
      have h2 := minimiseAt_ancClosed n (true :: u) _ h1
      have f1 := (minimiseAt_frame n (false :: u) st u (not_anc_child false u)).1
      have f2 := (minimiseAt_frame n (true :: u) (minimiseAt n (false :: u) st) u (not_anc_child true u)).1
      exact mergeAt_ancClosed h2 (f2.2 (f1.2 hu))
    · exact h

/-- Every merge keeps the represented function. -/
theorem minimiseAt_represents [DecidableEq A] {K : Scheme X} {φ : X → A} :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      Represents K φ st.1 st.2 → Represents K φ (minimiseAt n u st).1 (minimiseAt n u st).2
  | 0, _, _, _, h => h
  | n + 1, u, st, hI, h => by
    rw [minimiseAt_succ]
    split_ifs with hu
    · have hI1 := minimiseAt_ancClosed n (false :: u) st hI
      have h1 := minimiseAt_represents n (false :: u) st hI h
      have hI2 := minimiseAt_ancClosed n (true :: u) _ hI1
      have h2 := minimiseAt_represents n (true :: u) _ hI1 h1
      have f1 := (minimiseAt_frame n (false :: u) st u (not_anc_child false u)).1
      have f2 := (minimiseAt_frame n (true :: u) (minimiseAt n (false :: u) st) u (not_anc_child true u)).1
      exact mergeAt_represents hI2 (f2.2 (f1.2 hu)) h2
    · exact h

/-- **The post-order pass.** With enough levels of recursion, after the call at `u` no cherry at or below `u` has
equal leaf values: at the test of a cherry both recursive calls had returned, and nothing below it changes later. -/
theorem minimiseAt_noCherry [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      (∀ w ∈ st.1, AncOrSelf u w → w.length < u.length + n) →
      ∀ w, AncOrSelf u w → IsCherry (minimiseAt n u st).1 w →
        (minimiseAt n u st).2 (false :: w) ≠ (minimiseAt n u st).2 (true :: w)
  | 0, u, st, _, hn, w, huw, hw => by
    exfalso
    have h1 := hn w hw.1 huw
    have h2 := huw.1
    omega
  | n + 1, u, st, hI, hn, w, huw, hw => by
    rw [minimiseAt_succ] at hw ⊢
    split_ifs at hw ⊢ with hu
    · have hI1 := minimiseAt_ancClosed n (false :: u) st hI
      have hsub1 := minimiseAt_sub n (false :: u) st
      have hL := minimiseAt_noCherry n (false :: u) st hI (fun v hv huv => by
        have h1 := hn v hv (ancOrSelf_trans (ancOrSelf_child false u) huv)
        have h2 : (false :: u).length = u.length + 1 := rfl
        omega)
      have hR := minimiseAt_noCherry n (true :: u) (minimiseAt n (false :: u) st) hI1 (fun v hv huv => by
        have h1 := hn v (hsub1 hv) (ancOrSelf_trans (ancOrSelf_child true u) huv)
        have h2 : (true :: u).length = u.length + 1 := rfl
        omega)
      refine mergeAt_noCherry (fun v hvu huv hc => ?_) huw hw
      rcases below_cases huv with e | hv | hv
      · exact absurd e hvu
      · -- the left subtree is untouched by the call on the right
        have fr : ∀ y, AncOrSelf (false :: u) y →
            (y ∈ (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)).1 ↔
              y ∈ (minimiseAt n (false :: u) st).1) ∧
            (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)).2 y =
              (minimiseAt n (false :: u) st).2 y :=
          fun y hy => minimiseAt_frame n (true :: u) _ y (fun h => not_anc_both hy h)
        have hvf := fr v hv
        have hv0 := fr (false :: v) (ancOrSelf_trans hv (ancOrSelf_child false v))
        have hv1 := fr (true :: v) (ancOrSelf_trans hv (ancOrSelf_child true v))
        rw [hv0.2, hv1.2]
        exact hL v hv ⟨hvf.1.1 hc.1, fun h => hc.2.1 (hv0.1.2 h), fun h => hc.2.2 (hv1.1.2 h)⟩
      · exact hR v hv hc
    · -- `u` is a leaf: nothing at or below it is split
      exfalso
      have h := hI u.length w hw.1
      change truncate u.length w ∈ st.1 at h
      rw [huw.2] at h
      exact hu h

/-- **Thm-Canonical (iii), pointer form.** For every MRP `(I, f)` representing `φ` (in either form), MinimiseLeaves
returns the internal-node set `𝒩(φ)` of `s*(φ)` with the values of `φ` on its leaves, and leaves the values of the
surviving internal nodes as they were; its internal nodes are among the old ones. -/
theorem thm_canonical_iii [DecidableEq A] {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A}
    (hI : AncClosed (· ∈ I)) (hrep : Represents K φ I f) :
    (∀ u, u ∈ (minimiseLeaves I f).1 ↔ NSet K φ u) ∧
      Represents K φ (minimiseLeaves I f).1 (minimiseLeaves I f).2 ∧
      (∀ u ∈ (minimiseLeaves I f).1, (minimiseLeaves I f).2 u = f u) ∧ (minimiseLeaves I f).1 ⊆ I := by
  unfold minimiseLeaves
  have hI' := minimiseAt_ancClosed (I.sup List.length + 1) [] (I, f) hI
  have hrep' := minimiseAt_represents (K := K) (φ := φ) (I.sup List.length + 1) [] (I, f) hI hrep
  have hnc := minimiseAt_noCherry (I.sup List.length + 1) [] (I, f) hI (fun w hw _ => by
    have hw' : w ∈ I := hw
    have h1 : w.length ≤ I.sup List.length := by
      first
      | exact Finset.le_sup (f := List.length) hw'
      | exact Finset.le_sup hw'
    show w.length < 0 + (I.sup List.length + 1)
    omega)
  refine ⟨terminal_eq_canonical K hI' (fun l hl => constOn_of_represents hrep' hl) ?_, hrep',
    minimiseAt_vals _ [] (I, f), minimiseAt_sub _ [] (I, f)⟩
  rintro u hu ⟨a, ha0, ha1⟩
  have hL0 : (false :: u) ∈ leavesOf (minimiseAt (I.sup List.length + 1) [] (I, f)).1 :=
    (mem_leavesOf hI').2 ⟨hu.2.1, Or.inr hu.1⟩
  have hL1 : (true :: u) ∈ leavesOf (minimiseAt (I.sup List.length + 1) [] (I, f)).1 :=
    (mem_leavesOf hI').2 ⟨hu.2.2, Or.inr hu.1⟩
  obtain ⟨x0, hx0⟩ := K.cell_nonempty (false :: u)
  obtain ⟨x1, hx1⟩ := K.cell_nonempty (true :: u)
  refine hnc u (ancOrSelf_nil u) hu ?_
  rw [← hrep' _ hL0 x0 hx0, ← hrep' _ hL1 x1 hx1, ha0 x0 hx0, ha1 x1 hx1]

/-- **Thm-Canonical (iii), uniqueness.** Two MRPs representing one function have the same canonical shape and the
same leaf values. -/
theorem canonical_unique [DecidableEq A] {K : Scheme X} {φ : X → A} {I J : Finset Label} {f g : Label → A}
    (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J)) (hf : Represents K φ I f) (hg : Represents K φ J g) :
    (minimiseLeaves I f).1 = (minimiseLeaves J g).1 ∧
      ∀ l ∈ leavesOf (minimiseLeaves I f).1, (minimiseLeaves I f).2 l = (minimiseLeaves J g).2 l := by
  obtain ⟨hN1, hR1, -, -⟩ := thm_canonical_iii hI hf
  obtain ⟨hN2, hR2, -, -⟩ := thm_canonical_iii hJ hg
  have heq : (minimiseLeaves I f).1 = (minimiseLeaves J g).1 := by
    ext u
    exact (hN1 u).trans (hN2 u).symm
  refine ⟨heq, fun l hl => ?_⟩
  have hl' : l ∈ leavesOf (minimiseLeaves J g).1 := by
    rw [← heq]
    exact hl
  obtain ⟨x, hx⟩ := K.cell_nonempty l
  exact (hR1 l hl x hx).symm.trans (hR2 l hl' x hx)

/-! ### Prop-Transform (v) -/

/-- MRPTransform represents `τ ∘ φ` (Prop-Transform (i), used for (v)). -/
theorem transform_represents {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A} (τ : A → B)
    (hrep : Represents K φ I f) : Represents K (fun x => τ (φ x)) I (fun u => τ (f u)) :=
  fun l hl x hx => congrArg τ (hrep l hl x hx)

/-- **Prop-Transform (v).** Up to the values at internal nodes,
`MinimiseLeaves(MRPTransform(f, τ)) = MinimiseLeaves(MRPTransform(MinimiseLeaves(f), τ))`: the same internal-node set
and the same leaf values. -/
theorem prop_transform_v [DecidableEq A] [DecidableEq B] {K : Scheme X} {φ : X → A} {I : Finset Label}
    {f : Label → A} (τ : A → B) (hI : AncClosed (· ∈ I)) (hrep : Represents K φ I f) :
    (minimiseLeaves I (fun u => τ (f u))).1 =
        (minimiseLeaves (minimiseLeaves I f).1 (fun u => τ ((minimiseLeaves I f).2 u))).1 ∧
      ∀ l ∈ leavesOf (minimiseLeaves I (fun u => τ (f u))).1,
        (minimiseLeaves I (fun u => τ (f u))).2 l =
          (minimiseLeaves (minimiseLeaves I f).1 (fun u => τ ((minimiseLeaves I f).2 u))).2 l := by
  obtain ⟨hN, hR, -, -⟩ := thm_canonical_iii hI hrep
  have hI' : AncClosed (· ∈ (minimiseLeaves I f).1) := by
    intro k u hu
    change u ∈ (minimiseLeaves I f).1 at hu
    show truncate k u ∈ (minimiseLeaves I f).1
    rw [hN] at hu ⊢
    exact nset_ancClosed K φ k u hu
  exact canonical_unique hI hI' (transform_represents τ hrep) (transform_represents τ hR)

/-- **Prop-Transform (v), injective maps.** If `τ` is injective, MRPTransform maps a canonical MRP (internal-node set
`𝒩` of the function it represents) to a canonical MRP. -/
theorem prop_transform_v_inj {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A} {τ : A → B}
    (hτ : Function.Injective τ) (hrep : Represents K φ I f) (hcan : ∀ u, u ∈ I ↔ NSet K φ u) :
    Represents K (fun x => τ (φ x)) I (fun u => τ (f u)) ∧ ∀ u, u ∈ I ↔ NSet K (fun x => τ (φ x)) u := by
  have hc : ∀ u, ConstOn K (fun x => τ (φ x)) u ↔ ConstOn K φ u := fun u =>
    ⟨fun h x hx y hy => hτ (h x hx y hy), fun h x hx y hy => congrArg τ (h x hx y hy)⟩
  exact ⟨transform_represents τ hrep,
    fun u => (hcan u).trans ⟨fun h h' => h ((hc u).1 h'), fun h h' => h ((hc u).2 h')⟩⟩

/-! ### MinimiseLeaves, leaf-list form: the stack pass -/

/-- Pushing `q` onto the empty stack gives the stack `[q]`. -/
theorem reduce_nil [DecidableEq A] (q : Label × A) : stackReduce q [] = [q] := by
  first
  | rfl
  | exact stackReduce.eq_1 q
  | simp only [stackReduce]

/-- Pushing `q` onto `p :: S` gives the result of pushing `(parent q.1, q.2)` onto `S` when `SibEq p q`, and
`q :: p :: S` otherwise. -/
theorem reduce_cons [DecidableEq A] (q p : Label × A) (S : List (Label × A)) :
    stackReduce q (p :: S) = if SibEq p q then stackReduce (parent q.1, q.2) S else q :: p :: S := by
  first
  | rfl
  | exact stackReduce.eq_2 q p S
  | simp only [stackReduce]

/-- The stack pass with no input left returns the stack `S` unchanged. -/
theorem pass_nil [DecidableEq A] (S : List (Label × A)) : stackPass S [] = S := by
  first
  | rfl
  | exact stackPass.eq_1 S
  | simp only [stackPass]

/-- The stack pass from `S` over `x :: xs` is the stack pass from `stackReduce x S` over `xs`. -/
theorem pass_cons [DecidableEq A] (S : List (Label × A)) (x : Label × A) (xs : List (Label × A)) :
    stackPass S (x :: xs) = stackPass (stackReduce x S) xs := by
  first
  | rfl
  | exact stackPass.eq_2 S x xs
  | simp only [stackPass]

/-- No entry `q` satisfies `SibEq q q`. -/
theorem not_sibEq_self (q : Label × A) : ¬ SibEq q q := by
  rintro ⟨h1, h2, -⟩
  have e : (false :: parent q.1 : Label) = true :: parent q.1 := h1.symm.trans h2
  first
  | exact absurd (List.cons.inj e).1 (by decide)
  | cases e
  | (simp at e; done)

/-- An entry `p` at `false :: u` and an entry `q` at `true :: u` with equal values satisfy `SibEq p q`. -/
theorem sibEq_of {u : Label} {p q : Label × A} (hp : p.1 = false :: u) (hq : q.1 = true :: u)
    (hv : p.2 = q.2) : SibEq p q := by
  have hpar : parent q.1 = u := congrArg parent hq
  exact ⟨hp.trans (congrArg (List.cons false) hpar.symm), hq.trans (congrArg (List.cons true) hpar.symm), hv⟩

/-- If `SibEq p q`, the label of `p` is strictly left of the label of `q`. -/
theorem sibEq_strictLeft {p q : Label × A} (h : SibEq p q) : IsStrictLeftOf p.1 q.1 := by
  have e := PropBlock.left_strictLeft_right (parent q.1)
  rw [← h.1, ← h.2.1] at e
  exact e

/-- Nothing lies strictly between two siblings in the left-right order without meeting one of them. -/
theorem sib_adjacent {a c : Label × A} {b : Label} (h : SibEq a c) (h1 : IsStrictLeftOf a.1 b)
    (h2 : IsStrictLeftOf b c.1) : False := by
  have hw : AncOrSelf (parent c.1) b :=
    ancOrSelf_between h1 h2 (anc_of_eq_cons h.1) (anc_of_eq_cons h.2.1)
  rcases below_cases hw with e | hb | hb
  · exact (strictLeft_not_nested h2).1 (by rw [e]; exact anc_of_eq_cons h.2.1)
  · rw [← h.1] at hb
    exact (strictLeft_not_nested h1).1 hb
  · rw [← h.2.1] at hb
    exact (strictLeft_not_nested h2).2 hb

/-- A node left of `uL` is left of `u`. -/
theorem strictLeft_parent_of_left {r a u : Label} (ha : a = false :: u) (h : IsStrictLeftOf r a) :
    IsStrictLeftOf r u := by
  subst ha
  refine strictLeft_of_ext_left h (ancOrSelf_child false u) (fun hur => ?_)
  rcases below_cases hur with e | hb | hb
  · rw [e] at h
    exact (strictLeft_not_nested h).1 (ancOrSelf_child false u)
  · exact (strictLeft_not_nested h).2 hb
  · exact leftRight_asymm h
      (PropBlock.strictLeft_of_ancOrSelf (PropBlock.left_strictLeft_right u) (ancOrSelf_refl _) hb)

/-- A node right of `uR` is right of `u`. -/
theorem strictLeft_parent_of_right {a u r : Label} (ha : a = true :: u) (h : IsStrictLeftOf a r) :
    IsStrictLeftOf u r := by
  subst ha
  refine strictLeft_of_ext_right (ancOrSelf_child true u) h (fun hur => ?_)
  rcases below_cases hur with e | hb | hb
  · rw [e] at h
    exact (strictLeft_not_nested h).2 (ancOrSelf_child true u)
  · exact leftRight_asymm h
      (PropBlock.strictLeft_of_ancOrSelf (PropBlock.left_strictLeft_right u) hb (ancOrSelf_refl _))
  · exact (strictLeft_not_nested h).1 hb

/-- If the stack `p :: S` satisfies the invariants `StackInv K φ P xs`, so does its tail `S`. -/
theorem StackInv.tail {K : Scheme X} {φ : X → A} {P : A → Prop} {xs : List (Label × A)} {p : Label × A}
    {S : List (Label × A)} (h : StackInv K φ P xs (p :: S)) : StackInv K φ P xs S :=
  ⟨(canonical_pairwise_cons_aux h.sorted).2, fun p' hp' => h.val p' (canonical_mem_tail_aux _ hp'),
    fun p' hp' => h.pval p' (canonical_mem_tail_aux _ hp'),
    fun p' hp' => h.right p' (canonical_mem_tail_aux _ hp'),
    fun p1 hp1 p2 hp2 => h.nosib p1 (canonical_mem_tail_aux _ hp1) p2 (canonical_mem_tail_aux _ hp2)⟩

/-- **One push and its while loop keep the invariants**, and every node at or below the pushed entry or an old entry
lies at or below a new entry. -/
theorem reduce_spec [DecidableEq A] {K : Scheme X} {φ : X → A} {P : A → Prop} {xs : List (Label × A)} :
    ∀ (S : List (Label × A)) (q : Label × A), StackInv K φ P xs S → (∀ p ∈ S, IsStrictLeftOf p.1 q.1) →
      (∀ x ∈ K.cell q.1, φ x = q.2) → P q.2 → (∀ r ∈ xs, IsStrictLeftOf q.1 r.1) →
      StackInv K φ P xs (stackReduce q S) ∧
        ∀ l, (AncOrSelf q.1 l ∨ ∃ p ∈ S, AncOrSelf p.1 l) → ∃ p ∈ stackReduce q S, AncOrSelf p.1 l
  | [], q, _, _, hv, hq, hr => by
    rw [reduce_nil]
    refine ⟨⟨canonical_pairwise_cons_mk_aux (fun _ h => (canonical_not_mem_nil_aux h).elim) List.Pairwise.nil,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp p' hp' => ?_⟩, ?_⟩
    · rw [canonical_mem_singleton_aux hp]
      exact hv
    · rw [canonical_mem_singleton_aux hp]
      exact hq
    · rw [canonical_mem_singleton_aux hp]
      exact hr
    · rw [canonical_mem_singleton_aux hp, canonical_mem_singleton_aux hp']
      exact not_sibEq_self q
    · rintro l (h | ⟨p, hp, -⟩)
      · exact ⟨q, canonical_mem_head_aux q [], h⟩
      · exact (canonical_not_mem_nil_aux hp).elim
  | p :: S, q, hI, hqS, hv, hq, hr => by
    rw [reduce_cons]
    have hpS := canonical_pairwise_cons_aux hI.sorted
    split_ifs with hsib
    · -- reduce: `(uL, y), (uR, y)` become `(u, y)`, and the loop goes on
      obtain ⟨hp1, hq1, hpq⟩ := hsib
      have ih := reduce_spec S (parent q.1, q.2) hI.tail
        (fun p' hp' => strictLeft_parent_of_left hp1 (hpS.1 p' hp'))
        (fun x (hx : x ∈ K.cell (parent q.1)) => by
          rcases (K.cell_split (parent q.1) x).1 hx with h | h
          · rw [← hp1] at h
            exact (hI.val p (canonical_mem_head_aux p S) x h).trans hpq
          · rw [← hq1] at h
            exact hv x h)
        hq (fun r hr' => strictLeft_parent_of_right hq1 (hr r hr'))
      refine ⟨ih.1, fun l hl => ih.2 l ?_⟩
      rcases hl with h | ⟨p', hp', h⟩
      · exact Or.inl (ancOrSelf_trans (anc_of_eq_cons hq1) h)
      · rcases canonical_mem_cons_aux hp' with rfl | hp''
        · exact Or.inl (ancOrSelf_trans (anc_of_eq_cons hp1) h)
        · exact Or.inr ⟨p', hp'', h⟩
    · -- the loop stops: the top pair is not reducible
      have hsorted : (q :: p :: S).Pairwise (fun a b => IsStrictLeftOf b.1 a.1) :=
        canonical_pairwise_cons_mk_aux hqS hI.sorted
      refine ⟨⟨hsorted, fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' => ?_, fun p1 hp1 p2 hp2 hs => ?_⟩, ?_⟩
      · rcases canonical_mem_cons_aux hp' with rfl | hp''
        · exact hv
        · exact hI.val p' hp''
      · rcases canonical_mem_cons_aux hp' with rfl | hp''
        · exact hq
        · exact hI.pval p' hp''
      · rcases canonical_mem_cons_aux hp' with rfl | hp''
        · exact hr
        · exact hI.right p' hp''
      · rcases canonical_mem_cons_aux hp1 with rfl | hp1'
        · rcases canonical_mem_cons_aux hp2 with rfl | hp2'
          · exact not_sibEq_self _ hs
          · -- the top is right of everything below it, so it is no left sibling
            exact leftRight_asymm (hqS p2 hp2') (sibEq_strictLeft hs)
        · rcases canonical_mem_cons_aux hp2 with rfl | hp2'
          · rcases canonical_mem_cons_aux hp1' with rfl | hp1''
            · exact hsib hs
            · -- a left sibling of the top lower in the stack would have `p` strictly between them
              exact sib_adjacent hs (hpS.1 p1 hp1'') (hqS p (canonical_mem_head_aux p S))
          · exact hI.nosib p1 hp1' p2 hp2' hs
      · rintro l (h | ⟨p', hp', h⟩)
        · exact ⟨q, canonical_mem_head_aux q (p :: S), h⟩
        · exact ⟨p', canonical_mem_tail_aux q hp', h⟩

/-- **The stack pass keeps the invariants**, and every input leaf lies at or below an entry of the final stack. -/
theorem pass_spec [DecidableEq A] {K : Scheme X} {φ : X → A} {P : A → Prop} :
    ∀ (xs S : List (Label × A)), xs.Pairwise (fun p q => IsStrictLeftOf p.1 q.1) →
      (∀ r ∈ xs, ∀ x ∈ K.cell r.1, φ x = r.2) → (∀ r ∈ xs, P r.2) → StackInv K φ P xs S →
      StackInv K φ P [] (stackPass S xs) ∧
        ∀ l, ((∃ p ∈ S, AncOrSelf p.1 l) ∨ ∃ r ∈ xs, AncOrSelf r.1 l) → ∃ p ∈ stackPass S xs, AncOrSelf p.1 l
  | [], S, _, _, _, hI => by
    rw [pass_nil]
    refine ⟨⟨hI.sorted, hI.val, hI.pval, fun _ _ r hr => (canonical_not_mem_nil_aux hr).elim, hI.nosib⟩, ?_⟩
    rintro l (h | ⟨r, hr, -⟩)
    · exact h
    · exact (canonical_not_mem_nil_aux hr).elim
  | x :: xs, S, hsort, hval, hP, hI => by
    rw [pass_cons]
    have hs := canonical_pairwise_cons_aux hsort
    have hR := reduce_spec (xs := xs) S x ⟨hI.sorted, hI.val, hI.pval,
      fun p hp r hr => hI.right p hp r (canonical_mem_tail_aux x hr), hI.nosib⟩
      (fun p hp => hI.right p hp x (canonical_mem_head_aux x xs)) (hval x (canonical_mem_head_aux x xs))
      (hP x (canonical_mem_head_aux x xs)) hs.1
    have ih := pass_spec xs (stackReduce x S) hs.2 (fun r hr => hval r (canonical_mem_tail_aux x hr))
      (fun r hr => hP r (canonical_mem_tail_aux x hr)) hR.1
    refine ⟨ih.1, fun l hl => ih.2 l ?_⟩
    rcases hl with ⟨p, hp, hpl⟩ | ⟨r, hr, hrl⟩
    · exact Or.inl (hR.2 l (Or.inr ⟨p, hp, hpl⟩))
    · rcases canonical_mem_cons_aux hr with rfl | hr'
      · exact Or.inl (hR.2 l (Or.inl hrl))
      · exact Or.inr ⟨r, hr', hrl⟩

/-! ### The paving `s_F` of the final stack -/

/-- In a list pairwise related by `R`, any two members `a` and `b` satisfy `a = b`, `R a b` or `R b a`. -/
theorem stack_pairwise_or {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | [], _, _, ha, _, _ => (canonical_not_mem_nil_aux ha).elim
  | h :: t, hp, a, ha, b, hb => by
    have hp' := canonical_pairwise_cons_aux hp
    rcases canonical_mem_cons_aux ha with rfl | ha'
    · rcases canonical_mem_cons_aux hb with rfl | hb'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hp'.1 b hb'))
    · rcases canonical_mem_cons_aux hb with rfl | hb'
      · exact Or.inr (Or.inr (hp'.1 a ha'))
      · exact stack_pairwise_or t hp'.2 a ha' b hb'

/-- Two entries of a sorted stack whose labels are nested are the same entry. -/
theorem entry_eq_of_nested {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1)
    {p p' : Label × A} (hp : p ∈ F) (hp' : p' ∈ F) (h : AncOrSelf p.1 p'.1) : p = p' := by
  rcases stack_pairwise_or F hF p hp p' hp' with e | e | e
  · exact e
  · exact absurd h (strictLeft_not_nested e).2
  · exact absurd h (strictLeft_not_nested e).1

/-- `u ∈ ancSet F` exactly when `u = truncate k p.1` for some entry `p ∈ F` and some `k < p.1.length`. -/
theorem mem_ancSet {F : List (Label × A)} {u : Label} :
    u ∈ ancSet F ↔ ∃ p ∈ F, ∃ k < p.1.length, truncate k p.1 = u := by
  unfold ancSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hu⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [Finset.mem_image] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    exact ⟨p, hp, k, Finset.mem_range.1 hk, rfl⟩
  · rintro ⟨p, hp, k, hk, rfl⟩
    refine ⟨p.1, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · rw [Finset.mem_image]
      exact ⟨k, Finset.mem_range.2 hk, rfl⟩

/-- `ancSet F` is closed under taking ancestors. -/
theorem ancClosed_ancSet (F : List (Label × A)) : AncClosed (· ∈ ancSet F) := by
  intro j v hv
  change v ∈ ancSet F at hv
  show truncate j v ∈ ancSet F
  rw [mem_ancSet] at hv ⊢
  obtain ⟨p, hp, k, hk, rfl⟩ := hv
  exact ⟨p, hp, min j k, by omega, (truncate_truncate j k p.1).symm⟩

/-- Every entry of a sorted stack is a leaf of `s_F`. -/
theorem stack_leaf {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) {p : Label × A}
    (hp : p ∈ F) : p.1 ∈ leavesOf (ancSet F) := by
  have h1 : p.1 ∉ ancSet F := by
    intro h
    rw [mem_ancSet] at h
    obtain ⟨p', hp', k, hk, he⟩ := h
    have hanc : AncOrSelf p.1 p'.1 := by
      rw [← he]
      exact ancOrSelf_truncate k p'.1
    have e := entry_eq_of_nested hF hp hp' hanc
    have hl := congrArg List.length he
    rw [truncate_length] at hl
    have h4 : p.1.length = p'.1.length := by rw [e]
    omega
  have h2 : p.1 = [] ∨ parent p.1 ∈ ancSet F := by
    cases hq : p.1 with
    | nil => exact Or.inl rfl
    | cons b w =>
      refine Or.inr ?_
      rw [mem_ancSet]
      have hlen : p.1.length = w.length + 1 := congrArg List.length hq
      exact ⟨p, hp, w.length, by omega, (congrArg (truncate w.length) hq).trans (truncate_length_cons b w)⟩
  exact (mem_leavesOf (ancClosed_ancSet F)).2 ⟨h1, h2⟩

/-- A leaf of `s_F` nested with an entry is that entry: the other leaves (the gaps) are disjoint from every entry. -/
theorem stack_leaf_eq {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) {l : Label}
    (hl : l ∈ leavesOf (ancSet F)) {p : Label × A} (hp : p ∈ F) (h : AncOrSelf l p.1 ∨ AncOrSelf p.1 l) :
    l = p.1 := by
  have hL := (mem_leavesOf (ancClosed_ancSet F)).1 hl
  by_cases hne : l = p.1
  · exact hne
  exfalso
  rcases h with h | h
  · apply hL.1
    show l ∈ ancSet F
    rw [mem_ancSet]
    exact ⟨p, hp, l.length, SparseUnion.length_lt_of_below ⟨h, hne⟩, h.2⟩
  · have hlt : p.1.length < l.length := SparseUnion.length_lt_of_below ⟨h, fun e => hne e.symm⟩
    rcases hL.2 with h0 | hpar
    · rw [h0] at hlt
      first
      | (simp at hlt; done)
      | (have hlt' : p.1.length < 0 := hlt
         omega)
    · change parent l ∈ ancSet F at hpar
      rw [mem_ancSet] at hpar
      obtain ⟨p', hp', k, hk, he⟩ := hpar
      have h1 : AncOrSelf p.1 (parent l) := SparseUnion.ancOrSelf_parent_of_below ⟨h, fun e => hne e.symm⟩
      have h2 : AncOrSelf (parent l) p'.1 := by
        rw [← he]
        exact ancOrSelf_truncate k p'.1
      have e := entry_eq_of_nested hF hp hp' (ancOrSelf_trans h1 h2)
      have hl2 := congrArg List.length he
      rw [truncate_length] at hl2
      have h3 := h1.1
      have h4 : p.1.length = p'.1.length := by rw [e]
      omega

/-- **The final stack is canonical.** Let `F` be a sorted stack, `φ` the entry's value on each entry's cell, no two
entries siblings of equal value, and `φ` constant on each gap of `s_F` with a value that is no stored value. Then
`I(s_F) = 𝒩(φ)`: every cherry of `s_F` has an entry as one child, and as the other an entry of another value or a
gap (Lem-Terminal). -/
theorem stack_canonical {K : Scheme X} {φ : X → A} {F : List (Label × A)}
    (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) (hval : ∀ p ∈ F, ∀ x ∈ K.cell p.1, φ x = p.2)
    (hno : ∀ p ∈ F, ∀ p' ∈ F, ¬ SibEq p p')
    (hgap : ∀ l ∈ leavesOf (ancSet F), (∀ p ∈ F, p.1 ≠ l) →
      ∃ a, (∀ x ∈ K.cell l, φ x = a) ∧ ∀ p ∈ F, a ≠ p.2) :
    ∀ u, u ∈ ancSet F ↔ NSet K φ u := by
  classical
  have hI := ancClosed_ancSet F
  refine terminal_eq_canonical K hI (fun l hl => ?_) ?_
  · -- `φ` is constant on every leaf: an entry carries its value, a gap a value of its own
    by_cases hex : ∃ p ∈ F, p.1 = l
    · obtain ⟨p, hp, rfl⟩ := hex
      intro x hx y hy
      rw [hval p hp x hx, hval p hp y hy]
    · have hex' : ∀ p ∈ F, p.1 ≠ l := fun p hp e => hex ⟨p, hp, e⟩
      obtain ⟨a, ha, -⟩ := hgap l hl hex'
      intro x hx y hy
      rw [ha x hx, ha y hy]
  · -- no cherry carries one value on both leaves
    rintro u hu ⟨a, ha0, ha1⟩
    obtain ⟨p, hp, k, hk, hpk⟩ := mem_ancSet.1 hu.1
    obtain ⟨b, hb⟩ := truncate_succ_of_lt hk
    rw [hpk] at hb
    have hul := congrArg List.length hpk
    rw [truncate_length] at hul
    -- the child of `u` towards the entry `p` is `p` itself
    have hbp : b :: u = p.1 := by
      by_cases hne : b :: u = p.1
      · exact hne
      exfalso
      have hanc : AncOrSelf (b :: u) p.1 := by
        rw [← hb]
        exact ancOrSelf_truncate (k + 1) p.1
      have hlt := SparseUnion.length_lt_of_below ⟨hanc, hne⟩
      have h5 : (b :: u).length = u.length + 1 := rfl
      have hmem : b :: u ∈ ancSet F := mem_ancSet.2 ⟨p, hp, k + 1, by omega, hb⟩
      cases b
      · exact hu.2.1 hmem
      · exact hu.2.2 hmem
    cases b
    · obtain ⟨x1, hx1⟩ := K.cell_nonempty (false :: u)
      have hpa : p.2 = a := (hval p hp x1 (by rw [← hbp]; exact hx1)).symm.trans (ha0 x1 hx1)
      have hL2 : (true :: u) ∈ leavesOf (ancSet F) := (mem_leavesOf hI).2 ⟨hu.2.2, Or.inr hu.1⟩
      obtain ⟨x2, hx2⟩ := K.cell_nonempty (true :: u)
      by_cases hex : ∃ p' ∈ F, p'.1 = true :: u
      · obtain ⟨p', hp', hp'1⟩ := hex
        have hpa' : p'.2 = a := (hval p' hp' x2 (by rw [hp'1]; exact hx2)).symm.trans (ha1 x2 hx2)
        exact hno p hp p' hp' (sibEq_of hbp.symm hp'1 (hpa.trans hpa'.symm))
      · have hex' : ∀ p' ∈ F, p'.1 ≠ true :: u := fun p' hp' e => hex ⟨p', hp', e⟩
        obtain ⟨a', ha', hne⟩ := hgap _ hL2 hex'
        exact hne p hp ((ha' x2 hx2).symm.trans ((ha1 x2 hx2).trans hpa.symm))
    · obtain ⟨x1, hx1⟩ := K.cell_nonempty (true :: u)
      have hpa : p.2 = a := (hval p hp x1 (by rw [← hbp]; exact hx1)).symm.trans (ha1 x1 hx1)
      have hL2 : (false :: u) ∈ leavesOf (ancSet F) := (mem_leavesOf hI).2 ⟨hu.2.1, Or.inr hu.1⟩
      obtain ⟨x2, hx2⟩ := K.cell_nonempty (false :: u)
      by_cases hex : ∃ p' ∈ F, p'.1 = false :: u
      · obtain ⟨p', hp', hp'1⟩ := hex
        have hpa' : p'.2 = a := (hval p' hp' x2 (by rw [hp'1]; exact hx2)).symm.trans (ha0 x2 hx2)
        exact hno p' hp' p hp (sibEq_of hp'1 hbp.symm (hpa'.trans hpa.symm))
      · have hex' : ∀ p' ∈ F, p'.1 ≠ false :: u := fun p' hp' e => hex ⟨p', hp', e⟩
        obtain ⟨a', ha', hne⟩ := hgap _ hL2 hex'
        exact hne p hp ((ha' x2 hx2).symm.trans ((ha0 x2 hx2).trans hpa.symm))

/-! ### Prop-MinimiseStack -/

/-- **Prop-MinimiseStack, sparse.** Let `L` be the sorted leaf list of a sparse MRP with background `e` and no stored
value `e`, representing `φ` (`φ` is the stored value on each stored cell and `e` elsewhere in the root box). The stack
pass returns, in strict left-right order, exactly the leaves of `s*(φ)` whose value is not `e`, with their values. -/
theorem prop_minimiseStack_sparse [DecidableEq A] {K : Scheme X} {φ : X → A} {e : A}
    {L : List (Label × A)} (hsort : L.Pairwise fun p q => IsStrictLeftOf p.1 q.1)
    (hne : ∀ r ∈ L, r.2 ≠ e) (hrep : ∀ r ∈ L, ∀ x ∈ K.cell r.1, φ x = r.2)
    (hbg : ∀ x ∈ K.cell [], (∀ r ∈ L, x ∉ K.cell r.1) → φ x = e) :
    (minimiseStack L).Pairwise (fun p q => IsStrictLeftOf p.1 q.1) ∧
      ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧
        ∀ l y, (l, y) ∈ minimiseStack L ↔ l ∈ leavesOf N ∧ (∀ x ∈ K.cell l, φ x = y) ∧ y ≠ e := by
  unfold minimiseStack
  have h0 : StackInv K φ (· ≠ e) L [] :=
    ⟨List.Pairwise.nil, fun _ h => (canonical_not_mem_nil_aux h).elim,
      fun _ h => (canonical_not_mem_nil_aux h).elim, fun _ h => (canonical_not_mem_nil_aux h).elim,
      fun _ h => (canonical_not_mem_nil_aux h).elim⟩
  obtain ⟨hInv, hcov⟩ := pass_spec (K := K) (φ := φ) (P := (· ≠ e)) L [] hsort hrep hne h0
  generalize stackPass [] L = F at hInv hcov ⊢
  have hcov' : ∀ r ∈ L, ∃ p ∈ F, AncOrSelf p.1 r.1 :=
    fun r hr => hcov r.1 (Or.inr ⟨r, hr, ancOrSelf_refl _⟩)
  -- a gap of `s_F` meets no stored cell, so `φ = e` on it
  have hgap : ∀ l ∈ leavesOf (ancSet F), (∀ p ∈ F, p.1 ≠ l) → ∀ x ∈ K.cell l, φ x = e := by
    intro l hl hnot x hx
    refine hbg x (K.mem_of_ancOrSelf (ancOrSelf_nil l) hx) (fun r hr hxr => ?_)
    obtain ⟨p, hp, hpr⟩ := hcov' r hr
    exact hnot p hp
      (stack_leaf_eq hInv.sorted hl hp (K.nested_of_mem hx (K.mem_of_ancOrSelf hpr hxr))).symm
  have hcan := stack_canonical hInv.sorted hInv.val hInv.nosib
    (fun l hl hnot => ⟨e, hgap l hl hnot, fun p hp => Ne.symm (hInv.pval p hp)⟩)
  have hrev : F.reverse.Pairwise (fun p q => IsStrictLeftOf p.1 q.1) :=
    canonical_pairwise_reverse_aux hInv.sorted
  refine ⟨hrev, ancSet F, hcan, fun l y => ?_⟩
  rw [canonical_mem_reverse_aux]
  constructor
  · intro h
    exact ⟨stack_leaf hInv.sorted h, hInv.val _ h, hInv.pval _ h⟩
  · rintro ⟨hl, hly, hye⟩
    obtain ⟨x, hx⟩ := K.cell_nonempty l
    by_cases hex : ∃ p ∈ F, p.1 = l
    · obtain ⟨⟨l', y'⟩, hp, hpl⟩ := hex
      obtain rfl : l' = l := hpl
      have hyy : y' = y := (hInv.val _ hp x hx).symm.trans (hly x hx)
      rw [← hyy]
      exact hp
    · have hex' : ∀ p ∈ F, p.1 ≠ l := fun p hp e => hex ⟨p, hp, e⟩
      exact absurd ((hly x hx).symm.trans (hgap l hl hex' x hx)) hye

/-- **Prop-MinimiseStack, dense.** Let `L` be the sorted leaf list of a dense MRP (its labels are the leaves of a
paving) representing `φ`. The stack pass returns, in strict left-right order, exactly the leaves of `s*(φ)`, with their
values: a dense list leaves no gaps. -/
theorem prop_minimiseStack_dense [DecidableEq A] {K : Scheme X} {φ : X → A} {I : Finset Label}
    {L : List (Label × A)} (hI : AncClosed (· ∈ I)) (hlab : ∀ l, l ∈ leavesOf I ↔ ∃ r ∈ L, r.1 = l)
    (hsort : L.Pairwise fun p q => IsStrictLeftOf p.1 q.1) (hrep : ∀ r ∈ L, ∀ x ∈ K.cell r.1, φ x = r.2) :
    (minimiseStack L).Pairwise (fun p q => IsStrictLeftOf p.1 q.1) ∧
      ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧
        ∀ l y, (l, y) ∈ minimiseStack L ↔ l ∈ leavesOf N ∧ ∀ x ∈ K.cell l, φ x = y := by
  unfold minimiseStack
  have h0 : StackInv K φ (fun _ => True) L [] :=
    ⟨List.Pairwise.nil, fun _ h => (canonical_not_mem_nil_aux h).elim,
      fun _ h => (canonical_not_mem_nil_aux h).elim, fun _ h => (canonical_not_mem_nil_aux h).elim,
      fun _ h => (canonical_not_mem_nil_aux h).elim⟩
  obtain ⟨hInv, hcov⟩ := pass_spec (K := K) (φ := φ) (P := fun _ => True) L [] hsort hrep
    (fun _ _ => trivial) h0
  generalize stackPass [] L = F at hInv hcov ⊢
  have hcov' : ∀ r ∈ L, ∃ p ∈ F, AncOrSelf p.1 r.1 :=
    fun r hr => hcov r.1 (Or.inr ⟨r, hr, ancOrSelf_refl _⟩)
  -- no gaps: a leaf of `s_F` meets a leaf of the input paving, which lies below an entry
  have hfull : ∀ l ∈ leavesOf (ancSet F), ∃ p ∈ F, p.1 = l := by
    intro l hl
    by_cases hex : ∃ p ∈ F, p.1 = l
    · exact hex
    exfalso
    have hnot : ∀ p ∈ F, p.1 ≠ l := fun p hp e => hex ⟨p, hp, e⟩
    have key : ∃ m ∈ leavesOf I, AncOrSelf l m ∨ AncOrSelf m l := by
      by_cases hlI : l ∈ I
      · obtain ⟨x, hx, hlx⟩ := exists_cherry_below hlI
        exact ⟨false :: x, (mem_leavesOf hI).2 ⟨hx.2.1, Or.inr hx.1⟩,
          Or.inl (ancOrSelf_trans hlx (ancOrSelf_child false x))⟩
      · obtain ⟨k, -, hk⟩ := exists_leafOf hI hlI
        exact ⟨truncate k l, (mem_leavesOf hI).2 hk, Or.inr (ancOrSelf_truncate k l)⟩
    obtain ⟨m, hm, hlm⟩ := key
    obtain ⟨r, hr, rfl⟩ := (hlab m).1 hm
    obtain ⟨p, hp, hpr⟩ := hcov' r hr
    have hnest : AncOrSelf l p.1 ∨ AncOrSelf p.1 l := by
      rcases hlm with h | h
      · exact ancOrSelf_comparable h hpr
      · exact Or.inr (ancOrSelf_trans hpr h)
    exact hnot p hp (stack_leaf_eq hInv.sorted hl hp hnest).symm
  have hgap : ∀ l ∈ leavesOf (ancSet F), (∀ p ∈ F, p.1 ≠ l) →
      ∃ a, (∀ x ∈ K.cell l, φ x = a) ∧ ∀ p ∈ F, a ≠ p.2 := by
    intro l hl hnot
    obtain ⟨p, hp, hpl⟩ := hfull l hl
    exact absurd hpl (hnot p hp)
  have hrev : F.reverse.Pairwise (fun p q => IsStrictLeftOf p.1 q.1) :=
    canonical_pairwise_reverse_aux hInv.sorted
  refine ⟨hrev, ancSet F, stack_canonical hInv.sorted hInv.val hInv.nosib hgap, fun l y => ?_⟩
  rw [canonical_mem_reverse_aux]
  constructor
  · intro h
    exact ⟨stack_leaf hInv.sorted h, hInv.val _ h⟩
  · rintro ⟨hl, hly⟩
    obtain ⟨x, hx⟩ := K.cell_nonempty l
    obtain ⟨⟨l', y'⟩, hp, hpl⟩ := hfull l hl
    obtain rfl : l' = l := hpl
    have hyy : y' = y := (hInv.val _ hp x hx).symm.trans (hly x hx)
    rw [← hyy]
    exact hp

end ProveDog.RegularPaving.Canonical

#print axioms ProveDog.RegularPaving.Canonical.Scheme.mem_parent
#print axioms ProveDog.RegularPaving.Canonical.Scheme.mem_of_suffix
#print axioms ProveDog.RegularPaving.Canonical.Scheme.mem_of_ancOrSelf
#print axioms ProveDog.RegularPaving.Canonical.Scheme.nested_of_mem
#print axioms ProveDog.RegularPaving.Canonical.ancOrSelf_nil
#print axioms ProveDog.RegularPaving.Canonical.not_anc_child
#print axioms ProveDog.RegularPaving.Canonical.not_anc_both
#print axioms ProveDog.RegularPaving.Canonical.anc_of_eq_cons
#print axioms ProveDog.RegularPaving.Canonical.below_cases
#print axioms ProveDog.RegularPaving.Canonical.constOn_of_ancOrSelf
#print axioms ProveDog.RegularPaving.Canonical.constOn_of_represents
#print axioms ProveDog.RegularPaving.Canonical.nset_ancClosed
#print axioms ProveDog.RegularPaving.Canonical.nset_subset
#print axioms ProveDog.RegularPaving.Canonical.terminal_eq_canonical
#print axioms ProveDog.RegularPaving.Canonical.thm_canonical_i
#print axioms ProveDog.RegularPaving.Canonical.thm_canonical_ii
#print axioms ProveDog.RegularPaving.Canonical.thm_canonical_ii_min
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_succ
#print axioms ProveDog.RegularPaving.Canonical.upd_self
#print axioms ProveDog.RegularPaving.Canonical.upd_ne
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_sub
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_frame
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_vals
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_ancClosed
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_represents
#print axioms ProveDog.RegularPaving.Canonical.mergeAt_noCherry
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_sub
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_frame
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_vals
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_ancClosed
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_represents
#print axioms ProveDog.RegularPaving.Canonical.minimiseAt_noCherry
#print axioms ProveDog.RegularPaving.Canonical.thm_canonical_iii
#print axioms ProveDog.RegularPaving.Canonical.canonical_unique
#print axioms ProveDog.RegularPaving.Canonical.transform_represents
#print axioms ProveDog.RegularPaving.Canonical.prop_transform_v
#print axioms ProveDog.RegularPaving.Canonical.prop_transform_v_inj
#print axioms ProveDog.RegularPaving.Canonical.reduce_nil
#print axioms ProveDog.RegularPaving.Canonical.reduce_cons
#print axioms ProveDog.RegularPaving.Canonical.pass_nil
#print axioms ProveDog.RegularPaving.Canonical.pass_cons
#print axioms ProveDog.RegularPaving.Canonical.not_sibEq_self
#print axioms ProveDog.RegularPaving.Canonical.sibEq_of
#print axioms ProveDog.RegularPaving.Canonical.sibEq_strictLeft
#print axioms ProveDog.RegularPaving.Canonical.sib_adjacent
#print axioms ProveDog.RegularPaving.Canonical.strictLeft_parent_of_left
#print axioms ProveDog.RegularPaving.Canonical.strictLeft_parent_of_right
#print axioms ProveDog.RegularPaving.Canonical.StackInv.tail
#print axioms ProveDog.RegularPaving.Canonical.reduce_spec
#print axioms ProveDog.RegularPaving.Canonical.pass_spec
#print axioms ProveDog.RegularPaving.Canonical.stack_pairwise_or
#print axioms ProveDog.RegularPaving.Canonical.entry_eq_of_nested
#print axioms ProveDog.RegularPaving.Canonical.mem_ancSet
#print axioms ProveDog.RegularPaving.Canonical.ancClosed_ancSet
#print axioms ProveDog.RegularPaving.Canonical.stack_leaf
#print axioms ProveDog.RegularPaving.Canonical.stack_leaf_eq
#print axioms ProveDog.RegularPaving.Canonical.stack_canonical
#print axioms ProveDog.RegularPaving.Canonical.prop_minimiseStack_sparse
#print axioms ProveDog.RegularPaving.Canonical.prop_minimiseStack_dense
