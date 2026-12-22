/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDog.ProveDog.RegularPaving.Canonical
public import ProveDog.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.RegularPaving.SparseUnion
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lem-PathRefine, Thm-DSSC (iii)-(iv) and Prop-OpCost (vii) on Scan: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine. Of the three layers (definitions, statements, proofs), this is the
proof layer. The definitions (`Holds`, `OnLeaves`, `PtPaving`, `States`, `cellVol`, `histVal`, `Hist`, `InRows`,
`inRow`, `rowW`, `rowsInt`, `kappa`, `Neighbour`, `moves`, `truncs`, `truncTotal`, `cmps`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PathRefine`,
which this module never imports. It imports the Defs layers of this module and of Scan, DSSC, Canonical, Union,
SparseUnion, ThresholdPaving and Labels; the proof modules of Scan, DSSC, Canonical, Union, SparseUnion,
ThresholdPaving and Labels, for their frozen theorems, cited, never re-proved: Scan's `inLeafAt_iff` and `yCount_cons`;
DSSC's `yCount_nil`; Canonical's `ancOrSelf_nil`, `not_anc_both`, `anc_of_eq_cons`, `below_cases`, `reduce_nil`,
`reduce_cons`, `pass_nil` and `pass_cons` (Scan's and Canonical's proof modules are ported in parallel; their theorems
are cited by their frozen Statements names); Union's `exists_below_deep`, `ancClosed_empty`, `not_mem_of_below_leaf`
and `mem_of_below_leaf`; SparseUnion's `disj_or_nested`, `length_lt_of_below`, `ancOrSelf_parent_of_below`,
`parent_ancOrSelf` and `cl_cover`; ThresholdPaving's `mem_leavesOf`, `exists_leafOf`, `leafOf_unique`,
`parent_truncate` and `root_mem`; Labels' `ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_truncate`,
`ancOrSelf_comparable`, `ancOrSelf_iff`, `ancOrSelf_between`, `eq_of_ancOrSelf_of_length_le`, `truncate_length`,
`join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`, `not_nested_total`, `leftRight_trans`,
`strictLeft_iff_block` and `lo_lt_hi`. Its Mathlib imports are exactly the Statements layer's (no tactic file: every
tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/PathRefine.lean`
(namespace `ProveDog.L1MDE.PathRefine`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.SparseUnion`, `IasCert.L1MDE.DSSC`, `IasCert.L1MDE.Scan`, `ProveDog.L1MDE.Union` and
`ProveDog.L1MDE.Canonical` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.RegularPaving.SparseUnion`, `ProveDog.DecisionTheory.L1MDE.DSSC`, `ProveDog.DecisionTheory.L1MDE.Scan`,
`ProveDog.RegularPaving.Union` and `ProveDog.RegularPaving.Canonical`, and the source's `IasCert.L1MDE.MergeWalk` lemmas
read as Labels'. The definitions moved to the Defs layer and are not repeated. Every hypothesis is the statement's own.
Where a proof differs from the source's:
- The namespaces opened are exactly the Statements layer's; Union's four lemmas are written with their full names
  `ProveDog.RegularPaving.Union.*` (`onLeaves_leaf`, `exists_stored_below`, `lem_pathRefine_ii`, `yatracos_cl`,
  `thm_dssc_iii_first`, `mem_iff_below_stored`, `exists_neighbour_ge`, `point_location`).
- Private helpers (prefix `pathRefine_`, suffix `_aux`): `pathRefine_mem_cons_aux`, `pathRefine_mem_head_aux` and
  `pathRefine_mem_tail_aux` stand for core's `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem` and
  `List.mem_singleton` (whose argument kinds moved between the Lean pins; `reduce_sum`, `pass_sum`, `exists_iff_sum_ne`,
  `sum_filter_of_zero`, `yCount_eq_of_iff`, `count_eq_sum_kappa`); `pathRefine_filter_cons_pos_aux` and
  `pathRefine_filter_cons_neg_aux` stand for core's `List.filter_cons_of_pos` / `_of_neg` (`sum_filter_of_zero`);
  `pathRefine_sum_append_aux`, `pathRefine_sum_reverse_aux` and `pathRefine_map_map_aux` are the direct proofs behind
  the fallbacks of `kappa_append`, `minimise_sum` and `thm_dssc_ii`; `pathRefine_ite_le_aux` and
  `pathRefine_truncs_le_aux` stand for the source's `split_ifs <;> omega` (`truncTotal_le`).
- Tactics outside the imports are replaced: `by_contra` (`onLeaves_leaf`, `onLeaves_cl`, `point_location`) by
  `by_cases` with `exfalso`, or `Nat.lt_or_ge`; `push_neg` (`onLeaves_cl`) by a `by_cases` on the existential, the
  negative case giving the `IsMax` clause by hand; `left` / `right` (`inRows_minimise`) by `refine Or.inl ?_` /
  `refine Or.inr ?_`; `split_ifs` (`truncTotal_le`) by `pathRefine_truncs_le_aux`.
- Order lemmas: `lt_of_le_of_lt (Nat.zero_le _) _` (`onLeaves_cl`) becomes `omega` on `length_lt_of_below`, stated as a
  `have`; `le_trans` (`yatracos_cl`, `point_location`) becomes `Nat.le_trans`; `le_refl` (`exists_neighbour_ge`)
  becomes `Nat.le_refl`.
- A `rw [...]` followed by `exact ancOrSelf_refl _` or `exact Nat.le_refl _` (`yatracos_cl`, `inSet_record`,
  `exists_neighbour_ge`) closes with `all_goals exact`, so a rewrite that already closes its goal does not fail;
  `point_location` gives its `by omega` argument of `eq_of_ancOrSelf_of_length_le` its type (`show _ ≤ _ by omega`).
- `reduce_sum` states its two `stackReduce` steps as `have`s (`reduce_cons` with `if_pos` / `if_neg`) before the
  `rw`; `sum_filter_of_zero` passes `keep c = false` to the filter helper directly (the source's `hk'` and its
  `decide` are gone); `exists_neighbour_ge` replaces its `generalize ... at hlen` by an `obtain` of the bound `D`, and
  states `x ≠ b` as a `have`; `thm_dssc_iii_first` states `c ∉ S` and `∀ u, u ∉ S` as `have`s before the emptiness of
  `S`; `inRows_minimise` states the indicator's two hypotheses (`hPQR`, `hQR`) as `have`s before the `show`;
  `count_eq_sum_kappa` states the split of the leaf sum (`Finset.sum_congr`, `Finset.sum_add_distrib` and the single
  nonzero term) as a `have` (`hsum`) before the source's `rw` chain.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `histVal_eq_zero` (`Finset.eq_empty_of_forall_notMem` against `Finset.ext`; the `rw` chain against `simp`);
  `reduce_sum` (`simp` against `rw` on the nil sum; `if_pos` / `if_neg` against `simp [hsib]`; the cons sum `rw`
  against `simp`); `pass_sum` (`simp` against `rw`); `minimise_sum` (`List.reverse_perm` with `List.Perm.sum_eq`
  against `pathRefine_sum_reverse_aux`, with and without `unfold`; `List.mem_reverse` before and after `unfold`, then
  `simpa`; the nil sum `rw` against `simp`); `yatracos_cl` (`Nat.le_trans` with `Finset.le_sup (f := List.length)`
  against `omega`, against `Finset.le_sup` at a stated type); `ind_add` (`simp only [if_pos, if_neg]` against `simp`);
  `inRows_minimise` (the source's `show` with `ind_add` against a case split with `if_pos` / `if_neg` and `omega`;
  `unfold InRows` with `rw` against a term through `iff_of_eq`); `cellVol_split` (`rw` against `simp only`);
  `rowW_add` (`simp only` against `simp`); `thm_dssc_ii` (`List.map_map` against `pathRefine_map_map_aux`);
  `thm_dssc_iii_first` (`Finset.eq_empty_of_forall_notMem` against `Finset.ext`); `kappa_append` (`List.map_append`,
  `List.sum_append` against `pathRefine_sum_append_aux`); `kappa_perm` (`List.Perm.sum_eq` of `List.Perm.map` against
  an induction on `List.Perm`, as DSSC's `yCount_perm`); `yCount_eq_of_iff` (the nil `rw` against a term;
  `rw [if_pos ...]` / `rw [if_neg ...]` against `simp`); `count_eq_sum_kappa` (`Finset.sum_eq_zero` against `simp
  [kappa]` on the whole nil goal, and inside it `simp [kappa]` against a `show` and `by_cases`;
  `Finset.sum_eq_single_of_mem` against `Finset.sum_eq_single`; each `simp only [if_pos, if_neg]` against `simp`);
  `loop_mul_two` (`Finset.sum_range_reflect` and `Finset.sum_range_id_mul_two` with their arguments given, against
  `..`); `exists_neighbour_ge` (`Finset.le_sup (f := List.length)` against `Finset.le_sup`; `subst` against `rw`);
  `point_location` (`Nat.add_sub_cancel` against `show m + 1 - 1 = m`); `add_takeWhile_le` (the source's three prefix-length steps and two more forms of
  `List.length_takeWhile_le` / `List.takeWhile_prefix`; `List.length_drop` as a term against `rw` and `simp`);
  `advance_le` (`unfold Scan.advance` against the direct `exact`); `moves_le` (`unfold Scan.advance` with `omega`
  against `Nat.le_add_right`); `truncTotal_le` (`pathRefine_truncs_le_aux` against `unfold truncs` with `split`);
  `prop_opCost_vii` (`unfold cmps` with `rw [if_pos ...]` / `rw [if_neg ...]` against `if_pos` / `if_neg` as terms);
  and the helpers `pathRefine_filter_cons_pos_aux`, `pathRefine_filter_cons_neg_aux` (core's lemma against `simp`,
  `List.filter_cons` with `if_pos` / `if_neg`, and `simp only [List.filter]`), `pathRefine_sum_append_aux`,
  `pathRefine_sum_reverse_aux` and `pathRefine_map_map_aux` (`rw` against `simp` / `simp only`).
- `#print axioms` lines follow `end`, with full names, one for every theorem of the Statements layer. The source had
  none for `onLeaves_N`, `reduce_sum`, `pass_sum`, `histVal_eq_zero`, `inSet_filter`, `inRows_map`, `ind_add`,
  `exists_iff_sum_ne`, `sum_filter_of_zero`, `cellVol_split`, `rowW_add`, `kappa_append`, `yCount_eq_of_iff`,
  `exists_neighbour_ge`, `add_takeWhile_le` and `advance_le`; they gain one.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.PathRefine

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.RegularPaving.SparseUnion
  ProveDog.DecisionTheory.L1MDE.DSSC ProveDog.RegularPaving.Canonical

variable {ι A : Type*}

variable {S pts N : Finset Label} {T : ι → Finset Label}

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, one way). -/
private theorem pathRefine_mem_cons_aux {α : Type*} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem pathRefine_mem_head_aux {α : Type*} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem pathRefine_mem_tail_aux {α : Type*} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- `filter` on a cons whose head passes the test (core's `List.filter_cons_of_pos`). -/
private theorem pathRefine_filter_cons_pos_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : q a = true) :
    (a :: l).filter q = a :: l.filter q := by
  first
  | exact List.filter_cons_of_pos h
  | (simp [h]; done)
  | (rw [List.filter_cons, if_pos h]; done)
  | (simp only [List.filter, h]; done)

/-- `filter` on a cons whose head fails the test (core's `List.filter_cons_of_neg`). -/
private theorem pathRefine_filter_cons_neg_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : q a = false) :
    (a :: l).filter q = l.filter q := by
  have h' : ¬ q a = true := fun h'' => by
    rw [h] at h''
    cases h''
  first
  | exact List.filter_cons_of_neg h'
  | (simp [h]; done)
  | (rw [List.filter_cons, if_neg h']; done)
  | (simp only [List.filter, h]; done)

/-- A weighted sum over a concatenation is the sum of the two weighted sums (core's `List.map_append` with
`List.sum_append`, re-proved for any commutative additive monoid). -/
private theorem pathRefine_sum_append_aux {α M : Type*} [AddCommMonoid M] (w : α → M) :
    ∀ l₁ l₂ : List α, ((l₁ ++ l₂).map w).sum = (l₁.map w).sum + (l₂.map w).sum
  | [], l₂ => by
    first
    | (rw [List.nil_append, List.map_nil, List.sum_nil, zero_add]; done)
    | (simp; done)
  | a :: l₁, l₂ => by
    first
    | (rw [List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
         pathRefine_sum_append_aux w l₁ l₂, add_assoc]; done)
    | (simp only [List.cons_append, List.map_cons, List.sum_cons, pathRefine_sum_append_aux w l₁ l₂, add_assoc]
       done)

/-- A weighted sum does not depend on reversing the list (the source's `List.Perm.sum_eq` of `List.reverse_perm`,
re-proved). -/
private theorem pathRefine_sum_reverse_aux {α M : Type*} [AddCommMonoid M] (w : α → M) :
    ∀ l : List α, (l.reverse.map w).sum = (l.map w).sum
  | [] => rfl
  | a :: l => by
    have h1 : ((a :: l).reverse.map w).sum = (l.reverse.map w).sum + ([a].map w).sum := by
      rw [List.reverse_cons]
      exact pathRefine_sum_append_aux w l.reverse [a]
    have h2 : ([a].map w).sum = w a := by
      first
      | (rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; done)
      | (simp; done)
    have h3 : ((a :: l).map w).sum = w a + (l.map w).sum := by
      first
      | (rw [List.map_cons, List.sum_cons]; done)
      | (simp; done)
    rw [h1, h2, h3, pathRefine_sum_reverse_aux w l]
    exact add_comm _ _

/-- Mapping twice is mapping the composite (core's `List.map_map`, re-proved). -/
private theorem pathRefine_map_map_aux {α β γ : Type*} (f : α → β) (g : β → γ) :
    ∀ l : List α, (l.map f).map g = l.map fun x => g (f x)
  | [] => rfl
  | a :: l => by
    first
    | (rw [List.map_cons, List.map_cons, List.map_cons, pathRefine_map_map_aux f g l]; done)
    | (simp only [List.map_cons, pathRefine_map_map_aux f g l]; done)

/-- An `if` between two numbers at most `n` is at most `n`. -/
private theorem pathRefine_ite_le_aux {c : Prop} {ic : Decidable c} {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (if c then a else b) ≤ n := by
  cases ic with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

/-- The bound on one record's truncations (the source's `split_ifs <;> omega` in `truncTotal_le`). -/
private theorem pathRefine_truncs_le_aux {c d : Prop} {ic : Decidable c} {idc : Decidable d} (m : ℕ) :
    m + (if c then 2 else 0) + (if d then 0 else 1) ≤ m + 3 := by
  have h1 : (if c then 2 else 0) ≤ 2 := pathRefine_ite_le_aux (Nat.le_refl 2) (Nat.zero_le 2)
  have h2 : (if d then 0 else 1) ≤ 1 := pathRefine_ite_le_aux (Nat.zero_le 1) (Nat.le_refl 1)
  omega

/-! ### Lem-PathRefine (i) -/

/-- A cell no leaf of `S` strictly contains is a node of `S`, internal or a leaf: a union of leaves of `S`. -/
theorem onLeaves_node (hS : AncClosed (· ∈ S)) {c : Label} (h : OnLeaves S c) : c ∈ S ∨ c ∈ leavesOf S := by
  by_cases hc : c ∈ S
  · exact Or.inl hc
  · obtain ⟨k, -, hk⟩ := exists_leafOf hS hc
    have hl := (mem_leavesOf hS).2 hk
    have e := h _ hl (ancOrSelf_truncate k c)
    have hl' : c ∈ leavesOf S := by
      rw [← e]
      exact hl
    exact Or.inr hl'

/-- Merging keeps Lem-PathRefine (i): a cell containing a cell that no leaf of `S` strictly contains is again one. -/
theorem onLeaves_up {m c : Label} (hc : OnLeaves S c) (hmc : AncOrSelf m c) : OnLeaves S m := by
  intro l hl hlm
  have e := hc l hl (ancOrSelf_trans hlm hmc)
  rw [e] at hlm ⊢
  exact (eq_of_ancOrSelf_of_length_le hmc hlm.1).symm

/-- **Lem-PathRefine (i), leaves.** A leaf of a paving `R` with `I(R) ⊆ I(s)` lies in no leaf of `s` strictly. -/
theorem onLeaves_leaf (hS : AncClosed (· ∈ S)) {R : Finset Label} (hR : AncClosed (· ∈ R)) (hRS : R ⊆ S)
    {c : Label} (hc : c ∈ leavesOf R) : OnLeaves S c := by
  intro l hl hlc
  by_cases hne : l = c
  · exact hne
  · exfalso
    exact ((mem_leavesOf hS).1 hl).1 (hRS (ProveDog.RegularPaving.Union.mem_of_below_leaf hR hc ⟨hlc, hne⟩))

/-- For an ancestor-closed `S` and states `T` that `S` refines, with `N` the leaves of the `T i` that hold a point of
`pts` (`States S pts N T`), no leaf of `S` lies strictly above an `n ∈ N` (`OnLeaves S n`). -/
theorem onLeaves_N (hS : AncClosed (· ∈ S)) (H : States S pts N T) {n : Label} (hn : n ∈ N) : OnLeaves S n := by
  obtain ⟨i, hi, -⟩ := (H.supp n).1 hn
  exact onLeaves_leaf hS (H.anc i) (H.sub i) hi

/-- **Lem-PathRefine (i), cells.** If no leaf of `S` strictly contains an element of `N`, none strictly contains a cell
of `cl(N)`. -/
theorem onLeaves_cl (hN : ∀ n ∈ N, OnLeaves S n) {c : Label} (hc : InCl N c) : OnLeaves S c := by
  rcases hc with hm | ⟨a, hg⟩
  · exact hN c hm.1
  intro l hl hlc
  by_cases hne : l = c
  · exact hne
  exfalso
  have hlp : AncOrSelf l (parent c) := ancOrSelf_parent_of_below ⟨hlc, hne⟩
  rcases hg.2.2.2.2 with hp | ⟨n, hn, han, hpn⟩
  · -- the parent of the gap is `a`, so `a` is the leaf `l`, and no element of `N` lies strictly below it
    rw [hp] at hlp
    have hla := hN a hg.1 l hl hlp
    have hex : ∃ n ∈ N, Below a n := by
      by_cases hx : ∃ n ∈ N, Below a n
      · exact hx
      · exact (hg.2.1 ⟨hg.1, fun n hn hb => hx ⟨n, hn, hb⟩⟩).elim
    obtain ⟨n, hn, han⟩ := hex
    have hln := hN n hn l hl (by rw [hla]; exact han.1)
    exact han.2 (hla.symm.trans hln)
  · -- the parent of the gap meets `n`: `n` above it contains the gap; `n` below it is the leaf `l`
    have hd := hg.2.2.2.1 n hn han
    have hcpos : 0 < c.length := by
      have h1 := length_lt_of_below hg.2.2.1
      omega
    rcases disj_or_nested (parent c) n with h | h | h
    · exact hpn h
    · have hln := hN n hn l hl (ancOrSelf_trans hlp h)
      rw [hln] at hlc
      exact hd.2 hlc
    · exact hd.2 (ancOrSelf_trans h (parent_ancOrSelf hcpos))

/-- **Lem-PathRefine (i).** Let `s` refine every state (`I(T i) ⊆ I(s)`) and `N` be the union of the states' stored
leaves. Every leaf of every state, and every cell of the common refinement `cl(N)`, is a union of leaves of `s`: no leaf
of `s` strictly contains it, and it is a node of `s`. -/
theorem lem_pathRefine_i (hS : AncClosed (· ∈ S)) (H : States S pts N T) :
    (∀ i, ∀ c ∈ leavesOf (T i), OnLeaves S c ∧ (c ∈ S ∨ c ∈ leavesOf S)) ∧
      ∀ c, InCl N c → OnLeaves S c ∧ (c ∈ S ∨ c ∈ leavesOf S) := by
  refine ⟨fun i c hc => ?_, fun c hc => ?_⟩
  · have h := onLeaves_leaf hS (H.anc i) (H.sub i) hc
    exact ⟨h, onLeaves_node hS h⟩
  · have h := onLeaves_cl (fun n hn => onLeaves_N hS H hn) hc
    exact ⟨h, onLeaves_node hS h⟩

/-! ### Lem-PathRefine (ii) -/

/-- An internal node holding a point lies strictly above a leaf holding that point (the points lie below the leaves). -/
theorem exists_stored_below {R : Finset Label} (hR : AncClosed (· ∈ R)) (hout : ∀ x ∈ pts, x ∉ R) {u : Label}
    (hu : u ∈ R) (hh : Holds pts u) : ∃ l ∈ leavesOf R, Holds pts l ∧ Below u l := by
  obtain ⟨x, hx, hux⟩ := hh
  obtain ⟨k, -, hk⟩ := exists_leafOf hR (hout x hx)
  have hlR := (mem_leavesOf hR).2 hk
  have hkR : truncate k x ∉ R := hk.1
  have hlx := ancOrSelf_truncate k x
  refine ⟨truncate k x, hlR, ⟨x, hx, hlx⟩, ?_⟩
  rcases ancOrSelf_comparable hux hlx with h | h
  · exact ⟨h, fun e => hkR (by rw [← e]; exact hu)⟩
  · exact absurd hu (ProveDog.RegularPaving.Union.not_mem_of_below_leaf hR hlR h)

/-- A cell of `cl(N)` is internal in no state: an internal node of a state holds a point, so a stored leaf of the state,
an element of `N`, lies strictly below it. -/
theorem cl_not_mem (P : PtPaving S pts) (H : States S pts N T) {c : Label} (hc : InCl N c) (k : ι) : c ∉ T k := by
  intro hck
  obtain ⟨l, hl, hhl, hb⟩ := exists_stored_below (H.anc k) (fun x hx hxk => P.out x hx (H.sub k hxk)) hck
    (P.holds c (H.sub k hck))
  have hlN : l ∈ N := (H.supp l).2 ⟨k, hl, hhl⟩
  rcases hc with hm | ⟨a, hg⟩
  · exact hm.2 l hlN hb
  · have hal : Below a l := ⟨ancOrSelf_trans hg.2.2.1.1 hb.1, fun e => by
      have h1 := length_lt_of_below hg.2.2.1
      have h2 := hb.1.1
      rw [e] at h1
      omega⟩
    exact (hg.2.2.2.1 l hlN hal).1 hb.1

/-- **Lem-PathRefine (ii).** If the states include `s` and the root paving (and the sample is nonempty), then
`cl(N) = L(s)`: all leaves of `s`, holding points or not. -/
theorem lem_pathRefine_ii (P : PtPaving S pts) (H : States S pts N T) (hne : pts.Nonempty) (hs : ∃ i, T i = S)
    (hroot : ∃ j, T j = ∅) (c : Label) : InCl N c ↔ c ∈ leavesOf S := by
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨j₀, hj₀⟩ := hroot
  obtain ⟨x₀, hx₀⟩ := hne
  have hNon : ∀ n ∈ N, OnLeaves S n := fun n hn => onLeaves_N P.anc H hn
  have hstored : ∀ l ∈ leavesOf S, Holds pts l → l ∈ N := fun l hl hh =>
    (H.supp l).2 ⟨i₀, by rw [hi₀]; exact hl, hh⟩
  constructor
  · intro hc
    rcases onLeaves_node P.anc (onLeaves_cl hNon hc) with h | h
    · exact (cl_not_mem P H hc i₀ (by rw [hi₀]; exact h)).elim
    · exact h
  · intro hcS
    have hLc := (mem_leavesOf P.anc).1 hcS
    by_cases hh : Holds pts c
    · -- a stored leaf of `s`: maximal in `N`, every element of `N` being a union of leaves of `s`
      exact Or.inl ⟨hstored c hcS hh, fun n hn hb => hb.2 (hNon n hn c hcS hb.1)⟩
    · -- an empty leaf: a gap of the deepest element of `N` strictly above it (the root is one)
      have h0 : ([] : Label) ∈ leavesOf (T j₀) := by
        rw [hj₀]
        exact (mem_leavesOf ProveDog.RegularPaving.Union.ancClosed_empty).2 ⟨Finset.notMem_empty _, Or.inl rfl⟩
      have hroot0 : ([] : Label) ∈ N := (H.supp []).2 ⟨j₀, h0, ⟨x₀, hx₀, ancOrSelf_nil x₀⟩⟩
      have hc0 : c ≠ [] := fun e => hh ⟨x₀, hx₀, by rw [e]; exact ancOrSelf_nil x₀⟩
      have hb0 : Below [] c := ⟨ancOrSelf_nil c, fun h => hc0 h.symm⟩
      classical
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (N.filter fun n => Below n c) List.length
        ⟨[], Finset.mem_filter.2 ⟨hroot0, hb0⟩⟩
      obtain ⟨haN, hac⟩ := Finset.mem_filter.1 ha
      have hpS : parent c ∈ S := hLc.2.resolve_left hc0
      obtain ⟨l, hl, hhl, hpl⟩ := exists_stored_below P.anc P.out hpS (P.holds _ hpS)
      have hap : AncOrSelf a (parent c) := ancOrSelf_parent_of_below hac
      have hal : Below a l := ⟨ancOrSelf_trans hap hpl.1, fun e => by
        have h1 := hap.1
        have h2 := length_lt_of_below hpl
        rw [e] at h1
        omega⟩
      have hlN := hstored l hl hhl
      refine Or.inr ⟨a, haN, fun hm => hm.2 l hlN hal, hac, fun n hn han => ⟨fun hcn => ?_, fun hnc => ?_⟩,
        Or.inr ⟨l, hlN, hal, fun hd => hd.1 hpl.1⟩⟩
      · obtain ⟨_, _, x, hx, hnx⟩ := (H.supp n).1 hn
        exact hh ⟨x, hx, ancOrSelf_trans hcn hnx⟩
      · have hnc' : Below n c := ⟨hnc, fun e => by
          obtain ⟨_, _, hhn⟩ := (H.supp n).1 hn
          exact hh (by rw [← e]; exact hhn)⟩
        have h1 := hamax n (Finset.mem_filter.2 ⟨hn, hnc'⟩)
        have h2 := length_lt_of_below han
        omega

/-! ### Lem-PathRefine (iii) -/

/-- **Lem-PathRefine (iii).** A function constant on every leaf of a paving `R` with `I(R) ⊆ I(s)` (`g u = g l` at
every node `u` at or below the leaf `l`, as a histogram is) is constant on every leaf of `s`. -/
theorem lem_pathRefine_iii (hS : AncClosed (· ∈ S)) {R : Finset Label} (hR : AncClosed (· ∈ R)) (hRS : R ⊆ S)
    {β : Type*} {g : Label → β} (hg : ∀ l ∈ leavesOf R, ∀ u, AncOrSelf l u → g u = g l) :
    ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g u = g l := by
  intro l hl u hlu
  obtain ⟨k, -, hk⟩ := exists_leafOf (l := l) hR (fun h => ((mem_leavesOf hS).1 hl).1 (hRS h))
  have hkR := (mem_leavesOf hR).2 hk
  have hkl := ancOrSelf_truncate k l
  rw [hg _ hkR u (ancOrSelf_trans hkl hlu), hg _ hkR l hkl]

/-- **Lem-PathRefine (iii), the densities.** Every state is constant on every leaf of `s`; so every Yatracos set
`{f_θ > f_ϑ}` of the states is a union of leaves of `s`. -/
theorem hist_const (hS : AncClosed (· ∈ S)) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) (k : ι) : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → f k u = f k l :=
  lem_pathRefine_iii hS (H.anc k) (H.sub k) fun l hl u hlu =>
    (hf k l hl u hlu).trans (hf k l hl l (ancOrSelf_refl l)).symm

/-! ### MinimiseLeaves merges only sibling cells -/

/-- One push of the stack pass with its while loop keeps a property `Q` of cells that passes to ancestors, and keeps the
sum of a weight `w` that adds over every merge of two sibling entries with `Q`. -/
theorem reduce_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) :
    ∀ (St : List (Label × A)) (q : Label × A), Q q.1 → (∀ p ∈ St, Q p.1) →
      (∀ p ∈ stackReduce q St, Q p.1) ∧ ((stackReduce q St).map w).sum = w q + (St.map w).sum
  | [], q, hq, _ => by
    rw [reduce_nil]
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases pathRefine_mem_cons_aux hp with e | e
      · rw [e]
        exact hq
      · cases e
    · first
      | (simp; done)
      | (rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; done)
  | p0 :: St, q, hq, hS => by
    by_cases hsib : SibEq p0 q
    · have he : stackReduce q (p0 :: St) = stackReduce (parent q.1, q.2) St := by
        rw [reduce_cons]
        first
        | exact if_pos hsib
        | (simp [hsib]; done)
      rw [he]
      have hp0 := hS p0 (pathRefine_mem_head_aux p0 St)
      obtain ⟨h1, h2⟩ := reduce_sum hQ w hw St (parent q.1, q.2) (hQ _ _ hq (anc_of_eq_cons hsib.2.1))
        (fun p hp => hS p (pathRefine_mem_tail_aux p0 hp))
      refine ⟨h1, ?_⟩
      rw [h2, hw p0 q hsib hp0 hq, List.map_cons, List.sum_cons, add_comm (w p0) (w q), add_assoc]
    · have he : stackReduce q (p0 :: St) = q :: p0 :: St := by
        rw [reduce_cons]
        first
        | exact if_neg hsib
        | (simp [hsib]; done)
      rw [he]
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases pathRefine_mem_cons_aux hp with e | hp'
        · rw [e]
          exact hq
        · exact hS p hp'
      · first
        | (rw [List.map_cons, List.sum_cons]; done)
        | (simp; done)

/-- If `Q` passes to ancestors, `w` adds over every merge of two sibling entries with `Q`, and every entry of `St` and
`xs` has `Q`, then so does every entry of `stackPass St xs`, and its `w`-sum is that of `St` plus that of `xs`. -/
theorem pass_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) :
    ∀ (St xs : List (Label × A)), (∀ p ∈ St, Q p.1) → (∀ r ∈ xs, Q r.1) →
      (∀ p ∈ stackPass St xs, Q p.1) ∧ ((stackPass St xs).map w).sum = (St.map w).sum + (xs.map w).sum
  | St, [], hS, _ => by
    rw [pass_nil]
    refine ⟨hS, ?_⟩
    first
    | (simp; done)
    | (rw [List.map_nil, List.sum_nil, add_zero]; done)
  | St, x :: xs, hS, hx => by
    rw [pass_cons]
    obtain ⟨h1, h2⟩ := reduce_sum hQ w hw St x (hx x (pathRefine_mem_head_aux x xs)) hS
    obtain ⟨h3, h4⟩ := pass_sum hQ w hw (stackReduce x St) xs h1
      (fun r hr => hx r (pathRefine_mem_tail_aux x hr))
    refine ⟨h3, ?_⟩
    rw [h4, h2, List.map_cons, List.sum_cons, add_assoc]
    exact add_left_comm _ _ _

/-- **MinimiseLeaves on a sorted leaf list** keeps `Q` and the sum of `w` (Canonical's `minimiseStack`). -/
theorem minimise_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) (L : List (Label × A))
    (hL : ∀ r ∈ L, Q r.1) : (∀ p ∈ minimiseStack L, Q p.1) ∧ ((minimiseStack L).map w).sum = (L.map w).sum := by
  obtain ⟨h1, h2⟩ := pass_sum hQ w hw [] L (fun p hp => by cases hp) hL
  have hrev : ((minimiseStack L).map w).sum = ((stackPass [] L).map w).sum := by
    first
    | (unfold minimiseStack
       exact ((List.reverse_perm _).map w).sum_eq)
    | (unfold minimiseStack
       exact pathRefine_sum_reverse_aux w (stackPass [] L))
    | exact pathRefine_sum_reverse_aux w (stackPass [] L)
  refine ⟨fun p hp => h1 p ?_, ?_⟩
  · first
    | exact List.mem_reverse.1 hp
    | (unfold minimiseStack at hp
       exact List.mem_reverse.1 hp)
    | (unfold minimiseStack at hp
       simpa using hp)
  · rw [hrev, h2]
    first
    | (rw [List.map_nil, List.sum_nil, zero_add]; done)
    | (simp; done)

/-- **Lem-PathRefine (iii), merging and dropping keep (i).** If no leaf of `s` strictly contains a cell of `C`, none
strictly contains a kept cell, nor an entry MinimiseLeaves returns on the kept cells (with any values). -/
theorem lem_pathRefine_iii_keep [DecidableEq A] {C : List Label} (hC : ∀ c ∈ C, OnLeaves S c) (keep : Label → Bool)
    (val : Label → A) :
    (∀ c ∈ C.filter keep, OnLeaves S c) ∧
      ∀ p ∈ minimiseStack ((C.filter keep).map fun c => (c, val c)), OnLeaves S p.1 := by
  have h1 : ∀ c ∈ C.filter keep, OnLeaves S c := fun c hc => hC c (List.mem_filter.1 hc).1
  refine ⟨h1, (minimise_sum (Q := OnLeaves S) (fun m c hc hmc => onLeaves_up hc hmc) (fun _ => (0 : ℕ))
    (fun _ _ _ _ _ => rfl) ((C.filter keep).map fun c => (c, val c)) (fun r hr => ?_)).1⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact h1 c hc

/-! ### Thm-DSSC (i): the round's cells give the Yatracos sets -/

/-- A cell that is a leaf of the finest state and of the coarsest is a leaf of every state between them. -/
theorem leaf_between {Rc R Rf : Finset Label} (hc : AncClosed (· ∈ Rc)) (h : AncClosed (· ∈ R))
    (hf : AncClosed (· ∈ Rf)) (hcR : Rc ⊆ R) (hRf : R ⊆ Rf) {c : Label} (hcf : c ∈ leavesOf Rf)
    (hcc : c ∈ leavesOf Rc) : c ∈ leavesOf R := by
  have h1 := (mem_leavesOf hf).1 hcf
  have h2 := (mem_leavesOf hc).1 hcc
  refine (mem_leavesOf h).2 ⟨fun hcR' => h1.1 (hRf hcR'), ?_⟩
  rcases h2.2 with h0 | hp
  · exact Or.inl h0
  · exact Or.inr (hcR hp)

/-- **Thm-DSSC (i)-(ii), the skipping.** A cell that is a leaf of `θ_f` and of `θ_c` is a leaf of every state between
them, where each state has the value of one count and one volume: all states agree on it. -/
theorem skip_flat (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {c : Label} (hcf : c ∈ leavesOf (T jf)) (hcc : c ∈ leavesOf (T jc))
    (θ ϑ : ι) : f θ c = f ϑ c := by
  rw [hf θ c (leaf_between (H.anc jc) (H.anc θ) (H.anc jf) (hch θ).1 (hch θ).2 hcf hcc) c (ancOrSelf_refl c),
    hf ϑ c (leaf_between (H.anc jc) (H.anc ϑ) (H.anc jf) (hch ϑ).1 (hch ϑ).2 hcf hcc) c (ancOrSelf_refl c)]

/-- A leaf holding no point has histogram value `0`. -/
theorem histVal_eq_zero {V : ℝ} {l : Label} (h : ¬ Holds pts l) : histVal pts V l = 0 := by
  have hc : (pts.filter fun x => AncOrSelf l x) = ∅ := by
    first
    | exact Finset.eq_empty_of_forall_notMem fun x hx =>
        h ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    | exact Finset.ext fun x =>
        ⟨fun hx => (h ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩).elim,
          fun hx => absurd hx (Finset.notMem_empty x)⟩
  unfold histVal
  first
  | (rw [hc, Finset.card_empty, Nat.cast_zero, zero_div]; done)
  | (simp [hc]; done)

/-- **Thm-DSSC (i), the common refinement.** At a validation point `x` (below a leaf of `s`), `f_θ > f_ϑ` exactly
when `x` lies in a cell of `cl(N)` with `f_θ > f_ϑ` there: outside the stored leaves every state is `0`, the cells
cover the stored leaves, and no cell is internal in a state, so each state is constant on each cell. -/
theorem yatracos_cl (P : PtPaving S pts) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f)
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    f ϑ x < f θ x ↔ ∃ c, InCl N c ∧ AncOrSelf c x ∧ f ϑ c < f θ c := by
  obtain ⟨l, hl, hlx⟩ := hx
  have hNon : ∀ n ∈ N, OnLeaves S n := fun n hn => onLeaves_N P.anc H hn
  have hval : ∀ c, InCl N c → AncOrSelf c x → ∀ k, f k c = f k x := by
    intro c hc hcx k
    obtain ⟨m, -, hm⟩ := exists_leafOf (H.anc k) (cl_not_mem P H hc k)
    have hmT := (mem_leavesOf (H.anc k)).2 hm
    have hmc := ancOrSelf_truncate m c
    rw [hf k _ hmT c hmc, hf k _ hmT x (ancOrSelf_trans hmc hcx)]
  constructor
  · intro hlt
    by_cases hin : ∃ n ∈ N, AncOrSelf n x
    · obtain ⟨n, hn, hnx⟩ := hin
      have hnl : AncOrSelf n l := by
        rcases ancOrSelf_comparable hnx hlx with h | h
        · exact h
        · rw [hNon n hn l hl h]
          all_goals exact ancOrSelf_refl n
      obtain ⟨y, hly, hy⟩ := ProveDog.RegularPaving.Union.exists_below_deep l (N.sup List.length)
      have hdeep : ∀ n' ∈ N, n'.length ≤ y.length := by
        intro n' hn'
        first
        | exact Nat.le_trans (Finset.le_sup (f := List.length) hn') hy
        | (have h := Finset.le_sup (f := List.length) hn'
           omega)
        | (have h : n'.length ≤ N.sup List.length := Finset.le_sup hn'
           omega)
      obtain ⟨c, hc, hcy⟩ := (cl_cover (N := N) (l := y) hdeep).1 ⟨n, hn, ancOrSelf_trans hnl hly⟩
      have hcl : AncOrSelf c l := by
        rcases ancOrSelf_comparable hcy hly with h | h
        · exact h
        · rw [onLeaves_cl hNon hc l hl h]
          all_goals exact ancOrSelf_refl c
      have hcx := ancOrSelf_trans hcl hlx
      exact ⟨c, hc, hcx, by rw [hval c hc hcx θ, hval c hc hcx ϑ]; exact hlt⟩
    · -- outside every stored leaf every state is `0`
      have hzero : ∀ k, f k x = 0 := by
        intro k
        obtain ⟨m, -, hm⟩ := exists_leafOf (l := x) (H.anc k)
          (fun h => ProveDog.RegularPaving.Union.not_mem_of_below_leaf P.anc hl hlx (H.sub k h))
        have hmT := (mem_leavesOf (H.anc k)).2 hm
        have hmx := ancOrSelf_truncate m x
        rw [hf k _ hmT x hmx]
        exact histVal_eq_zero fun hh => hin ⟨truncate m x, (H.supp _).2 ⟨k, hmT, hh⟩, hmx⟩
      rw [hzero θ, hzero ϑ] at hlt
      exact absurd hlt (lt_irrefl 0)
  · rintro ⟨c, hc, hcx, hlt⟩
    rw [← hval c hc hcx θ, ← hval c hc hcx ϑ]
    exact hlt

/-- Dropping cells on which `f_θ > f_ϑ` fails changes no membership. -/
theorem inSet_filter {C : List Label} {keep : Label → Bool} {f : ι → Label → ℝ} {θ ϑ : ι}
    (hdrop : ∀ c ∈ C, keep c = false → ¬ f ϑ c < f θ c) (x : Label) :
    InSet (C.filter keep) f θ ϑ x ↔ InSet C f θ ϑ x := by
  constructor
  · rintro ⟨c, hc, hcx, hlt⟩
    exact ⟨c, (List.mem_filter.1 hc).1, hcx, hlt⟩
  · rintro ⟨c, hc, hcx, hlt⟩
    refine ⟨c, List.mem_filter.2 ⟨hc, ?_⟩, hcx, hlt⟩
    cases hk : keep c
    · exact absurd hlt (hdrop c hc hk)
    · rfl

/-- The rows of cells, read with their vectors, give DSSC's `InSet`. -/
theorem inRows_map (L : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (x : Label) :
    InRows (L.map fun c => (c, fun k => f k c)) θ ϑ x ↔ InSet L f θ ϑ x := by
  constructor
  · rintro ⟨p, hp, hpx, hlt⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    exact ⟨c, hc, hpx, hlt⟩
  · rintro ⟨c, hc, hcx, hlt⟩
    exact ⟨(c, fun k => f k c), List.mem_map.2 ⟨c, hc, rfl⟩, hcx, hlt⟩

/-- The scan over rows `F` (Scan's `InSet` on their cells, with any `g` agreeing with their vectors) reads `InRows`. -/
theorem inSet_rows {F : List (Label × (ι → ℝ))} {g : ι → Label → ℝ} (hg : ∀ p ∈ F, ∀ k, g k p.1 = p.2 k)
    (θ ϑ : ι) (x : Label) : InSet (F.map Prod.fst) g θ ϑ x ↔ InRows F θ ϑ x := by
  constructor
  · rintro ⟨c, hc, hcx, hlt⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨p, hp, hcx, by rw [← hg p hp θ, ← hg p hp ϑ]; exact hlt⟩
  · rintro ⟨p, hp, hpx, hlt⟩
    exact ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, hpx, by rw [hg p hp θ, hg p hp ϑ]; exact hlt⟩

/-- **Thm-DSSC (i), the records.** Under (R) for the record `v` (it strictly contains no cell), every point `x` it
represents (`x` at or below `v`) lies in a cell with `f_θ > f_ϑ` exactly when `v` does. -/
theorem inSet_record {cs : List Label} (f : ι → Label → ℝ) (θ ϑ : ι) {v x : Label}
    (hR : ∀ c ∈ cs, ¬ IsAncestorOf v c) (hvx : AncOrSelf v x) : InSet cs f θ ϑ x ↔ InSet cs f θ ϑ v := by
  constructor
  · rintro ⟨c, hc, hcx, hlt⟩
    refine ⟨c, hc, ?_, hlt⟩
    rcases ancOrSelf_comparable hcx hvx with h | h
    · exact h
    · rcases (ancOrSelf_iff v c).1 h with e | h'
      · rw [e]
        all_goals exact ancOrSelf_refl c
      · exact absurd h' (hR c hc)
  · rintro ⟨c, hc, hcv, hlt⟩
    exact ⟨c, hc, ancOrSelf_trans hcv hvx, hlt⟩

/-- An indicator adds over a disjoint union of two events. -/
theorem ind_add {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h1 : P ↔ Q ∨ R) (h2 : ¬ (Q ∧ R)) :
    (if P then 1 else 0 : ℕ) = (if Q then 1 else 0) + (if R then 1 else 0) := by
  by_cases hQ : Q
  · have hR : ¬ R := fun hR => h2 ⟨hQ, hR⟩
    have hP : P := h1.2 (Or.inl hQ)
    first
    | (simp only [if_pos hP, if_pos hQ, if_neg hR, Nat.add_zero]; done)
    | (simp [hP, hQ, hR]; done)
  · by_cases hR : R
    · have hP : P := h1.2 (Or.inr hR)
      first
      | (simp only [if_pos hP, if_neg hQ, if_pos hR, Nat.zero_add]; done)
      | (simp [hP, hQ, hR]; done)
    · have hP : ¬ P := fun hP => (h1.1 hP).elim hQ hR
      first
      | (simp only [if_neg hP, if_neg hQ, if_neg hR, Nat.add_zero]; done)
      | (simp [hP, hQ, hR]; done)

/-- Some element satisfies `P` exactly when its `0`/`1` indicator sums to a nonzero count. -/
theorem exists_iff_sum_ne {α : Type*} (P : α → Prop) (w : α → ℕ) (hw : ∀ a, (P a → w a = 1) ∧ (¬ P a → w a = 0)) :
    ∀ F : List α, (∃ a ∈ F, P a) ↔ (F.map w).sum ≠ 0
  | [] => ⟨fun ⟨_, ha, _⟩ => (by cases ha), fun h => (h rfl).elim⟩
  | a :: F => by
    rw [List.map_cons, List.sum_cons]
    by_cases ha : P a
    · rw [(hw a).1 ha]
      exact ⟨fun _ => by omega, fun _ => ⟨a, pathRefine_mem_head_aux a F, ha⟩⟩
    · rw [(hw a).2 ha, Nat.zero_add, ← exists_iff_sum_ne P w hw F]
      constructor
      · rintro ⟨b, hb, hP⟩
        rcases pathRefine_mem_cons_aux hb with e | hb'
        · rw [e] at hP
          exact absurd hP ha
        · exact ⟨b, hb', hP⟩
      · rintro ⟨b, hb, hP⟩
        exact ⟨b, pathRefine_mem_tail_aux a hb, hP⟩

/-- **Thm-DSSC (i), MinimiseLeaves.** On rows whose cells lie in no leaf of `s` strictly, MinimiseLeaves keeps every
Yatracos set at every validation point: it merges only two sibling rows with equal vectors. -/
theorem inRows_minimise [DecidableEq (ι → ℝ)] {L : List (Label × (ι → ℝ))} (hL : ∀ r ∈ L, OnLeaves S r.1)
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    InRows (minimiseStack L) θ ϑ x ↔ InRows L θ ϑ x := by
  obtain ⟨l, hl, hlx⟩ := hx
  have hadd : ∀ p q : Label × (ι → ℝ), SibEq p q → OnLeaves S p.1 → OnLeaves S q.1 →
      inRow θ ϑ x (parent q.1, q.2) = inRow θ ϑ x p + inRow θ ϑ x q := by
    rintro p q ⟨hp1, hq1, hv⟩ hp _
    have hiff : AncOrSelf (parent q.1) x ↔ AncOrSelf p.1 x ∨ AncOrSelf q.1 x := by
      constructor
      · intro h
        rcases below_cases h with e | h0 | h1
        · -- `x` would be the merged node, and the leaf of `s` above it would strictly contain the row `p`
          exfalso
          have hlu : AncOrSelf l (parent q.1) := by
            rw [← e]
            exact hlx
          have e2 := hp l hl (ancOrSelf_trans hlu (anc_of_eq_cons hp1))
          have h3 := hlu.1
          rw [e2, hp1, List.length_cons] at h3
          omega
        · refine Or.inl ?_
          rw [hp1]
          exact h0
        · refine Or.inr ?_
          rw [hq1]
          exact h1
      · rintro (h | h)
        · exact ancOrSelf_trans (anc_of_eq_cons hp1) h
        · exact ancOrSelf_trans (anc_of_eq_cons hq1) h
    have hnot : ¬ (AncOrSelf p.1 x ∧ AncOrSelf q.1 x) := by
      rintro ⟨h0, h1⟩
      rw [hp1] at h0
      rw [hq1] at h1
      exact not_anc_both h0 h1
    have hPQR : (AncOrSelf (parent q.1) x ∧ q.2 ϑ < q.2 θ) ↔
        (AncOrSelf p.1 x ∧ q.2 ϑ < q.2 θ) ∨ (AncOrSelf q.1 x ∧ q.2 ϑ < q.2 θ) := by
      constructor
      · rintro ⟨ha, hc⟩
        rcases hiff.1 ha with h | h
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
      · rintro (⟨hb, hc⟩ | ⟨hd, hc⟩)
        · exact ⟨hiff.2 (Or.inl hb), hc⟩
        · exact ⟨hiff.2 (Or.inr hd), hc⟩
    have hQR : ¬ ((AncOrSelf p.1 x ∧ q.2 ϑ < q.2 θ) ∧ (AncOrSelf q.1 x ∧ q.2 ϑ < q.2 θ)) := by
      rintro ⟨⟨hb, -⟩, ⟨hd, -⟩⟩
      exact hnot ⟨hb, hd⟩
    first
    | (show (if AncOrSelf (parent q.1) x ∧ q.2 ϑ < q.2 θ then 1 else 0) =
          (if AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ then 1 else 0) + (if AncOrSelf q.1 x ∧ q.2 ϑ < q.2 θ then 1 else 0)
       rw [hv]
       exact ind_add hPQR hQR)
    | (have hB : (AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ) ↔ (AncOrSelf p.1 x ∧ q.2 ϑ < q.2 θ) := by
         rw [hv]
       by_cases hc1 : AncOrSelf p.1 x ∧ q.2 ϑ < q.2 θ
       · have e1 : inRow θ ϑ x (parent q.1, q.2) = 1 := if_pos (hPQR.2 (Or.inl hc1))
         have e2 : inRow θ ϑ x p = 1 := if_pos (hB.2 hc1)
         have e3 : inRow θ ϑ x q = 0 := if_neg (fun hc2 => hQR ⟨hc1, hc2⟩)
         omega
       · by_cases hc2 : AncOrSelf q.1 x ∧ q.2 ϑ < q.2 θ
         · have e1 : inRow θ ϑ x (parent q.1, q.2) = 1 := if_pos (hPQR.2 (Or.inr hc2))
           have e2 : inRow θ ϑ x p = 0 := if_neg (fun h => hc1 (hB.1 h))
           have e3 : inRow θ ϑ x q = 1 := if_pos hc2
           omega
         · have e1 : inRow θ ϑ x (parent q.1, q.2) = 0 := if_neg (fun h => (hPQR.1 h).elim hc1 hc2)
           have e2 : inRow θ ϑ x p = 0 := if_neg (fun h => hc1 (hB.1 h))
           have e3 : inRow θ ϑ x q = 0 := if_neg hc2
           omega)
  have hsum := (minimise_sum (Q := OnLeaves S) (fun m c hc hmc => onLeaves_up hc hmc) (inRow θ ϑ x) hadd L hL).2
  have hw : ∀ p : Label × (ι → ℝ), (AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ → inRow θ ϑ x p = 1) ∧
      (¬ (AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ) → inRow θ ϑ x p = 0) := fun p => ⟨fun h => if_pos h, fun h => if_neg h⟩
  have e := exists_iff_sum_ne (fun p : Label × (ι → ℝ) => AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ) (inRow θ ϑ x) hw
  first
  | (unfold InRows
     rw [e (minimiseStack L), e L, hsum]
     done)
  | exact (e (minimiseStack L)).trans ((iff_of_eq (congrArg (fun s => s ≠ 0) hsum)).trans (e L).symm)

/-- **Thm-DSSC (i), skipping and MinimiseLeaves.** In one round (`C` lists `cl(N)`; the states lie between `θ_c` and
`θ_f`; `keep` drops only cells that are leaves of both), a validation point lies in `A_{θ,ϑ}` exactly when it lies in a
cell with `f_θ > f_ϑ` of `cl(N)`, of the kept cells, and of the rows after MinimiseLeaves: the three steps of the round
keep every Yatracos set. -/
theorem thm_dssc_i [DecidableEq (ι → ℝ)] (P : PtPaving S pts) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) {C : List Label} (hC : ∀ c, c ∈ C ↔ InCl N c) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ c ∈ C, keep c = false → c ∈ leavesOf (T jf) ∧ c ∈ leavesOf (T jc))
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    (InSet C f θ ϑ x ↔ f ϑ x < f θ x) ∧ (InSet (C.filter keep) f θ ϑ x ↔ f ϑ x < f θ x) ∧
      (InRows (minimiseStack ((C.filter keep).map fun c => (c, fun k => f k c))) θ ϑ x ↔ f ϑ x < f θ x) := by
  have h1 : InSet C f θ ϑ x ↔ f ϑ x < f θ x := by
    rw [yatracos_cl P H hf hx θ ϑ]
    constructor
    · rintro ⟨c, hc, hcx, hlt⟩
      exact ⟨c, (hC c).1 hc, hcx, hlt⟩
    · rintro ⟨c, hc, hcx, hlt⟩
      exact ⟨c, (hC c).2 hc, hcx, hlt⟩
  have h2 : InSet (C.filter keep) f θ ϑ x ↔ f ϑ x < f θ x := by
    refine (inSet_filter (C := C) (keep := keep) (f := f) (θ := θ) (ϑ := ϑ) (fun c hc hk => ?_) x).trans h1
    rw [skip_flat H hf hch (hkeep c hc hk).1 (hkeep c hc hk).2 θ ϑ]
    exact lt_irrefl _
  refine ⟨h1, h2, ?_⟩
  have hon : ∀ r ∈ (C.filter keep).map (fun c => (c, fun k => f k c)), OnLeaves S r.1 := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact onLeaves_cl (fun n hn => onLeaves_N P.anc H hn) ((hC c).1 (List.mem_filter.1 hc).1)
  exact (inRows_minimise hon hx θ ϑ).trans ((inRows_map _ f θ ϑ x).trans h2)

/-! ### Thm-DSSC (ii), in exact arithmetic -/

/-- Dropping cells of weight `0` keeps a sum over the cells. -/
theorem sum_filter_of_zero {M : Type*} [AddCommMonoid M] (keep : Label → Bool) (w : Label → M) :
    ∀ C : List Label, (∀ c ∈ C, keep c = false → w c = 0) → ((C.filter keep).map w).sum = (C.map w).sum
  | [], _ => rfl
  | c :: C, h => by
    have ih := sum_filter_of_zero keep w C fun d hd => h d (pathRefine_mem_tail_aux c hd)
    cases hk : keep c
    · rw [pathRefine_filter_cons_neg_aux keep c C hk, ih, List.map_cons, List.sum_cons,
        h c (pathRefine_mem_head_aux c C) hk, zero_add]
    · rw [pathRefine_filter_cons_pos_aux keep c C hk, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

/-- The two children of a cell halve its volume. -/
theorem cellVol_split (V : ℝ) (u : Label) : cellVol V (false :: u) + cellVol V (true :: u) = cellVol V u := by
  unfold cellVol
  first
  | (rw [List.length_cons, List.length_cons, pow_succ, ← div_div, add_halves]; done)
  | (simp only [List.length_cons, pow_succ, ← div_div, add_halves]; done)

/-- The integral's term adds over a merge of two sibling rows with equal vectors. -/
theorem rowW_add (V : ℝ) (θ ϑ τ : ι) (p q : Label × (ι → ℝ)) (hpq : SibEq p q) :
    rowW V θ ϑ τ (parent q.1, q.2) = rowW V θ ϑ τ p + rowW V θ ϑ τ q := by
  obtain ⟨hp1, hq1, hv⟩ := hpq
  show (if q.2 ϑ < q.2 θ then cellVol V (parent q.1) * q.2 τ else 0) =
    (if p.2 ϑ < p.2 θ then cellVol V p.1 * p.2 τ else 0) + (if q.2 ϑ < q.2 θ then cellVol V q.1 * q.2 τ else 0)
  rw [hv, ← cellVol_split V (parent q.1), ← hp1, ← hq1]
  by_cases hc : q.2 ϑ < q.2 θ
  · first
    | (simp only [if_pos hc, add_mul]; done)
    | (simp [hc, add_mul]; done)
  · first
    | (simp only [if_neg hc, add_zero]; done)
    | (simp [hc]; done)

/-- **Thm-DSSC (ii), in exact arithmetic.** `∫_{A_{θ,ϑ}} f_τ = Σ vol(c) f_τ(c)` over the rows with `f_θ > f_ϑ` is
unchanged by the skipping and by MinimiseLeaves. With the counts (`thm_dssc_i`) the score `Δ_τ`, a function of these
integrals and counts, is unchanged. -/
theorem thm_dssc_ii [DecidableEq (ι → ℝ)] (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f)
    {C : List Label} {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ c ∈ C, keep c = false → c ∈ leavesOf (T jf) ∧ c ∈ leavesOf (T jc)) (θ ϑ τ : ι) :
    rowsInt V θ ϑ τ ((C.filter keep).map fun c => (c, fun k => f k c)) =
        rowsInt V θ ϑ τ (C.map fun c => (c, fun k => f k c)) ∧
      rowsInt V θ ϑ τ (minimiseStack ((C.filter keep).map fun c => (c, fun k => f k c))) =
        rowsInt V θ ϑ τ ((C.filter keep).map fun c => (c, fun k => f k c)) := by
  refine ⟨?_, (minimise_sum (Q := fun _ => True) (fun _ _ _ _ => trivial) (rowW V θ ϑ τ)
    (fun p q hpq _ _ => rowW_add V θ ϑ τ p q hpq) ((C.filter keep).map fun c => (c, fun k => f k c))
    (fun _ _ => trivial)).2⟩
  unfold rowsInt
  first
  | (rw [List.map_map, List.map_map]
     refine sum_filter_of_zero keep _ C fun c hc hk => ?_
     have hne : ¬ f ϑ c < f θ c := by
       rw [skip_flat H hf hch (hkeep c hc hk).1 (hkeep c hc hk).2 θ ϑ]
       exact lt_irrefl _
     exact if_neg hne)
  | (rw [pathRefine_map_map_aux, pathRefine_map_map_aux]
     refine sum_filter_of_zero keep _ C fun c hc hk => ?_
     have hne : ¬ f ϑ c < f θ c := by
       rw [skip_flat H hf hch (hkeep c hc hk).1 (hkeep c hc hk).2 θ ϑ]
       exact lt_irrefl _
     exact if_neg hne)

/-! ### Thm-DSSC (iii) -/

/-- (R) for a record at or below a leaf of `s`: it strictly contains no cell that lies in no leaf of `s` strictly. -/
theorem condR_of_onLeaves {v c : Label} (hv : ∃ l ∈ leavesOf S, AncOrSelf l v) (hc : OnLeaves S c) :
    ¬ IsAncestorOf v c := by
  intro hvc
  obtain ⟨l, hl, hlv⟩ := hv
  have e := hc l hl (ancOrSelf_trans hlv ((ancOrSelf_iff v c).2 (Or.inr hvc)))
  rw [e] at hlv
  have h1 := hlv.1
  have h2 := hvc.1
  omega

/-- **Thm-DSSC (iii), (R) for every round.** A record at or below a leaf of `s` strictly contains no leaf of any state,
no cell of `cl(N)` kept by any skipping, and no cell MinimiseLeaves returns: (R) holds for every family of states that
`s` refines, with or without skipping and MinimiseLeaves. -/
theorem thm_dssc_iii_R [DecidableEq A] (hS : AncClosed (· ∈ S)) (H : States S pts N T) {C : List Label}
    (hC : ∀ c ∈ C, InCl N c) (keep : Label → Bool) (val : Label → A) {v : Label}
    (hv : ∃ l ∈ leavesOf S, AncOrSelf l v) :
    (∀ i, ∀ c ∈ leavesOf (T i), ¬ IsAncestorOf v c) ∧ (∀ c ∈ C.filter keep, ¬ IsAncestorOf v c) ∧
      ∀ p ∈ minimiseStack ((C.filter keep).map fun c => (c, val c)), ¬ IsAncestorOf v p.1 := by
  obtain ⟨h1, h2⟩ := lem_pathRefine_iii_keep
    (fun c hc => onLeaves_cl (fun n hn => onLeaves_N hS H hn) (hC c hc)) keep val
  exact ⟨fun i c hc => condR_of_onLeaves hv (onLeaves_leaf hS (H.anc i) (H.sub i) hc),
    fun c hc => condR_of_onLeaves hv (h1 c hc), fun p hp => condR_of_onLeaves hv (h2 p hp)⟩

/-- **Thm-DSSC (iii), the first round.** When the states include `s` and the root paving: `C = L(s)`
(Lem-PathRefine (ii)), and a cell that is a leaf of both `s` and the root paving is the root, with `s` the root paving,
so nothing is skipped unless `s` is the root. -/
theorem thm_dssc_iii_first (P : PtPaving S pts) (H : States S pts N T) (hne : pts.Nonempty) (hs : ∃ i, T i = S)
    (hroot : ∃ j, T j = ∅) :
    (∀ c, InCl N c ↔ c ∈ leavesOf S) ∧ ∀ c ∈ leavesOf S, c ∈ leavesOf (∅ : Finset Label) → c = [] ∧ S = ∅ := by
  refine ⟨lem_pathRefine_ii P H hne hs hroot, fun c hcS hc0 => ?_⟩
  have hc : c = [] := by
    rcases ((mem_leavesOf ProveDog.RegularPaving.Union.ancClosed_empty).1 hc0).2 with h | h
    · exact h
    · exact absurd h (Finset.notMem_empty _)
  have hcS' : c ∉ S := ((mem_leavesOf P.anc).1 hcS).1
  have hnot : ∀ u, u ∉ S := fun u hu => hcS' (by rw [hc]; exact root_mem P.anc hu)
  refine ⟨hc, ?_⟩
  first
  | exact Finset.eq_empty_of_forall_notMem hnot
  | exact Finset.ext fun u => ⟨fun hu => absurd hu (hnot u), fun hu => absurd hu (Finset.notMem_empty u)⟩

/-! ### Thm-DSSC (iv) -/

/-- `κ*` adds over concatenated records: `kappa (a ++ b) l = kappa a l + kappa b l`. -/
theorem kappa_append (a b : List (Label × ℕ)) (l : Label) : kappa (a ++ b) l = kappa a l + kappa b l := by
  unfold kappa
  first
  | (rw [List.map_append, List.sum_append]; done)
  | exact pathRefine_sum_append_aux _ a b

/-- `κ*` does not depend on how the records are spread over partitions or ordered. -/
theorem kappa_perm {a b : List (Label × ℕ)} (h : a.Perm b) (l : Label) : kappa a l = kappa b l := by
  unfold kappa
  first
  | exact (h.map _).sum_eq
  | (induction h with
     | nil => rfl
     | cons _x _ ih =>
       first
       | (simp only [List.map_cons, List.sum_cons, ih]; done)
       | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; done)
     | swap _x _y _l =>
       simp only [List.map_cons, List.sum_cons]
       first
       | omega
       | exact Nat.add_left_comm _ _ _
     | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- A count over records whose membership is `F ϑ < F θ` at each record. -/
theorem yCount_eq_of_iff {cs : List Label} {g F : ι → Label → ℝ} {θ ϑ : ι} :
    ∀ recs : List (Label × ℕ), (∀ r ∈ recs, InSet cs g θ ϑ r.1 ↔ F ϑ r.1 < F θ r.1) →
      yCount cs g θ ϑ recs = (recs.map fun r => if F ϑ r.1 < F θ r.1 then r.2 else 0).sum
  | [], _ => by
    first
    | (rw [yCount_nil, List.map_nil, List.sum_nil]; done)
    | exact (yCount_nil cs g θ ϑ).trans rfl
  | r :: rs, h => by
    have hr := h r (pathRefine_mem_head_aux r rs)
    rw [Scan.yCount_cons, yCount_eq_of_iff rs fun r' hr' => h r' (pathRefine_mem_tail_aux r hr'), List.map_cons,
      List.sum_cons]
    by_cases hc : F ϑ r.1 < F θ r.1
    · first
      | (rw [if_pos (hr.2 hc), if_pos hc]; done)
      | (simp [hc, hr.2 hc]; done)
    · first
      | (rw [if_neg (fun h' => hc (hr.1 h')), if_neg hc]; done)
      | (simp [hc, fun h' => hc (hr.1 h')]; done)

/-- **The counts over the leaves.** For records at or below the leaves of `s` and two functions constant on every leaf
of `s`, the records in `{g₁ > g₂}` number `Σ {κ*(l) : l ∈ L(s), g₁(l) > g₂(l)}`. -/
theorem count_eq_sum_kappa (hS : AncClosed (· ∈ S)) {g₁ g₂ : Label → ℝ}
    (h₁ : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g₁ u = g₁ l)
    (h₂ : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g₂ u = g₂ l) :
    ∀ recs : List (Label × ℕ), (∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) →
      (recs.map fun r => if g₂ r.1 < g₁ r.1 then r.2 else 0).sum =
        ∑ l ∈ leavesOf S, if g₂ l < g₁ l then kappa recs l else 0
  | [], _ => by
    rw [List.map_nil, List.sum_nil]
    first
    | (refine (Finset.sum_eq_zero fun l _ => ?_).symm
       first
       | (simp [kappa]; done)
       | (show (if g₂ l < g₁ l then (0 : ℕ) else 0) = 0
          by_cases hc : g₂ l < g₁ l
          · exact if_pos hc
          · exact if_neg hc))
    | (simp [kappa]; done)
  | r :: rs, h => by
    obtain ⟨lr, hlr, hlrr⟩ := h r (pathRefine_mem_head_aux r rs)
    have ih := count_eq_sum_kappa hS h₁ h₂ rs fun r' hr' => h r' (pathRefine_mem_tail_aux r hr')
    have hsplit : ∀ l, (if g₂ l < g₁ l then kappa (r :: rs) l else 0) =
        (if g₂ l < g₁ l ∧ AncOrSelf l r.1 then r.2 else 0) + (if g₂ l < g₁ l then kappa rs l else 0) := by
      intro l
      have hk : kappa (r :: rs) l = (if AncOrSelf l r.1 then r.2 else 0) + kappa rs l := by
        unfold kappa
        rw [List.map_cons, List.sum_cons]
      rw [hk]
      by_cases ha : g₂ l < g₁ l
      · by_cases hb : AncOrSelf l r.1
        · first
          | (simp only [if_pos ha, if_pos hb, if_pos (And.intro ha hb)]; done)
          | (simp [ha, hb]; done)
        · first
          | (simp only [if_pos ha, if_neg hb, if_neg (fun h' : g₂ l < g₁ l ∧ AncOrSelf l r.1 => hb h'.2),
              Nat.zero_add]; done)
          | (simp [ha, hb]; done)
      · first
        | (simp only [if_neg ha, if_neg (fun h' : g₂ l < g₁ l ∧ AncOrSelf l r.1 => ha h'.1), Nat.zero_add]; done)
        | (simp [ha]; done)
    have hzero : ∀ l ∈ leavesOf S, l ≠ lr → (if g₂ l < g₁ l ∧ AncOrSelf l r.1 then r.2 else 0) = 0 :=
      fun l hl hne => if_neg fun h' => hne (leafOf_unique hS ((mem_leavesOf hS).1 hl) ((mem_leavesOf hS).1 hlr)
        h'.2.2 hlrr.2)
    have hsum : (∑ l ∈ leavesOf S, if g₂ l < g₁ l then kappa (r :: rs) l else 0) =
        (if g₂ lr < g₁ lr ∧ AncOrSelf lr r.1 then r.2 else 0) +
          ∑ l ∈ leavesOf S, if g₂ l < g₁ l then kappa rs l else 0 := by
      rw [Finset.sum_congr rfl fun l _ => hsplit l, Finset.sum_add_distrib]
      first
      | (rw [Finset.sum_eq_single_of_mem lr hlr hzero]; done)
      | (rw [Finset.sum_eq_single lr hzero (fun h => absurd hlr h)]; done)
    rw [hsum, ← ih, List.map_cons, List.sum_cons, h₁ lr hlr r.1 hlrr, h₂ lr hlr r.1 hlrr]
    by_cases hc : g₂ lr < g₁ lr
    · first
      | (simp only [if_pos hc, if_pos (And.intro hc hlrr)]; done)
      | (simp [hc, hlrr]; done)
    · first
      | (simp only [if_neg hc, if_neg (fun h' : g₂ lr < g₁ lr ∧ AncOrSelf lr r.1 => hc h'.1)]; done)
      | (simp [hc]; done)

/-- **Thm-DSSC (iv).** For records at or below the leaves of `s` (the depth-`D` validation labels, or their pushforward
to the leaves), the validation points in `A_{θ,ϑ}` number `Σ {κ*(l) : l ∈ L(s), f_θ(l) > f_ϑ(l)}`; so does the scan's
count over any round's cells that meet Thm-DSSC (i) at the records (`thm_dssc_i`, through `inSet_rows` for the rows
after MinimiseLeaves). Every round is scored from the leaf counts `κ*`, partition-invariant by `kappa_perm`. -/
theorem thm_dssc_iv (hS : AncClosed (· ∈ S)) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) {recs : List (Label × ℕ)} (hrecs : ∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1)
    (θ ϑ : ι) :
    (recs.map fun r => if f ϑ r.1 < f θ r.1 then r.2 else 0).sum =
        (∑ l ∈ leavesOf S, if f ϑ l < f θ l then kappa recs l else 0) ∧
      ∀ (cs : List Label) (g : ι → Label → ℝ), (∀ r ∈ recs, InSet cs g θ ϑ r.1 ↔ f ϑ r.1 < f θ r.1) →
        yCount cs g θ ϑ recs = ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kappa recs l else 0 := by
  have h := count_eq_sum_kappa hS (hist_const hS H hf θ) (hist_const hS H hf ϑ) recs hrecs
  exact ⟨h, fun cs g hA => (yCount_eq_of_iff recs hA).trans h⟩

/-- **Thm-DSSC (iv), the internal nodes.** The internal nodes of `s` are the strict ancestors of its stored leaves. -/
theorem mem_iff_below_stored (P : PtPaving S pts) {u : Label} :
    u ∈ S ↔ ∃ a ∈ leavesOf S, Holds pts a ∧ Below u a :=
  ⟨fun hu => exists_stored_below P.anc P.out hu (P.holds u hu),
    fun ⟨_, ha, _, hb⟩ => ProveDog.RegularPaving.Union.mem_of_below_leaf P.anc ha hb⟩

/-- The maximum of `|x ∧ a|` over the stored leaves is attained at a neighbour: for stored `b ≼ a⁻ ≺ x`, `x ∧ b`
contains `b` and `x`, hence `a⁻` (Prop-Block (vi)), so `|x ∧ b| <= |x ∧ a⁻|`; symmetrically on the right. -/
theorem exists_neighbour_ge (P : PtPaving S pts) {x : Label} (hx : x ∉ S)
    (hxA : ∀ a ∈ leavesOf S, Holds pts a → ¬ AncOrSelf a x) {b : Label} (hb : b ∈ leavesOf S) (hhb : Holds pts b) :
    ∃ a, Neighbour S pts x a ∧ (join x b).length ≤ (join x a).length := by
  classical
  have hbx : ¬ AncOrSelf b x := hxA b hb hhb
  have hxb : ¬ AncOrSelf x b := by
    intro h
    have hne : x ≠ b := by
      intro e
      apply hbx
      rw [e]
      all_goals exact ancOrSelf_refl b
    exact hx (ProveDog.RegularPaving.Union.mem_of_below_leaf P.anc hb ⟨h, hne⟩)
  obtain ⟨D, hlen⟩ : ∃ D : ℕ, ∀ c ∈ leavesOf S, c.length ≤ D := by
    refine ⟨(leavesOf S).sup List.length, fun c hc => ?_⟩
    first
    | exact Finset.le_sup (f := List.length) hc
    | exact Finset.le_sup hc
  rcases not_nested_total hbx hxb with hlt | hlt
  · -- `b ≺ x`: the stored leaf of greatest block start in `[b, x)` is the left neighbour
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      ((leavesOf S).filter fun c => Holds pts c ∧ IsStrictLeftOf c x ∧ (c = b ∨ IsStrictLeftOf b c)) (lo D)
      ⟨b, Finset.mem_filter.2 ⟨hb, hhb, hlt, Or.inl rfl⟩⟩
    obtain ⟨haS, hha, hax, hba⟩ := Finset.mem_filter.1 ha
    refine ⟨a, ⟨haS, hha, Or.inl ⟨hax, fun c hc hhc hac => ?_⟩⟩, ?_⟩
    · have hbc : IsStrictLeftOf b c := by
        rcases hba with e | e
        · rw [e] at hac
          exact hac.1
        · exact leftRight_trans e hac.1
      have h1 := hmax c (Finset.mem_filter.2 ⟨hc, hhc, hac.2, Or.inr hbc⟩)
      have h2 := (strictLeft_iff_block (hlen a haS) (hlen c hc)).1 hac.1
      have h3 := lo_lt_hi D a
      omega
    · rcases hba with e | e
      · first
        | (subst e
           exact Nat.le_refl _)
        | (rw [e]
           all_goals exact Nat.le_refl _)
      · exact (join_greatest (join_ancOrSelf_left x b)
          (ancOrSelf_between e hax (join_ancOrSelf_right x b) (join_ancOrSelf_left x b))).1
  · -- `x ≺ b`: the stored leaf of least block start in `(x, b]` is the right neighbour
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image
      ((leavesOf S).filter fun c => Holds pts c ∧ IsStrictLeftOf x c ∧ (c = b ∨ IsStrictLeftOf c b)) (lo D)
      ⟨b, Finset.mem_filter.2 ⟨hb, hhb, hlt, Or.inl rfl⟩⟩
    obtain ⟨haS, hha, hxa, hab⟩ := Finset.mem_filter.1 ha
    refine ⟨a, ⟨haS, hha, Or.inr ⟨hxa, fun c hc hhc hca => ?_⟩⟩, ?_⟩
    · have hcb : IsStrictLeftOf c b := by
        rcases hab with e | e
        · rw [e] at hca
          exact hca.2
        · exact leftRight_trans hca.2 e
      have h1 := hmin c (Finset.mem_filter.2 ⟨hc, hhc, hca.1, Or.inr hcb⟩)
      have h2 := (strictLeft_iff_block (hlen c hc) (hlen a haS)).1 hca.2
      have h3 := lo_lt_hi D c
      omega
    · rcases hab with e | e
      · first
        | (subst e
           exact Nat.le_refl _)
        | (rw [e]
           all_goals exact Nat.le_refl _)
      · exact (join_greatest (join_ancOrSelf_left x b)
          (ancOrSelf_between hxa e (join_ancOrSelf_left x b) (join_ancOrSelf_right x b))).1

/-- **Thm-DSSC (iv), point location.** Let `x` lie below a leaf of `s` but in no stored leaf, and let `m` be the larger
of `|x ∧ a⁻|` and `|x ∧ a⁺|` over the stored leaves `a⁻ ≺ x ≺ a⁺` next to `x` (those that exist). Then the leaf of `s`
containing `x` is `x|_{m+1}`. -/
theorem point_location (P : PtPaving S pts) {x : Label} (hx : x ∉ S)
    (hxA : ∀ a ∈ leavesOf S, Holds pts a → ¬ AncOrSelf a x) {m : ℕ}
    (hm : ∃ a, Neighbour S pts x a ∧ (join x a).length = m)
    (hmax : ∀ a, Neighbour S pts x a → (join x a).length ≤ m) :
    truncate (m + 1) x ∈ leavesOf S ∧ AncOrSelf (truncate (m + 1) x) x := by
  obtain ⟨a₀, ha₀, hm₀⟩ := hm
  -- every stored leaf meets `x` no deeper than `m`
  have hall : ∀ b ∈ leavesOf S, Holds pts b → (join x b).length ≤ m := fun b hb hhb => by
    obtain ⟨a, ha, hle⟩ := exists_neighbour_ge P hx hxA hb hhb
    exact Nat.le_trans hle (hmax a ha)
  -- `x ∧ a₀ = x|_m` is internal: a strict ancestor of the stored leaf `a₀`
  have hux := join_ancOrSelf_left x a₀
  have hua := join_ancOrSelf_right x a₀
  have huS : join x a₀ ∈ S := ProveDog.RegularPaving.Union.mem_of_below_leaf P.anc ha₀.1
    ⟨hua, fun e => hxA a₀ ha₀.1 ha₀.2.1 (by rw [← e]; exact hux)⟩
  have hmx : m < x.length := by
    rcases Nat.lt_or_ge m x.length with hlt | hle
    · exact hlt
    · exfalso
      have e := eq_of_ancOrSelf_of_length_le hux (show x.length ≤ (join x a₀).length by omega)
      rw [e] at huS
      exact hx huS
  have htm : truncate m x = join x a₀ := by
    rw [← hm₀]
    exact hux.2
  have hpar : parent (truncate (m + 1) x) = join x a₀ := by
    rw [parent_truncate (k := m + 1) (l := x) (by omega) (by omega)]
    first
    | (rw [Nat.add_sub_cancel, htm]; done)
    | (rw [show m + 1 - 1 = m by omega, htm]; done)
  have hlx := ancOrSelf_truncate (m + 1) x
  -- `x|_{m+1}` is not internal: it would hold a stored leaf meeting `x` at depth `m + 1`
  have hnot : truncate (m + 1) x ∉ S := by
    intro hl
    obtain ⟨b, hb, hhb, hbl⟩ := exists_stored_below P.anc P.out hl (P.holds _ hl)
    have h1 := (join_greatest hlx hbl.1).1
    have h2 := hall b hb hhb
    rw [truncate_length] at h1
    omega
  exact ⟨(mem_leavesOf P.anc).2 ⟨hnot, Or.inr (by rw [hpar]; exact huS)⟩, hlx⟩

/-! ### Prop-OpCost (vii): the scan's pointer and per-record work -/

/-- For `p ≤ l.length`, `p` plus the length of `(l.drop p).takeWhile q` is at most `l.length`. -/
theorem add_takeWhile_le {α : Type*} (q : α → Bool) (l : List α) {p : ℕ} (hp : p ≤ l.length) :
    p + ((l.drop p).takeWhile q).length ≤ l.length := by
  have h1 : ((l.drop p).takeWhile q).length ≤ (l.drop p).length := by
    first
      | exact (List.takeWhile_prefix _).length_le
      | exact List.IsPrefix.length_le (List.takeWhile_prefix q)
      | exact List.length_takeWhile_le q _
      | exact List.length_takeWhile_le ..
      | exact List.IsPrefix.length_le List.takeWhile_prefix
  have h2 : (l.drop p).length = l.length - p := by
    first
    | exact List.length_drop ..
    | (rw [List.length_drop]; done)
    | (simp; done)
  omega

/-- From a pointer inside the list, the loop at line 332 stops inside the list or at its end. -/
theorem advance_le {cs : List Label} {v : Label} {p : ℕ} (hp : p ≤ cs.length) : Scan.advance cs v p ≤ cs.length := by
  first
  | (unfold Scan.advance
     exact add_takeWhile_le _ cs hp)
  | exact add_takeWhile_le _ cs hp

theorem moves_le (cs : List Label) : ∀ (vs : List Label) (p : ℕ), p ≤ cs.length → moves cs p vs + p ≤ cs.length
  | [], p, hp => by
    show 0 + p ≤ cs.length
    omega
  | v :: vs, p, hp => by
    have h1 := advance_le (v := v) hp
    have h2 : p ≤ Scan.advance cs v p := by
      first
      | (unfold Scan.advance
         omega)
      | exact Nat.le_add_right _ _
    have ih := moves_le cs vs (Scan.advance cs v p) h1
    show (Scan.advance cs v p - p) + moves cs (Scan.advance cs v p) vs + p ≤ cs.length
    omega

theorem truncTotal_le (cs : List Label) :
    ∀ (vs : List Label) (p : ℕ), truncTotal cs p vs ≤ moves cs p vs + 3 * vs.length
  | [], _ => Nat.zero_le _
  | v :: vs, p => by
    have ih := truncTotal_le cs vs (Scan.advance cs v p)
    have ht : truncs cs v p ≤ (Scan.advance cs v p - p) + 3 := by
      first
      | exact pathRefine_truncs_le_aux (Scan.advance cs v p - p)
      | (unfold truncs
         split <;> split <;> omega)
    show truncs cs v p + truncTotal cs (Scan.advance cs v p) vs ≤
      (Scan.advance cs v p - p) + moves cs (Scan.advance cs v p) vs + 3 * (vs.length + 1)
    omega

/-- The double loop over `i < j < k` runs `k(k-1)/2` times. -/
theorem loop_mul_two (k : ℕ) : (∑ i ∈ Finset.range k, (k - (i + 1))) * 2 = k * (k - 1) := by
  have e : (∑ i ∈ Finset.range k, (k - (i + 1))) = ∑ i ∈ Finset.range k, i := by
    first
    | exact (Finset.sum_congr rfl fun (i : ℕ) _ => show k - (i + 1) = k - 1 - i by omega).trans
        (Finset.sum_range_reflect (fun i => i) k)
    | exact (Finset.sum_congr rfl fun (i : ℕ) _ => show k - (i + 1) = k - 1 - i by omega).trans
        (Finset.sum_range_reflect ..)
  rw [e]
  first
  | exact Finset.sum_range_id_mul_two k
  | exact Finset.sum_range_id_mul_two ..

/-- **Prop-OpCost (vii), on `Scan`.** Over a partition's records `vs` from pointer `0`, with `M = |cs|` rows: the
pointer moves at most `M` times; the truncations number at most `M + 3V` (one per pointer move, at most three more per
record); and a record at its pointer (Lem-Scan's `before`, under (S) and (R)) costs `k(k-1)/2` density comparisons for
`k` candidates when it lies in a row, and none when it lies outside every row. -/
theorem prop_opCost_vii {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (vs : List Label) (k : ℕ) :
    moves cs 0 vs ≤ cs.length ∧ truncTotal cs 0 vs ≤ cs.length + 3 * vs.length ∧
      ∀ v : Label, ((∃ c ∈ cs, AncOrSelf c v) → cmps k cs v (Scan.before cs v) * 2 = k * (k - 1)) ∧
        ((¬ ∃ c ∈ cs, AncOrSelf c v) → cmps k cs v (Scan.before cs v) = 0) := by
  have hm := moves_le cs vs 0 (Nat.zero_le _)
  have ht := truncTotal_le cs vs 0
  refine ⟨by omega, by omega, fun v => ⟨fun hin => ?_, fun hout => ?_⟩⟩
  · first
    | (unfold cmps
       rw [if_pos ((Scan.inLeafAt_iff hcs v).2 hin)]
       exact loop_mul_two k)
    | (have e : cmps k cs v (Scan.before cs v) = ∑ i ∈ Finset.range k, (k - (i + 1)) :=
         if_pos ((Scan.inLeafAt_iff hcs v).2 hin)
       rw [e]
       exact loop_mul_two k)
  · first
    | (unfold cmps
       rw [if_neg (fun h' => hout ((Scan.inLeafAt_iff hcs v).1 h'))]
       done)
    | exact if_neg (fun h' => hout ((Scan.inLeafAt_iff hcs v).1 h'))

end ProveDog.DecisionTheory.L1MDE.PathRefine

#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.onLeaves_node
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.onLeaves_up
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.onLeaves_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.onLeaves_N
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.onLeaves_cl
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.lem_pathRefine_i
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.exists_stored_below
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.cl_not_mem
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.lem_pathRefine_ii
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.lem_pathRefine_iii
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.hist_const
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.reduce_sum
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.pass_sum
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.minimise_sum
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.lem_pathRefine_iii_keep
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.leaf_between
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.skip_flat
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.histVal_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.yatracos_cl
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.inSet_filter
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.inRows_map
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.inSet_rows
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.inSet_record
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.ind_add
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.exists_iff_sum_ne
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.inRows_minimise
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.thm_dssc_i
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.sum_filter_of_zero
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.cellVol_split
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.rowW_add
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.thm_dssc_ii
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.condR_of_onLeaves
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.thm_dssc_iii_R
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.thm_dssc_iii_first
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.kappa_append
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.kappa_perm
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.yCount_eq_of_iff
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.count_eq_sum_kappa
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.thm_dssc_iv
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.mem_iff_below_stored
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.exists_neighbour_ge
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.point_location
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.add_takeWhile_le
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.advance_le
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.moves_le
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.truncTotal_le
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.loop_mul_two
#print axioms ProveDog.DecisionTheory.L1MDE.PathRefine.prop_opCost_vii
