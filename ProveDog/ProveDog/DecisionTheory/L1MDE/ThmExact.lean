/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.SplitIfs

/-!
# Thm-Exact, exactness under distribution, the capstone: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact. Of the three layers (definitions, statements, proofs), this is the proof layer. The four
definitions (`distCount`, `seqCount`, `driverCounts`, `records`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ThmExact`,
which this module never imports. It imports the Statements layer's own Defs layers (ThmExact, Pipeline, Exact,
MergeWalk, Scan, DSSC, CertifiedSearch, Depth, RangeSafe, ThresholdPaving, CountMap, Labels); the proof modules of
Pipeline (`mbar_bound`, `localEmitted_props`, `thm_exact_pipeline`), Exact (`thm_exact_distributed`,
`parent_eq_truncate`), MergeWalk (`exists_of_mass_pos`, `mass_localCounts`, `mass_raiseD`, `raiseD_anc`,
`raiseD_depth`, `mem_support_localCounts`, `lem_merge`, `driver_atom_props`, `driver_atoms_cover`), Scan
(`scanCount_eq_yCount`), DSSC (`dssc_partition_invariant`), CertifiedSearch (`thm_certified`), Depth
(`condG_iff_gDepth_le`, `depth_invariant`), RangeSafe (`safe_cutDepth`, `cutDepth_le_of_atDepth`), ThresholdPaving
(`internal_truncate`), CountMap (`mass_add`, `mass_eq_sum`, `relabel_single`, `total_coarsen`, `atDepth_coarsen`) and
Labels (`ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_comparable`,
`eq_of_ancOrSelf_of_length_le`, `truncate_truncate`, `join_ancOrSelf_right`, `strictLeft_not_nested`,
`pairwise_or_of_mem`, `leftRight_irrefl`), all cited under their frozen Statements names, never re-proved; exactly the
Mathlib files of the Statements layer; and one tactic file, `Mathlib.Tactic.SplitIfs` (the source's `split_ifs`, in
`mass_single` and `mass_eq_sum_atoms`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/ThmExact.lean`
(namespace `ProveDog.L1MDE.ThmExact`, importing `IasCert.L1MDE.Pipeline`, `IasCert.L1MDE.Scan`,
`IasCert.L1MDE.CertifiedSearch`, `ProveDog.L1MDE.Depth` and `ProveDog.L1MDE.RangeSafe`), with `IasCert.L1MDE.Labels`,
`IasCert.L1MDE.CountMap` and `IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.ThresholdPaving`, and `IasCert.L1MDE.MergeWalk`,
`IasCert.L1MDE.Exact`, `IasCert.L1MDE.Pipeline`, `IasCert.L1MDE.DSSC`, `IasCert.L1MDE.Scan`,
`IasCert.L1MDE.CertifiedSearch`, `ProveDog.L1MDE.Depth` and `ProveDog.L1MDE.RangeSafe` as the release's
`ProveDog.DecisionTheory.L1MDE.<M>`. The statements are unchanged and in the Statements layer's order. Every hypothesis
is the statement's own. Where a proof differs from the source's:
- The source's four definitions are in the Defs layer; the source's header comment is this docstring; its 24
  `#print axioms` lines are kept, one per Statements theorem, under the new namespace.
- Names: the source's `IasCert.L1MDE.MergeWalk.ancOrSelf_of_truncate_eq`, written in full in `mass_eq_sum_atoms`,
  `output_below_atom` and `driver_record_count`, is Labels' `ancOrSelf_of_truncate_eq`, unqualified through the opened
  Labels namespace (MergeWalk's generic label lemmas moved to Labels, as did `ancOrSelf_trans`, `ancOrSelf_comparable`,
  `pairwise_or_of_mem`, `strictLeft_not_nested` and `join_ancOrSelf_right`); `IasCert.L1MDE.CertifiedSearch.arc` and
  `.thm_certified` are written `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc` and `.thm_certified`.
- Private helpers (prefix `thmExact_`): the list facts `thmExact_mem_cons_aux`, `thmExact_mem_head_aux`,
  `thmExact_mem_tail_aux`, `thmExact_mem_singleton_aux` and `thmExact_pairwise_cons_aux`, which stand for core's
  `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.mem_singleton` and `List.pairwise_cons` (whose
  argument kinds moved between the Lean pins; as in the release MergeWalk and Stream); `thmExact_mem_append_left_aux`,
  `thmExact_mem_append_right_aux` and `thmExact_mem_flatten_aux` (core's `List.mem_flatten`, one way, as in
  DSSCConditions); `thmExact_perm_mem_aux` (core's `List.Perm.mem_iff`, one way, by induction on the permutation);
  `thmExact_perm_append_nil_aux` (`(l ++ []).Perm l`, for `[recs].flatten`); `thmExact_map_congr_aux` (core's
  `List.map_congr_left`, re-proved as Stream's); `thmExact_ite_pos_aux` and `thmExact_ite_neg_aux` (core's deprecated
  `if_pos` / `if_neg`, as Depth's); `thmExact_sum_zero_aux` (a sum of zeros over a count map is zero); and the walk's
  cons equation `thmExact_walk_cons` (`rfl` against `simp only [walk]`, as Stream's `stream_walkD_cons`).
  The list-fact helpers replace the source's `List.mem_cons_self ..`, `List.mem_cons_of_mem _`, `List.mem_cons.1` and
  `rw [List.pairwise_cons] at` outright (`walk_congr`, `list_sum_map_eq_zero`, `list_sum_eq_single`,
  `thm_exact_records`, `thm_exact_records_mbar`); every other helper serves only an alternative of a `first` below.
  Inside the helpers, `first` takes `thmExact_pairwise_cons_aux`'s two constructor fields in either order of the pin,
  `thmExact_perm_mem_aux`'s `swap` case in either orientation, and `thmExact_sum_zero_aux` by `simp` against
  `unfold Finsupp.sum` with `simp` against `Finset.sum_const_zero`.
- Tactics outside the imports are replaced: `by_contra` (`mass_eq_sum_atoms`) by `by_cases`, the second branch closed
  by `.elim` of the contradiction. `simp at hy₀` on a membership in `[]` (`list_sum_eq_single`) becomes `cases hy₀`
  first.
- Where the source left an argument for unification or a later rewrite to fix, the fact is typed first: the
  `walk_congr` instance in `mergeOutput_congr` (its `cap` is not fixed by the hypothesis) is a typed `have`;
  `min_eq_left (by omega)` (`output_below_atom`) gets its type, `(show y.length ≤ u.length - 1 by omega)`, and the
  rewritten `hi` is stated as a `have` (`hiy`); the pointwise steps of
  `distCount_eq_seqCount` and `mass_driverCounts_eq` are typed `have`s (`hpt`), the second by `rw [hcnt y hy]` in
  place of `simp only`; `thm_exact_records` and `thm_exact_records_mbar` read `hcapA` and `hposA` from one `have`,
  and their `driver_atoms_cover` step is a typed `have`; `thm_exact_mbar` names the three `localEmitted_props` facts
  as `have`s (`hE`, `hloc`, `hcovL`, as `thm_exact_records_mbar` does) instead of passing them inline.
- A `rw [...]` followed by a closing tactic is written with `all_goals` (`output_below_atom`, `mass_driverCounts`), so
  a rewrite that already closes its goal does not fail.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `distCount_eq_seqCount` (`List.mem_flatten` against `thmExact_mem_flatten_aux`; `List.Perm.mem_iff` against
  `thmExact_perm_mem_aux`; `List.map_congr_left` against `thmExact_map_congr_aux`; `unfold distCount seqCount` against
  a `show`); `thm_exact`, `thm_exact_records` (`Set.ext` of `thm_exact_pipeline` against `apply Set.ext` and `intro`;
  `driver_atom_props` and `driver_atoms_cover` against the same with `(E := localEmitted δ cap part c L)`);
  `thm_exact_one_partition` (the source's `apply` with `by simp` and `List.mem_singleton` against
  `thmExact_perm_append_nil_aux` and `thmExact_mem_singleton_aux`); `walk_congr` (nil: `simp only [walk]` against
  `rfl`; cons: `simp only [walk, hj, ih h']` against `rw` with `thmExact_walk_cons` against the source's
  `simp only [walk]` then `rw`); `mergeOutput_congr` (`unfold mergeOutput emitted` against a `show`); `mass_single`
  (the source's `unfold` with `Finsupp.single_apply` closed by `simp only`, then by `split_ifs`, against
  `Finsupp.sum_single_index` as in ArcPath's `mass_single_eq`, against a `show`, `Finsupp.single_apply` and the `if`
  helpers); `driverCounts_cons` (`unfold` and `rw`, closed by `done`, against `rfl`); `mass_driverCounts` (the empty
  map by `rw` against `rfl`; the nil case by `rw` with `Finsupp.sum_zero_index` against `simp` against `rw` then
  `rfl`; the cons case by `rw` against `simp only`); `list_sum_map_eq_zero` (`simp` against `rfl`); `list_sum_eq_single`
  (`cases` against `simp at`); `list_sum_finsupp_sum` (nil: `simp` against `simp only` with `unfold Finsupp.sum` against
  `thmExact_sum_zero_aux`; cons: `simp only` then `rw` against `rfl` equations then `rw`, as Stream's; the cons case's
  bound variable `as` renamed `t`, `y :: as` to `y :: t`);
  `mass_eq_sum_atoms` (`simp only [if_pos h]` / `[if_neg h]` against the `if` helpers; the zero sum by `simp` against
  `thmExact_sum_zero_aux`; the source's `rw [if_neg hyl]; split_ifs` against `simp` against a case split with the `if`
  helpers; `if_pos hy₀l.2` and the closing `rw [if_pos ..]` / `rw [if_neg ..]`, closed by `done`, against the `if`
  helpers); `mass_driverCounts_eq` (`List.map_congr_left` against `thmExact_map_congr_aux`); `output_below_atom`
  (`simp [h0]` against `rw [h0]` with `all_goals rfl`; the source's `rw` chain with `min_eq_left` against the same
  chain through a typed `hmin` by `Nat.min_eq_left` against `hmin` by `omega`);
  `records_leaves` (`Set.ext` against `funext` with `propext`); `thm_exact_depth` (`rw [← total_coarsen]` against
  `mbar_bound` rewritten on both sides; the closing `Depth.depth_invariant` against the same after `unfold seqCount`);
  `thm_exact_mbar`, `thm_exact_records_mbar` (`thm_exact_distributed` against the same with
  `(mbar := mbar) (E := localEmitted δ cap part c L)` against `apply Set.ext`; the driver facts as in
  `thm_exact_records`); `thm_exact_depth_mbar` (`rw [total_coarsen]` against a typed rewrite; the closing step as in
  `thm_exact_depth`); `thm_exact_range`, a term proof in the source, is a tactic proof that `exact`s the source's term
  against the same with `(δ := RangeSafe.cutDepth part ls)`; `thm_exact_certified` (`rw [hdist]` under the binder
  against `intro t ht` first).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ThmExact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.Pipeline
  ProveDog.DecisionTheory.L1MDE.DSSC ProveDog.DecisionTheory.L1MDE.Scan

variable {R ι : Type*}

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, one way, as in the release MergeWalk and Stream). -/
private theorem thmExact_mem_cons_aux {α : Type*} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem thmExact_mem_head_aux {α : Type*} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem thmExact_mem_tail_aux {α : Type*} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The member of a singleton (core's `List.mem_singleton`, one way, as in DSSCConditions). -/
private theorem thmExact_mem_singleton_aux {α : Type*} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem thmExact_pairwise_cons_aux {rel : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise rel) : (∀ a' ∈ l, rel a a') ∧ l.Pairwise rel := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A member of the left part is a member of the append (as in DSSCConditions). -/
private theorem thmExact_mem_append_left_aux {α : Type*} {a : α} (l₂ : List α) :
    ∀ l₁ : List α, a ∈ l₁ → a ∈ l₁ ++ l₂
  | [], h => by cases h
  | b :: l₁, h => by
    show a ∈ b :: (l₁ ++ l₂)
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (thmExact_mem_append_left_aux l₂ l₁ h')

/-- A member of the right part is a member of the append (as in DSSCConditions). -/
private theorem thmExact_mem_append_right_aux {α : Type*} {a : α} {l₂ : List α} (h : a ∈ l₂) :
    ∀ l₁ : List α, a ∈ l₁ ++ l₂
  | [] => by
    show a ∈ l₂
    exact h
  | b :: l₁ => by
    show a ∈ b :: (l₁ ++ l₂)
    exact List.Mem.tail _ (thmExact_mem_append_right_aux h l₁)

/-- A member of a member of `ps` is a member of `ps.flatten` (core's `List.mem_flatten`, one way, as in
DSSCConditions). -/
private theorem thmExact_mem_flatten_aux {α : Type*} {a : α} {q : List α} (ha : a ∈ q) :
    ∀ ps : List (List α), q ∈ ps → a ∈ ps.flatten
  | [], h => by cases h
  | p :: ps, h => by
    show a ∈ p ++ ps.flatten
    cases h with
    | head => exact thmExact_mem_append_left_aux _ _ ha
    | tail _ h' => exact thmExact_mem_append_right_aux (thmExact_mem_flatten_aux ha ps h') p

/-- A permutation keeps every member (core's `List.Perm.mem_iff`, one way, by induction on the permutation). -/
private theorem thmExact_perm_mem_aux {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ {a : α}, a ∈ l₁ → a ∈ l₂ := by
  induction h with
  | nil =>
    intro a ha
    exact ha
  | cons x _ ih =>
    intro a ha
    rcases thmExact_mem_cons_aux ha with h1 | h1
    · rw [h1]
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h1)
  | swap x y l =>
    intro a ha
    rcases thmExact_mem_cons_aux ha with h1 | h1
    · rw [h1]
      first
      | exact List.Mem.tail _ (List.Mem.head _)
      | exact List.Mem.head _
    · rcases thmExact_mem_cons_aux h1 with h2 | h2
      · rw [h2]
        first
        | exact List.Mem.head _
        | exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ h2)
  | trans _ _ ih₁ ih₂ =>
    intro a ha
    exact ih₂ (ih₁ ha)

/-- Appending the empty list is a permutation of the list (for `[recs].flatten`, which is `recs ++ []`). -/
private theorem thmExact_perm_append_nil_aux {α : Type*} : ∀ l : List α, (l ++ []).Perm l
  | [] => List.Perm.nil
  | a :: l => by
    show (a :: (l ++ [])).Perm (a :: l)
    exact List.Perm.cons a (thmExact_perm_append_nil_aux l)

/-- Two maps that agree on a list map it alike (core's `List.map_congr_left`, re-proved as Stream's). -/
private theorem thmExact_map_congr_aux {α β : Type*} {f g : α → β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    have h1 : f a = g a := h a (thmExact_mem_head_aux _ _)
    have h2 : l.map f = l.map g := thmExact_map_congr_aux l (fun b hb => h b (thmExact_mem_tail_aux _ hb))
    show f a :: l.map f = g a :: l.map g
    rw [h1, h2]

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`, as Depth's). -/
private theorem thmExact_ite_pos_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`, as Depth's). -/
private theorem thmExact_ite_neg_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ic with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- A sum of zeros over a count map is zero (the source's `simp` closings, as in the release MergeWalk). -/
private theorem thmExact_sum_zero_aux (v : CountMap) : (v.sum fun _ _ => (0 : ℕ)) = 0 := by
  first
  | (simp; done)
  | (unfold Finsupp.sum; simp; done)
  | (unfold Finsupp.sum; exact Finset.sum_const_zero)

/-- MergeWalk's `walk` on a cons (its second equation, as Stream's `stream_walkD_cons`). -/
private theorem thmExact_walk_cons (cap : ℕ) (c : CountMap) (e : Option Label) (w x : Label) (rest : List Label) :
    walk cap c e w (x :: rest) =
      if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then walk cap c e (join w x) rest
      else w :: walk cap c (some w) x rest := by
  first
  | rfl
  | (simp only [walk]; done)

/-! ### The count half, over every round -/

/-- **Thm-DSSC (i), for every round.** Under (C), (E) (`hperm`), (S) (`hS`), (R) (`hR`) and a sorted collation
(`hcs`), the distributed count oracle is the sequential one. -/
theorem distCount_eq_seqCount (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x) :
    distCount cells f parts = seqCount cells f recs := by
  funext Θ θ ϑ
  have hpt : ∀ p ∈ parts Θ, scanCount (cells Θ) (f Θ) θ ϑ 0 p = yCount (cells Θ) (f Θ) θ ϑ p := by
    intro p hp
    have hRp : ∀ r ∈ p, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x := by
      intro r hr x hx
      have hrf : r ∈ (parts Θ).flatten := by
        first
        | exact List.mem_flatten.2 ⟨p, hp, hr⟩
        | exact thmExact_mem_flatten_aux hr (parts Θ) hp
      have hrr : r ∈ recs := by
        first
        | exact (hperm Θ).mem_iff.1 hrf
        | exact thmExact_perm_mem_aux (hperm Θ) hrf
      exact hR Θ r hrr x hx
    exact scanCount_eq_yCount (hcs Θ) (f Θ) θ ϑ (hS Θ p hp) hRp
  have hmap : (parts Θ).map (scanCount (cells Θ) (f Θ) θ ϑ 0) = (parts Θ).map (yCount (cells Θ) (f Θ) θ ϑ) := by
    first
    | exact List.map_congr_left hpt
    | exact thmExact_map_congr_aux (parts Θ) hpt
  first
  | (unfold distCount seqCount
     rw [hmap]
     exact dssc_partition_invariant (cells Θ) (f Θ) θ ϑ recs (parts Θ) (hperm Θ))
  | (show ((parts Θ).map (scanCount (cells Θ) (f Θ) θ ϑ 0)).sum = yCount (cells Θ) (f Θ) θ ϑ recs
     rw [hmap]
     exact dssc_partition_invariant (cells Θ) (f Θ) θ ϑ recs (parts Θ) (hperm Θ))

/-! ### The capstone -/

variable {D cap : ℕ} {c : CountMap}

/-- **Thm-Exact.** The merge half (the partitions' local walks `W(delta)`, raised, collected, sorted and walked by the
driver, against SEBTreeMC with `m_n = 1 + ceil(D n / cap)`) and the count half (each round's scans over any
partitioning of the validation records), composed. (i) The merged histogram is the set of point-holding leaves of the
terminal state `S` of SEBTreeMC, the sequential one. (ii)-(iv) Every selection procedure that reads the merged histogram
and the round counts returns, on the distributed run, what it returns on the sequential run. -/
theorem thm_exact {β : Type*} (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set Label → (R → ι → ι → ℕ) → β) :
    mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (mergeOutput cap c y0 ys) (distCount cells f parts) =
        search {u | u ∈ leavesOf S ∧ 0 < mass c u} (seqCount cells f recs) := by
  have hm : mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    first
    | exact Set.ext (thm_exact_pipeline hc hG hcap hδD hsafe L hnone hsome y0 ys hsort hlist hr hstop)
    | (apply Set.ext
       intro u
       exact thm_exact_pipeline hc hG hcap hδD hsafe L hnone hsome y0 ys hsort hlist hr hstop u)
  refine ⟨hm, ?_⟩
  rw [hm, distCount_eq_seqCount cells f parts recs hcs hperm hS hR]

/-- **Every grouping.** Two partitionings of the validation records, each meeting (C), (E), (S), give the same count
oracle, hence the same estimate from any selection procedure. -/
theorem thm_exact_regroup {β : Type*} (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts₁ parts₂ : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm₁ : ∀ Θ, (parts₁ Θ).flatten.Perm recs) (hperm₂ : ∀ Θ, (parts₂ Θ).flatten.Perm recs)
    (hS₁ : ∀ Θ, ∀ p ∈ parts₁ Θ, Sorted (p.map (·.1))) (hS₂ : ∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : (R → ι → ι → ℕ) → β) :
    search (distCount cells f parts₁) = search (distCount cells f parts₂) := by
  rw [distCount_eq_seqCount cells f parts₁ recs hcs hperm₁ hS₁ hR,
    distCount_eq_seqCount cells f parts₂ recs hcs hperm₂ hS₂ hR]

/-- **One partition.** The distributed estimate is that of a run with one partition per round, holding all the
records, sorted. -/
theorem thm_exact_one_partition {β : Type*} (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1))) (hrecs : Sorted (recs.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : (R → ι → ι → ℕ) → β) :
    search (distCount cells f parts) = search (distCount cells f fun _ => [recs]) := by
  first
  | (apply thm_exact_regroup cells f parts (fun _ => [recs]) recs hcs hperm (fun _ => by simp) hS
       (fun _ p hp => by
         rw [List.mem_singleton.1 hp]
         exact hrecs) hR
     done)
  | (have hperm₂ : ∀ _ : R, [recs].flatten.Perm recs := fun _ => thmExact_perm_append_nil_aux recs
     have hS₂ : ∀ _ : R, ∀ p ∈ [recs], Sorted (p.map (·.1)) := by
       intro _ p hp
       rw [thmExact_mem_singleton_aux hp]
       exact hrecs
     exact thm_exact_regroup cells f parts (fun _ => [recs]) recs hcs hperm hperm₂ hS hS₂ hR search)

/-! ### The driver walk over the counts its records carry

The driver receives from the partitions records `(y, cnt y)`: each raised local output `y` with the count its partition
attached. Its count of a node is the sum of the carried counts of the records below the node: the records as a count
map, `driverCounts cnt (y0 :: ys)`. The walk reads counts only at ancestors-or-self of its atoms (`walk_congr`), and
there the records' counts are the global counts (`mass_driverCounts_eq`). -/

/-- **The walk reads only the counts of its atoms' ancestors.** Two count maps that give every ancestor-or-self of a
remaining atom the same count give the same walk. -/
theorem walk_congr {c₁ c₂ : CountMap} (rest : List Label) :
    (∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) →
      ∀ (e : Option Label) (w : Label), walk cap c₁ e w rest = walk cap c₂ e w rest := by
  induction rest with
  | nil =>
    intro _ e w
    first
    | (simp only [walk]; done)
    | rfl
  | cons x rest ih =>
    intro h e w
    have hj : mass c₁ (join w x) = mass c₂ (join w x) :=
      h (join w x) x (thmExact_mem_head_aux x rest) (join_ancOrSelf_right w x)
    have h' : ∀ u, ∀ y ∈ rest, AncOrSelf u y → mass c₁ u = mass c₂ u :=
      fun u y hy huy => h u y (thmExact_mem_tail_aux x hy) huy
    first
    | (simp only [walk, hj, ih h']; done)
    | (rw [thmExact_walk_cons cap c₁ e w x rest, thmExact_walk_cons cap c₂ e w x rest, hj, ih h' e (join w x),
         ih h' (some w) x])
    | (simp only [walk]
       rw [hj, ih h' e (join w x), ih h' (some w) x])

/-- **The merge reads only the counts of its atoms' ancestors.** -/
theorem mergeOutput_congr {c₁ c₂ : CountMap} (x0 : Label) (rest : List Label)
    (h : ∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) :
    mergeOutput cap c₁ x0 rest = mergeOutput cap c₂ x0 rest := by
  have hw : walk cap c₁ none x0 rest = walk cap c₂ none x0 rest := walk_congr rest h none x0
  first
  | (unfold mergeOutput emitted
     rw [hw])
  | (show raise {o | o ∈ walk cap c₁ none x0 rest} '' {o | o ∈ walk cap c₁ none x0 rest} =
       raise {o | o ∈ walk cap c₂ none x0 rest} '' {o | o ∈ walk cap c₂ none x0 rest}
     rw [hw])

/-- `#(u)` of a single record `(y, n)`: `n` if `y` lies at or below `u`, else `0`. -/
theorem mass_single (y : Label) (n : ℕ) (u : Label) :
    mass (Finsupp.single y n) u = if truncate u.length y = u then n else 0 := by
  first
  | (unfold mass coarsen
     rw [relabel_single]
     first
     | (simp only [Finsupp.single_apply]; done)
     | (simp only [Finsupp.single_apply]; split_ifs <;> rfl))
  | (rw [mass_eq_sum, Finsupp.sum_single_index] <;> simp; done)
  | (have e : mass (Finsupp.single y n) u = Finsupp.single (truncate u.length y) n u := by
       show relabel (truncate u.length) (Finsupp.single y n) u = _
       rw [relabel_single]
     rw [e, Finsupp.single_apply]
     all_goals
       by_cases h : truncate u.length y = u
       · simp only [thmExact_ite_pos_aux h]
       · simp only [thmExact_ite_neg_aux h])

theorem driverCounts_cons (cnt : Label → ℕ) (y : Label) (as : List Label) :
    driverCounts cnt (y :: as) = Finsupp.single y (cnt y) + driverCounts cnt as := by
  first
  | (unfold driverCounts
     rw [List.map_cons, List.sum_cons]
     done)
  | rfl

/-- The driver's count of a node: the sum of the carried counts of the records at or below it. -/
theorem mass_driverCounts (cnt : Label → ℕ) (as : List Label) (u : Label) :
    mass (driverCounts cnt as) u = (as.map fun y => if truncate u.length y = u then cnt y else 0).sum := by
  induction as with
  | nil =>
    have h0 : driverCounts cnt [] = 0 := by
      first
      | (unfold driverCounts
         rw [List.map_nil, List.sum_nil]
         done)
      | rfl
    first
    | (rw [h0, mass_eq_sum, Finsupp.sum_zero_index, List.map_nil, List.sum_nil]; done)
    | (rw [h0]; simp [mass_eq_sum]; done)
    | (rw [h0, mass_eq_sum, Finsupp.sum_zero_index]
       all_goals rfl)
  | cons y as ih =>
    first
    | (rw [driverCounts_cons, mass_add, mass_single, ih, List.map_cons, List.sum_cons]; done)
    | (simp only [driverCounts_cons, mass_add, mass_single, ih, List.map_cons, List.sum_cons]; done)

theorem list_sum_map_eq_zero (Q : Label → ℕ) : ∀ t : List Label, (∀ y ∈ t, Q y = 0) → (t.map Q).sum = 0
  | [], _ => by
    first
    | (simp; done)
    | rfl
  | y :: t, h => by
    rw [List.map_cons, List.sum_cons, h y (thmExact_mem_head_aux _ _),
      list_sum_map_eq_zero Q t (fun z hz => h z (thmExact_mem_tail_aux _ hz)), Nat.add_zero]

/-- Over a strictly left-right sorted list (no label twice), a sum with one nonzero term is that term. -/
theorem list_sum_eq_single (Q : Label → ℕ) {y₀ : Label} : ∀ (as : List Label), as.Pairwise IsStrictLeftOf →
    y₀ ∈ as → (∀ y ∈ as, y ≠ y₀ → Q y = 0) → (as.map Q).sum = Q y₀
  | [], _, hy₀, _ => by
    first
    | cases hy₀
    | (simp at hy₀; done)
  | a :: t, has, hy₀, hQ => by
    have has' := thmExact_pairwise_cons_aux has
    rw [List.map_cons, List.sum_cons]
    rcases thmExact_mem_cons_aux hy₀ with h | h
    · have hz : (t.map Q).sum = 0 := by
        apply list_sum_map_eq_zero Q t
        intro y hy
        apply hQ y (thmExact_mem_tail_aux _ hy)
        intro hyy
        have h1 := has'.1 y hy
        rw [hyy, h] at h1
        exact leftRight_irrefl a h1
      rw [hz, Nat.add_zero, h]
    · have hQa : Q a = 0 := by
        apply hQ a (thmExact_mem_head_aux _ _)
        intro hay
        have h1 := has'.1 y₀ h
        rw [← hay] at h1
        exact leftRight_irrefl a h1
      rw [hQa, Nat.zero_add]
      exact list_sum_eq_single Q t has'.2 h (fun y hy hne => hQ y (thmExact_mem_tail_aux _ hy) hne)

/-- A list of sums over one count map is the sum over the map of the list. -/
theorem list_sum_finsupp_sum (v : CountMap) (F : Label → ℕ) (H : Label → Label → ℕ → ℕ)
    (hF : ∀ y, F y = v.sum (H y)) :
    ∀ as : List Label, (as.map F).sum = v.sum fun l n => (as.map fun y => H y l n).sum
  | [] => by
    first
    | (simp; done)
    | (simp only [List.map_nil, List.sum_nil]; unfold Finsupp.sum; simp; done)
    | (simp only [List.map_nil, List.sum_nil]
       exact (thmExact_sum_zero_aux v).symm)
  | y :: t => by
    first
    | (simp only [List.map_cons, List.sum_cons]
       rw [list_sum_finsupp_sum v F H hF t, hF y, ← Finsupp.sum_add]
       done)
    | (have e1 : ((y :: t).map F).sum = F y + (t.map F).sum := rfl
       have e2 : (v.sum fun l n => ((y :: t).map fun y => H y l n).sum) =
           v.sum fun l n => H y l n + (t.map fun y => H y l n).sum := rfl
       rw [e1, e2, list_sum_finsupp_sum v F H hF t, hF y, ← Finsupp.sum_add])

/-- **The atoms partition every count above them.** For atoms in strictly left-right order covering the stored labels,
an ancestor-or-self `u` of an atom holds exactly the points of the atoms at or below it. -/
theorem mass_eq_sum_atoms (as : List Label) (has : as.Pairwise IsStrictLeftOf)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) {u x : Label} (hx : x ∈ as) (hux : AncOrSelf u x) :
    (as.map fun y => if truncate u.length y = u then mass c y else 0).sum = mass c u := by
  have hanti : ∀ y ∈ as, ∀ y' ∈ as, y ≠ y' → ¬ AncOrSelf y y' := by
    intro y hy y' hy' hne
    rcases pairwise_or_of_mem as has y y' hy hy' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  have hF : ∀ y, (if truncate u.length y = u then mass c y else 0) =
      c.sum fun l n => if truncate u.length y = u then (if truncate y.length l = y then n else 0) else 0 := by
    intro y
    by_cases h : truncate u.length y = u
    · first
      | (simp only [if_pos h]
         exact mass_eq_sum c y)
      | (simp only [thmExact_ite_pos_aux h]
         exact mass_eq_sum c y)
    · first
      | (simp only [if_neg h]
         first
         | (simp; done)
         | (unfold Finsupp.sum; simp; done))
      | (simp only [thmExact_ite_neg_aux h]
         exact (thmExact_sum_zero_aux c).symm)
  calc (as.map fun y => if truncate u.length y = u then mass c y else 0).sum
      = c.sum fun l n => (as.map fun y =>
          if truncate u.length y = u then (if truncate y.length l = y then n else 0) else 0).sum :=
        list_sum_finsupp_sum c _ _ hF as
    _ = c.sum fun l n => if truncate u.length l = u then n else 0 := by
        apply Finsupp.sum_congr
        intro l hl
        show (as.map fun y =>
            if truncate u.length y = u then (if truncate y.length l = y then c l else 0) else 0).sum =
          if truncate u.length l = u then c l else 0
        obtain ⟨y₀, hy₀, hy₀l⟩ := hcov l hl
        have hzero : ∀ y ∈ as, y ≠ y₀ →
            (if truncate u.length y = u then (if truncate y.length l = y then c l else 0) else 0) = 0 := by
          intro y hy hne
          have hyl : ¬ truncate y.length l = y := by
            intro h
            rcases ancOrSelf_comparable (ancOrSelf_of_truncate_eq h) hy₀l with h' | h'
            · exact hanti y hy y₀ hy₀ hne h'
            · exact hanti y₀ hy₀ y hy (Ne.symm hne) h'
          first
          | (rw [if_neg hyl]; split_ifs <;> rfl)
          | (simp [hyl]; done)
          | (by_cases hu : truncate u.length y = u
             · rw [thmExact_ite_pos_aux hu, thmExact_ite_neg_aux hyl]
             · rw [thmExact_ite_neg_aux hu])
        rw [list_sum_eq_single _ as has hy₀ hzero]
        have hin : (if truncate y₀.length l = y₀ then c l else 0) = c l := by
          first
          | exact if_pos hy₀l.2
          | exact thmExact_ite_pos_aux hy₀l.2
        rw [hin]
        by_cases hul : truncate u.length l = u
        · have huy : AncOrSelf u y₀ := by
            rcases ancOrSelf_comparable (ancOrSelf_of_truncate_eq hul) hy₀l with h | h
            · exact h
            · have hyx : y₀ = x := by
                by_cases hne : y₀ = x
                · exact hne
                · exact (hanti y₀ hy₀ x hx hne (ancOrSelf_trans h hux)).elim
              rw [hyx]
              exact hux
          first
          | (rw [if_pos huy.2, if_pos hul]; done)
          | rw [thmExact_ite_pos_aux huy.2, thmExact_ite_pos_aux hul]
        · have huy : ¬ truncate u.length y₀ = u := fun h =>
            hul (ancOrSelf_trans (ancOrSelf_of_truncate_eq h) hy₀l).2
          first
          | (rw [if_neg huy, if_neg hul]; done)
          | rw [thmExact_ite_neg_aux huy, thmExact_ite_neg_aux hul]
    _ = mass c u := (mass_eq_sum c u).symm

/-- **The driver's counts are the global counts on every node the walk reads.** If each listed atom's record carries
the atom's global count, the driver's count map gives every ancestor-or-self of an atom its global count. -/
theorem mass_driverCounts_eq (cnt : Label → ℕ) (as : List Label) (has : as.Pairwise IsStrictLeftOf)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) (hcnt : ∀ y ∈ as, cnt y = mass c y)
    {u x : Label} (hx : x ∈ as) (hux : AncOrSelf u x) : mass (driverCounts cnt as) u = mass c u := by
  have hpt : ∀ y ∈ as, (if truncate u.length y = u then cnt y else 0) =
      (if truncate u.length y = u then mass c y else 0) := by
    intro y hy
    rw [hcnt y hy]
  have hmap : (as.map fun y => if truncate u.length y = u then cnt y else 0) =
      as.map fun y => if truncate u.length y = u then mass c y else 0 := by
    first
    | exact List.map_congr_left hpt
    | exact thmExact_map_congr_aux as hpt
  rw [mass_driverCounts, hmap]
  exact mass_eq_sum_atoms as has hcov hx hux

/-- **Every point-holding leaf lies at or above an atom.** Over atoms within `cap` that cover the stored labels, a leaf
of `s*` holding a point is an ancestor-or-self of one of them (an atom strictly above a leaf would make the leaf's
parent, below the atom, hold more than `cap` points). -/
theorem output_below_atom (hc : AtDepth D c) {as : List Label} (hcapA : ∀ y ∈ as, mass c y ≤ cap)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) {u : Label} (hleaf : IsLeaf cap c u)
    (hpos : 0 < mass c u) : ∃ y ∈ as, AncOrSelf u y := by
  obtain ⟨l, hl, hul⟩ := exists_of_mass_pos hpos
  obtain ⟨y, hy, hyl⟩ := hcov l hl
  refine ⟨y, hy, ?_⟩
  rcases ancOrSelf_comparable (ancOrSelf_of_truncate_eq hul) hyl with h | h
  · exact h
  · by_cases hlen : u.length ≤ y.length
    · rw [eq_of_ancOrSelf_of_length_le h hlen]
      all_goals exact ancOrSelf_refl u
    · exfalso
      rcases hleaf.2 with h0 | hp
      · have h0' : u.length = 0 := by
          first
          | (simp [h0]; done)
          | (rw [h0]
             all_goals rfl)
        omega
      · have hi := internal_truncate hc y.length hp
        have hiy : Internal cap c y := by
          first
          | (rw [parent_eq_truncate, truncate_truncate, min_eq_left (show y.length ≤ u.length - 1 by omega), h.2] at hi
             exact hi)
          | (have hmin : min y.length (u.length - 1) = y.length :=
               Nat.min_eq_left (show y.length ≤ u.length - 1 by omega)
             rw [parent_eq_truncate, truncate_truncate, hmin, h.2] at hi
             exact hi)
          | (have hmin : min y.length (u.length - 1) = y.length := by omega
             rw [parent_eq_truncate, truncate_truncate, hmin, h.2] at hi
             exact hi)
        have hi' : cap < mass c y := hiy
        have hy' := hcapA y hy
        omega

/-- **The records carry the global counts.** Under a safe `delta`, the count a partition attaches to the raised version
of an emitted subtree (the subtree's local count) is the global count of that driver atom. -/
theorem driver_record_count (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (hsafe : SafeDepth part δ c) (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {y : Label} (hy : y ∈ driverAtoms δ (localEmitted δ cap part c L)) : cnt y = mass c y := by
  have hE := fun p => (localEmitted_props hc hG hδD L hnone hsome p).1
  have hloc := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1
  have hcovL := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2
  obtain ⟨p, e, he, rfl⟩ := hy
  obtain ⟨-, hpos, hδ⟩ := hloc p e he
  have hmeq := mass_raiseD (hE p) (hcovL p) he hδ
  obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
  rw [mem_support_localCounts] at hl
  have hry : AncOrSelf (raiseD δ (localEmitted δ cap part c L p) e) l :=
    ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
  have hglob := mass_localCounts hsafe (raiseD_depth (hE p) he hδ) hl.1 hry
  rw [hl.2] at hglob
  rw [hcnt p e he, ← hglob, hmeq]

/-- The records of the point-holding leaves of `S` are the sequential merged histogram `Depth.seqHist`. -/
theorem records_leaves (v : CountMap) (S : Finset Label) :
    records v {u | u ∈ leavesOf S ∧ 0 < mass v u} = Depth.seqHist v S := by
  first
  | (apply Set.ext
     intro r
     constructor
     · rintro ⟨⟨h1, h2⟩, h3⟩
       exact ⟨h1, h2, h3⟩
     · rintro ⟨h1, h2, h3⟩
       exact ⟨⟨h1, h2⟩, h3⟩)
  | (funext r
     exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)

/-- **Thm-Exact, over the records' own counts.** The hypotheses of `thm_exact`, and the count `cnt y` each driver
record carries, attached by its partition (`hcnt`: the local count of the emitted subtree). The driver walks its
records, reading the counts they carry (`driverCounts`), not the global map. (i) The merged histogram is the set of
point-holding leaves of the terminal state `S` of SEBTreeMC, and its records, each leaf with the count the driver
computes from the records, are those leaves with their counts `#(u)`: `s*` with its stored leaves and their counts.
(ii)-(iv) Every selection procedure that reads the histogram's records and the round counts returns, on the
distributed run, what it returns on the sequential run. -/
theorem thm_exact_records {β : Type*} (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  have hE := fun p => (localEmitted_props hc hG hδD L hnone hsome p).1
  have hloc := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1
  have hcovL := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2
  have hcntA : ∀ y ∈ y0 :: ys, cnt y = mass c y := fun y hy =>
    driver_record_count hc hG hδD hsafe L hnone hsome cnt hcnt ((hlist y).1 hy)
  have hprops : ∀ y ∈ y0 :: ys, mass c y ≤ cap ∧ 0 < mass c y := by
    intro y hy
    first
    | exact driver_atom_props hE hloc hcovL hsafe ((hlist y).1 hy)
    | exact driver_atom_props (E := localEmitted δ cap part c L) hE hloc hcovL hsafe ((hlist y).1 hy)
  have hcapA : ∀ y ∈ y0 :: ys, mass c y ≤ cap := fun y hy => (hprops y hy).1
  have hposA : ∀ y ∈ y0 :: ys, 0 < mass c y := fun y hy => (hprops y hy).2
  have hcovA : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l := by
    intro l hl
    have hcov' : ∃ y ∈ driverAtoms δ (localEmitted δ cap part c L), AncOrSelf y l := by
      first
      | exact driver_atoms_cover hE hloc hcovL l hl
      | exact driver_atoms_cover (E := localEmitted δ cap part c L) hE hloc hcovL l hl
    obtain ⟨y, hy, hyl⟩ := hcov'
    exact ⟨y, (hlist y).2 hy, hyl⟩
  have hmassD : ∀ u, ∀ x ∈ y0 :: ys, AncOrSelf u x → mass (driverCounts cnt (y0 :: ys)) u = mass c u :=
    fun u x hx hux => mass_driverCounts_eq cnt (y0 :: ys) hsort hcovA hcntA hx hux
  have hmo : mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = mergeOutput cap c y0 ys :=
    mergeOutput_congr y0 ys (fun u x hx hux => hmassD u x (thmExact_mem_tail_aux _ hx) hux)
  have hm : mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    first
    | exact Set.ext (thm_exact_pipeline hc hG hcap hδD hsafe L hnone hsome y0 ys hsort hlist hr hstop)
    | (apply Set.ext
       intro u
       exact thm_exact_pipeline hc hG hcap hδD hsafe L hnone hsome y0 ys hsort hlist hr hstop u)
  obtain ⟨hleafM, -, hposM⟩ := lem_merge hc y0 ys hsort hcapA hposA hcovA
  have hcounts : ∀ u ∈ mergeOutput cap c y0 ys, mass (driverCounts cnt (y0 :: ys)) u = mass c u := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := output_below_atom hc hcapA hcovA (hleafM u hu) (hposM u hu)
    exact hmassD u x hx hux
  have hrec : records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
      records c {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    rw [hmo, ← hm]
    apply Set.ext
    intro r
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1).symm⟩
  refine ⟨hmo.trans hm, hrec, ?_⟩
  rw [hrec, distCount_eq_seqCount cells f parts recs hcs hperm hS hR]

/-- **Thm-Exact at every depth past the (G)-depth** (Lem-Depth (iii), "so by Thm-Exact"). The training points are a
count map `c` at a finest depth `M` with (G) there; the run is at a depth `D` with `gDepth <= D <= M`, on the
depth-`D` counts `coarsen D c`, the validation records labelled at `D` (their depth-`M` labels truncated), and the
hypotheses of `thm_exact_records` at `D`. If every round's cells are nodes of `s*` (`hcell`), the distributed run at
`D` returns, for every selection procedure reading the histogram's records and the round counts, what the sequential
run at `M` returns (any terminal run `SM` of SEBTreeMC at `M`). `search` does not read `D`: it is a function of the
records and the round counts alone ((X7)). `hR` is stated on the records labelled at `D`; it holds
whenever the records have depth at least `D` and every cell has depth at most `D` (as `hcell` gives), and is kept as a
hypothesis. -/
theorem thm_exact_depth {β : Type*} {M : ℕ} (hc : AtDepth M c) (hG : CondG M cap c)
    (hgD : Depth.gDepth cap c M ≤ D) (hDM : D ≤ M) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ (coarsen D c))
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p (coarsen D c)).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p (coarsen D c)).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part (coarsen D c) L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part (coarsen D c) L p,
      cnt (raiseD δ (localEmitted δ cap part (coarsen D c) L p) e) = mass (localCounts part p (coarsen D c)) e)
    {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap (1 + (D * total (coarsen D c) + cap - 1) / cap) (coarsen D c) k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total (coarsen D c) + cap - 1) / cap) (coarsen D c) S S')
    {mM kM : ℕ} {SM : Finset Label} (hmM : M * (total c / (cap + 1)) < mM)
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm (recs.map fun r => (truncate D r.1, r.2)))
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs.map (fun r => (truncate D r.1, r.2)), ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
        (distCount cells f parts) =
      search (Depth.seqHist c SM) (seqCount cells f recs) := by
  have hcD : AtDepth D (coarsen D c) := atDepth_coarsen hc hDM
  have hGD : CondG D cap (coarsen D c) := (Depth.condG_iff_gDepth_le hc hG hDM).2 hgD
  have hmD : D * (total c / (cap + 1)) < 1 + (D * total (coarsen D c) + cap - 1) / cap := by
    first
    | (rw [← total_coarsen D c]
       exact mbar_bound hcap D _)
    | (have e : total (coarsen D c) = total c := total_coarsen D c
       have hb := mbar_bound hcap D (total (coarsen D c))
       rw [e] at hb ⊢
       exact hb)
  have h1 := (thm_exact_records hcD hGD hcap hδD hsafe L hnone hsome y0 ys hsort hlist cnt hcnt hr hstop
    cells f parts (recs.map fun r => (truncate D r.1, r.2)) hcs hperm hS hR search).2.2
  rw [h1, records_leaves (coarsen D c) S]
  first
  | exact Depth.depth_invariant hc hG hgD hDM hmD hmM hr hstop hrM hstopM cells f recs hcell search
  | (unfold seqCount
     exact Depth.depth_invariant hc hG hgD hDM hmD hmM hr hstop hrM hstopM cells f recs hcell search)

/-! ### Any leaf cap, range partitioning, Thm-Certified

Every leaf cap `mbar > D * floor(n' / (cap + 1))`, `cap = 0` included (the earlier theorems fix
`mbar = 1 + ceil(D n' / cap)` and need `cap >= 1`); the instance at range partitioning's least safe depth limit;
Thm-Certified plugged in. -/

/-- **Thm-Exact, any leaf cap**. The statement of `thm_exact` for every run of SEBTreeMC with leaf cap
`mbar > D * floor(n' / (cap + 1))` (Lem-SEB), with no `cap >= 1`. -/
theorem thm_exact_mbar {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set Label → (R → ι → ι → ℕ) → β) :
    mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (mergeOutput cap c y0 ys) (distCount cells f parts) =
        search {u | u ∈ leavesOf S ∧ 0 < mass c u} (seqCount cells f recs) := by
  have hE := fun p => (localEmitted_props hc hG hδD L hnone hsome p).1
  have hloc := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1
  have hcovL := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2
  have hmL : mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    first
    | exact Set.ext (thm_exact_distributed hc hG hm hsafe hE hloc hcovL y0 ys hsort hlist hr hstop)
    | exact Set.ext (thm_exact_distributed (mbar := mbar) (E := localEmitted δ cap part c L) hc hG hm hsafe hE hloc
        hcovL y0 ys hsort hlist hr hstop)
    | (apply Set.ext
       intro u
       exact thm_exact_distributed hc hG hm hsafe hE hloc hcovL y0 ys hsort hlist hr hstop u)
  refine ⟨hmL, ?_⟩
  rw [hmL, distCount_eq_seqCount cells f parts recs hcs hperm hS hR]

/-- **Thm-Exact over the records' own counts, any leaf cap**. The statement of `thm_exact_records` for every run of
SEBTreeMC with leaf cap `mbar > D * floor(n' / (cap + 1))`, with no `cap >= 1`. -/
theorem thm_exact_records_mbar {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  have hE := fun p => (localEmitted_props hc hG hδD L hnone hsome p).1
  have hloc := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1
  have hcovL := fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2
  have hcntA : ∀ y ∈ y0 :: ys, cnt y = mass c y := fun y hy =>
    driver_record_count hc hG hδD hsafe L hnone hsome cnt hcnt ((hlist y).1 hy)
  have hprops : ∀ y ∈ y0 :: ys, mass c y ≤ cap ∧ 0 < mass c y := by
    intro y hy
    first
    | exact driver_atom_props hE hloc hcovL hsafe ((hlist y).1 hy)
    | exact driver_atom_props (E := localEmitted δ cap part c L) hE hloc hcovL hsafe ((hlist y).1 hy)
  have hcapA : ∀ y ∈ y0 :: ys, mass c y ≤ cap := fun y hy => (hprops y hy).1
  have hposA : ∀ y ∈ y0 :: ys, 0 < mass c y := fun y hy => (hprops y hy).2
  have hcovA : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l := by
    intro l hl
    have hcov' : ∃ y ∈ driverAtoms δ (localEmitted δ cap part c L), AncOrSelf y l := by
      first
      | exact driver_atoms_cover hE hloc hcovL l hl
      | exact driver_atoms_cover (E := localEmitted δ cap part c L) hE hloc hcovL l hl
    obtain ⟨y, hy, hyl⟩ := hcov'
    exact ⟨y, (hlist y).2 hy, hyl⟩
  have hmassD : ∀ u, ∀ x ∈ y0 :: ys, AncOrSelf u x → mass (driverCounts cnt (y0 :: ys)) u = mass c u :=
    fun u x hx hux => mass_driverCounts_eq cnt (y0 :: ys) hsort hcovA hcntA hx hux
  have hmo : mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = mergeOutput cap c y0 ys :=
    mergeOutput_congr y0 ys (fun u x hx hux => hmassD u x (thmExact_mem_tail_aux _ hx) hux)
  have hmL : mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    first
    | exact Set.ext (thm_exact_distributed hc hG hm hsafe hE hloc hcovL y0 ys hsort hlist hr hstop)
    | exact Set.ext (thm_exact_distributed (mbar := mbar) (E := localEmitted δ cap part c L) hc hG hm hsafe hE hloc
        hcovL y0 ys hsort hlist hr hstop)
    | (apply Set.ext
       intro u
       exact thm_exact_distributed hc hG hm hsafe hE hloc hcovL y0 ys hsort hlist hr hstop u)
  obtain ⟨hleafM, -, hposM⟩ := lem_merge hc y0 ys hsort hcapA hposA hcovA
  have hcounts : ∀ u ∈ mergeOutput cap c y0 ys, mass (driverCounts cnt (y0 :: ys)) u = mass c u := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := output_below_atom hc hcapA hcovA (hleafM u hu) (hposM u hu)
    exact hmassD u x hx hux
  have hrec : records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
      records c {u | u ∈ leavesOf S ∧ 0 < mass c u} := by
    rw [hmo, ← hmL]
    apply Set.ext
    intro r
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1).symm⟩
  refine ⟨hmo.trans hmL, hrec, ?_⟩
  rw [hrec, distCount_eq_seqCount cells f parts recs hcs hperm hS hR]

/-- **Thm-Exact at every depth past the (G)-depth, any leaf cap**. The statement of `thm_exact_depth` for every run
of SEBTreeMC at `D` with leaf cap `mbar > D * floor(n' / (cap + 1))`, with no `cap >= 1`. `search` does not read
`D`. -/
theorem thm_exact_depth_mbar {β : Type*} {M mbar : ℕ} (hc : AtDepth M c) (hG : CondG M cap c)
    (hgD : Depth.gDepth cap c M ≤ D) (hDM : D ≤ M) (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ (coarsen D c))
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p (coarsen D c)).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p (coarsen D c)).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part (coarsen D c) L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part (coarsen D c) L p,
      cnt (raiseD δ (localEmitted δ cap part (coarsen D c) L p) e) = mass (localCounts part p (coarsen D c)) e)
    {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar (coarsen D c) k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar (coarsen D c) S S')
    {mM kM : ℕ} {SM : Finset Label} (hmM : M * (total c / (cap + 1)) < mM)
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm (recs.map fun r => (truncate D r.1, r.2)))
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs.map (fun r => (truncate D r.1, r.2)), ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
        (distCount cells f parts) =
      search (Depth.seqHist c SM) (seqCount cells f recs) := by
  have hcD : AtDepth D (coarsen D c) := atDepth_coarsen hc hDM
  have hGD : CondG D cap (coarsen D c) := (Depth.condG_iff_gDepth_le hc hG hDM).2 hgD
  have hmD : D * (total (coarsen D c) / (cap + 1)) < mbar := by
    first
    | (rw [total_coarsen]
       exact hm)
    | (have e : total (coarsen D c) = total c := total_coarsen D c
       rw [e]
       exact hm)
  have h1 := (thm_exact_records_mbar hcD hGD hmD hδD hsafe L hnone hsome y0 ys hsort hlist cnt hcnt hr hstop
    cells f parts (recs.map fun r => (truncate D r.1, r.2)) hcs hperm hS hR search).2.2
  rw [h1, records_leaves (coarsen D c) S]
  first
  | exact Depth.depth_invariant hc hG hgD hDM hm hmM hr hstop hrM hstopM cells f recs hcell search
  | (unfold seqCount
     exact Depth.depth_invariant hc hG hgD hDM hm hmM hr hstop hrM hstopM cells f recs hcell search)

/-- **Thm-Exact at range partitioning's least safe depth limit** (the instance at `delta = 1 + max_i |c_i|`). The
stored labels `ls`, in strictly left-right order, are the support of `c`, and the partitioner `part` is read along
them (`RangeSafe`). At `delta = cutDepth part ls` the depth limit is safe (`RangeSafe.safe_cutDepth`, Cor-Safe (b))
and at most `D` (`RangeSafe.cutDepth_le_of_atDepth`: the labels have depth `D`), so the conclusions of
`thm_exact_records_mbar` hold with no hypothesis on `delta`. -/
theorem thm_exact_range {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {ls : List Label} (hls : ls.Pairwise IsStrictLeftOf)
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔
      y ∈ driverAtoms (RangeSafe.cutDepth part ls) (localEmitted (RangeSafe.cutDepth part ls) cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted (RangeSafe.cutDepth part ls) cap part c L p,
      cnt (raiseD (RangeSafe.cutDepth part ls) (localEmitted (RangeSafe.cutDepth part ls) cap part c L p) e) =
        mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  first
  | exact thm_exact_records_mbar hc hG hm (RangeSafe.cutDepth_le_of_atDepth (part := part) hls hsupp hc)
      (RangeSafe.safe_cutDepth (part := part) hls hsupp) L hnone hsome y0 ys hsort hlist cnt hcnt hr hstop
      cells f parts recs hcs hperm hS hR search
  | exact thm_exact_records_mbar (δ := RangeSafe.cutDepth part ls) hc hG hm
      (RangeSafe.cutDepth_le_of_atDepth hls hsupp hc) (RangeSafe.safe_cutDepth hls hsupp) L hnone hsome y0 ys hsort
      hlist cnt hcnt hr hstop cells f parts recs hcs hperm hS hR search

/-- **Thm-Exact (iv) with Thm-Certified** (the CertifiedSearch selection plugged in). The hypotheses of
`thm_exact_records_mbar`; `search` returns the estimate and `errOf` is its `L1` error. Let the hypotheses of
`CertifiedSearch.thm_certified` hold on the sequential run: along the path (`err`, the step lengths `d`, its end `Lp`),
the scores of the scored states `U` are lower bounds on their errors up to `Δbar`, every gap is settled, and the
sequential estimate meets Thm-Oracle over `U` (`horacle`). Then the DISTRIBUTED estimate's error is at most
`3 (1 + ξ) err t + 3 ε0 + 4 Δbar` at every state `t` of the path. -/
theorem thm_exact_certified {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) (errOf : β → ℝ)
    (err d score : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i) (herr : ∀ t, 0 ≤ err t)
    (ξ ε0 Δbar : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0) (Lp : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : Lp ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
          max (ξ * (score s + score s' - 2 * Δbar - ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0)
    (horacle : ∀ s ∈ U,
      errOf (search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs)) ≤
        3 * err s + 4 * Δbar) :
    ∀ t ≤ Lp,
      errOf (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts)) ≤ 3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar := by
  have hdist := (thm_exact_records_mbar hc hG hm hδD hsafe L hnone hsome y0 ys hsort hlist cnt hcnt hr hstop
    cells f parts recs hcs hperm hS hR search).2.2
  first
  | (rw [hdist]
     exact ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified err d score hstep herr ξ ε0 Δbar _ hξ hε Lp U
       h0 hL hscore hsettled horacle)
  | (intro t ht
     rw [hdist]
     exact ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified err d score hstep herr ξ ε0 Δbar _ hξ hε Lp U
       h0 hL hscore hsettled horacle t ht)

end ProveDog.DecisionTheory.L1MDE.ThmExact

#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.distCount_eq_seqCount
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_regroup
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_one_partition
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.walk_congr
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.mergeOutput_congr
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.mass_single
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.driverCounts_cons
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.mass_driverCounts
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.list_sum_map_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.list_sum_eq_single
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.list_sum_finsupp_sum
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.mass_eq_sum_atoms
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.mass_driverCounts_eq
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.output_below_atom
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.driver_record_count
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.records_leaves
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_records
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_depth
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_records_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_depth_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_range
#print axioms ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_certified
