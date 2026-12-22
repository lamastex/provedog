/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card

/-!
# Lem-MergeNoG, the merge walk without condition (G): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG. Of
the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`WalkInvN`, `outFinset`,
`internalOf`, `OneCell`, `InternalStar`, `starSet`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoG`,
which this module never imports. It imports the Defs layers of this module and of MergeWalk, ThresholdPaving, CountMap
and Labels, the proof modules of MergeWalk, ThresholdPaving and Labels (for their frozen theorems `exists_of_mass_pos`,
`raise_props`, `mass_eq_of_sub`, `mass_mono`, `pairHeavy_of_consec`, `parent_truncate`, `internal_depth_lt`,
`mass_eq_apply_of_depth`, `mem_internalSet`, `mem_internalSet_iff`, `card_internalSet_le`, `truncate_length_cons`,
`exists_leafOf`, `leafOf_unique`, `mem_leavesOf`, `card_leavesOf`, `truncate_of_le`, `truncate_length`,
`truncate_truncate`, `ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_truncate`,
`ancOrSelf_comparable`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`, `join_eq_of_ancOrSelf`,
`strictLeft_not_nested`, `strictLeft_of_ext_right`, `strictLeft_of_ext_left`, `leftRight_trans` and
`pairwise_or_of_mem`, cited, never re-proved), and exactly the Mathlib files of the Statements layer (no tactic file:
every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/MergeNoG.lean`
(namespace `IasCert.L1MDE.MergeNoG`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving` and `IasCert.L1MDE.MergeWalk` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving` and
`ProveDog.DecisionTheory.L1MDE.MergeWalk`. Every hypothesis is the statement's own. The definitions moved to the Defs
layer. Where a proof differs from the source's:
- Private helpers (suffix `_aux`), the release MergeWalk's private helpers re-stated here (they are private there):
  `noG_truncate_zero_aux` (`truncate 0 l = []`, the source's inline `simp [truncate]` kept first, a direct proof from
  `truncate_length` second; `raise_parent_heavy`); the list facts `noG_mem_cons_aux`, `noG_mem_head_aux`,
  `noG_mem_tail_aux`, `noG_mem_singleton_aux`, `noG_pairwise_cons_aux`, `noG_pairwise_cons_mk_aux`,
  `noG_pairwise_singleton_aux` and `noG_pairwise_pair_aux`, which stand for the source's `List.mem_cons`,
  `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.mem_singleton` and `List.pairwise_cons` (whose argument kinds
  moved between the Lean pins) and for its `simp` / `simpa` on singleton and pair lists (`walk_spec_noG`,
  `lem_mergeNoG`, `emitted_spec_noG`); and `noG_overlapsLast_false_aux`, `noG_overlapsLast_of_not_aux`, which stand
  for the source's `simpa [overlapsLast]` and its `by_contra` on `overlapsLast` (`walk_spec_noG`).
- Tactics outside the imports are replaced: `by_contra` (`walk_spec_noG`, `lem_mergeNoG_empty_leaves`,
  `lem_mergeNoG_iii`) by `Nat.lt_or_ge`, `Nat.eq_zero_or_pos` and `by_cases`; `push_neg` (`raise_parent_heavy`,
  `two_emitted_below`) by a `by_cases` on the existential; `left` / `right` (`walk_spec_noG`, `raise_parent_heavy`)
  by `refine Or.inl ?_` / `refine Or.inr ?_`.
- Order lemmas: `not_le` (`walk_spec_noG`) becomes `Nat.lt_or_ge`; `lt_of_lt_of_le` (`walk_spec_noG`,
  `lem_mergeNoG`), `lt_of_le_of_lt` (`lem_mergeNoG`, `internalStar_iff_of_condG`) and `le_refl` (`lem_mergeNoG`)
  become their `Nat.` forms or `omega`; `lt_of_le_of_lt (min_le_right _ _)` (`ancClosed_internalOf`) and `le_of_lt`
  (`two_emitted_below`) become `omega`.
- `simpa using` a hypothesis whose type is the goal's up to unfolding `Option.toList` and `++` (`walk_spec_noG`,
  `lem_mergeNoG`, `emitted_spec_noG`) becomes a type ascription.
- An emitted subtree `o` met as a member of the walk's list is restated as a member of the emitted set
  (`have hoE : o ∈ emitted cap c x0 rest := ho`) before it is passed to a lemma whose `e` is implicit (`lem_mergeNoG`,
  `lem_mergeNoG_iii`); `raise_not_nested` states its inline `by rw [hr']; exact _` argument as a `have`.
- `lem_mergeNoG` proves the internal-node step once, as `hintD`, and uses it for both (i) and the leaf count (the
  source wrote it out twice); its `r ≠ []` step (`simp at hk`) becomes a case on `raise_parent_heavy`'s disjunction.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `walk_spec_noG` (the walk's equations by `simp only` against `rfl` / `if_pos` / `if_neg`; `trivial` against
  `True.intro`), `mem_internalOf` (`simp only` against a two-way proof by `Finset.mem_image`), `lem_mergeNoG`
  (`min_eq_left` against `omega` on `min`; `Nat.lt_irrefl` against `simp`), `out_leafOf` (`simp` against `show` and
  `omega`; `exact` against `simpa [parent]`), `mem_starSet` (`rw [Finset.mem_filter]` against
  `Finset.mem_filter.1` / `.2`), `two_emitted_below` (`min_eq_left` against `omega` on `min`), and the helpers
  `noG_truncate_zero_aux`, `noG_pairwise_cons_aux`, `noG_pairwise_cons_mk_aux` and the two `overlapsLast` helpers.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoG

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step). -/
private theorem noG_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem noG_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem noG_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem noG_mem_tail_aux {α : Type} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem noG_mem_singleton_aux {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  rcases noG_mem_cons_aux h with h1 | h1
  · exact h1
  · cases h1

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem noG_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem noG_pairwise_cons_mk_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.2 ⟨h1, h2⟩

/-- A singleton is strictly left-right sorted. -/
private theorem noG_pairwise_singleton_aux (w : Label) : [w].Pairwise IsStrictLeftOf :=
  noG_pairwise_cons_mk_aux (fun _ ha => by cases ha) List.Pairwise.nil

/-- A pair in strictly left-right order is strictly left-right sorted. -/
private theorem noG_pairwise_pair_aux {e0 w : Label} (h : IsStrictLeftOf e0 w) :
    [e0, w].Pairwise IsStrictLeftOf := by
  refine noG_pairwise_cons_mk_aux (fun a ha => ?_) (noG_pairwise_singleton_aux w)
  rw [noG_mem_singleton_aux ha]
  exact h

/-- If `A` does not overlap the last emitted subtree `e0`, then `A` does not contain `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem noG_overlapsLast_false_aux {e0 A : Label} (h : overlapsLast (some e0) A = false) :
    ¬ AncOrSelf A e0 := by
  intro hA
  have h3 : overlapsLast (some e0) A = true := by
    show decide (AncOrSelf A e0) = true
    first
    | exact decide_eq_true hA
    | (simp [hA]; done)
  rw [h3] at h
  cases h

/-- If `A` does not contain `e0`, then `A` does not overlap the last emitted subtree `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem noG_overlapsLast_of_not_aux {e0 A : Label} (h : ¬ AncOrSelf A e0) :
    overlapsLast (some e0) A = false := by
  show decide (AncOrSelf A e0) = false
  first
  | exact decide_eq_false h
  | (simp [h]; done)

/-! ### The walk without (G) -/

/-- **The walk's properties without (G).** From an invariant state: every emitted subtree holds a point, and at most
`cap` points or is the current subtree or one of the remaining atoms; the emitted list, preceded by the last emitted
subtree, is strictly left-right sorted with heavy consecutive pairs; every remaining atom lies below an emitted
subtree. -/
theorem walk_spec_noG (hc : AtDepth D c) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvN cap c e w rest →
      (∀ o ∈ walk cap c e w rest, 0 < mass c o ∧ (mass c o ≤ cap ∨ o ∈ w :: rest)) ∧
      (e.toList ++ walk cap c e w rest).Pairwise IsStrictLeftOf ∧
      ConsecHeavy cap c (e.toList ++ walk cap c e w rest) ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walk cap c e w rest, AncOrSelf o y) := by
  induction rest with
  | nil =>
    intro e w hinv
    have hw : walk cap c e w [] = [w] := by
      first
      | (simp only [walk]; done)
      | rfl
    rw [hw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho
      rw [noG_mem_singleton_aux ho]
      exact ⟨hinv.pos_w, Or.inr (noG_mem_head_aux w [])⟩
    · cases e with
      | none =>
        show [w].Pairwise IsStrictLeftOf
        exact noG_pairwise_singleton_aux w
      | some e0 =>
        have hl := (hinv.last e0 rfl).1
        show [e0, w].Pairwise IsStrictLeftOf
        exact noG_pairwise_pair_aux hl
    · cases e with
      | none =>
        show ConsecHeavy cap c [w]
        first
        | trivial
        | exact True.intro
      | some e0 =>
        show ConsecHeavy cap c [e0, w]
        exact ⟨(hinv.last e0 rfl).2, True.intro⟩
    · intro y hy
      refine ⟨w, noG_mem_head_aux w [], ?_⟩
      rw [noG_mem_singleton_aux hy]
      exact ancOrSelf_refl w
  | cons x rest ih =>
    intro e w hinv
    have hrest := noG_pairwise_cons_aux hinv.rest_sorted
    have hAw := join_ancOrSelf_left w x
    have hAx := join_ancOrSelf_right w x
    by_cases hcond : mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false
    · -- EXTEND to `join w x`
      have hwalk : walk cap c e w (x :: rest) = walk cap c e (join w x) rest := by
        first
        | (simp only [walk, if_pos hcond]; done)
        | (show (if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walk cap c e (join w x) rest else w :: walk cap c (some w) x rest) = _
           exact if_pos hcond)
      rw [hwalk]
      have hinv' : WalkInvN cap c e (join w x) rest :=
        { cap_w := Or.inl hcond.1
          pos_w := Nat.lt_of_lt_of_le hinv.pos_w (mass_mono hc hAw)
          rest_right := fun y hy => by
            by_cases hAy : AncOrSelf (join w x) y
            · exact Or.inl hAy
            · exact Or.inr (strictLeft_of_ext_right hAx (hrest.1 y hy) hAy)
          rest_sorted := hrest.2
          rest_pos := fun y hy => hinv.rest_pos y (noG_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            obtain ⟨hlt, hhv⟩ := hinv.last e0 he0
            have h2 := hcond.2
            rw [he0] at h2
            have hov : ¬ AncOrSelf (join w x) e0 := noG_overlapsLast_false_aux h2
            exact ⟨strictLeft_of_ext_left hlt hAw hov, fun u hu0 huA => hhv u hu0 (ancOrSelf_trans huA hAw)⟩ }
      obtain ⟨h1, h2, h3, h4⟩ := ih e (join w x) hinv'
      refine ⟨fun o ho => ?_, h2, h3, ?_⟩
      · obtain ⟨hpos, hor⟩ := h1 o ho
        refine ⟨hpos, ?_⟩
        rcases hor with hle | hmem
        · exact Or.inl hle
        · rcases noG_mem_cons_aux hmem with hoA | hor'
          · refine Or.inl ?_
            rw [hoA]
            exact hcond.1
          · exact Or.inr (noG_mem_tail_aux _ (noG_mem_tail_aux _ hor'))
      · intro y hy
        obtain ⟨o, ho, hoA⟩ := h4 (join w x) (noG_mem_head_aux _ _)
        rcases noG_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨o, ho, ancOrSelf_trans hoA hAw⟩
        · rcases noG_mem_cons_aux hy' with hyx | hy''
          · rw [hyx]
            exact ⟨o, ho, ancOrSelf_trans hoA hAx⟩
          · exact h4 y (noG_mem_tail_aux _ hy'')
    · -- EMIT `w`, start again at `x`
      have hwalk : walk cap c e w (x :: rest) = w :: walk cap c (some w) x rest := by
        first
        | (simp only [walk, if_neg hcond]; done)
        | (show (if mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walk cap c e (join w x) rest else w :: walk cap c (some w) x rest) = _
           exact if_neg hcond)
      rw [hwalk]
      have hwx : IsStrictLeftOf w x := by
        rcases hinv.rest_right x (noG_mem_head_aux _ _) with h | h
        · exfalso
          rcases hinv.cap_w with hcw | hright
          · apply hcond
            rw [join_eq_of_ancOrSelf h]
            refine ⟨hcw, ?_⟩
            cases e with
            | none => rfl
            | some e0 =>
              exact noG_overlapsLast_of_not_aux (strictLeft_not_nested (hinv.last e0 rfl).1).2
          · exact (strictLeft_not_nested (hright x (noG_mem_head_aux _ _))).1 h
        · exact h
      have hheavy : Heavy cap c w x := by
        intro u huw hux
        have huA := join_greatest huw hux
        rcases Nat.lt_or_ge cap (mass c (join w x)) with hm | hm
        · exact Nat.lt_of_lt_of_le hm (mass_mono hc huA)
        · -- `#(join w x) <= cap`: the extension was refused because `join w x` contains the last emitted subtree
          cases e with
          | none => exact (hcond ⟨hm, rfl⟩).elim
          | some e0 =>
            have hAe : AncOrSelf (join w x) e0 := by
              by_cases hA : AncOrSelf (join w x) e0
              · exact hA
              · exact (hcond ⟨hm, noG_overlapsLast_of_not_aux hA⟩).elim
            exact (hinv.last e0 rfl).2 u (ancOrSelf_trans huA hAe) huw
      have hinv' : WalkInvN cap c (some w) x rest :=
        { cap_w := Or.inr (fun y hy => hrest.1 y hy)
          pos_w := hinv.rest_pos x (noG_mem_head_aux _ _)
          rest_right := fun y hy => Or.inr (hrest.1 y hy)
          rest_sorted := hrest.2
          rest_pos := fun y hy => hinv.rest_pos y (noG_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hw0 : e0 = w := (Option.some.inj he0).symm
            rw [hw0]
            exact ⟨hwx, hheavy⟩ }
      obtain ⟨h1, h2, h3, h4⟩ := ih (some w) x hinv'
      have h2' : (w :: walk cap c (some w) x rest).Pairwise IsStrictLeftOf := h2
      have h3' : ConsecHeavy cap c (w :: walk cap c (some w) x rest) := h3
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro o ho
        rcases noG_mem_cons_aux ho with how | ho'
        · rw [how]
          exact ⟨hinv.pos_w, Or.inr (noG_mem_head_aux _ _)⟩
        · obtain ⟨hpos, hor⟩ := h1 o ho'
          refine ⟨hpos, ?_⟩
          rcases hor with hle | hmem
          · exact Or.inl hle
          · exact Or.inr (noG_mem_tail_aux _ hmem)
      · cases e with
        | none => exact h2'
        | some e0 =>
          have hlt := (hinv.last e0 rfl).1
          show (e0 :: w :: walk cap c (some w) x rest).Pairwise IsStrictLeftOf
          refine noG_pairwise_cons_mk_aux (fun o ho => ?_) h2'
          rcases noG_mem_cons_aux ho with hoe | ho'
          · rw [hoe]
            exact hlt
          · exact leftRight_trans hlt ((noG_pairwise_cons_aux h2').1 o ho')
      · cases e with
        | none => exact h3'
        | some e0 =>
          show ConsecHeavy cap c (e0 :: w :: walk cap c (some w) x rest)
          exact ⟨(hinv.last e0 rfl).2, h3'⟩
      · intro y hy
        rcases noG_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨w, noG_mem_head_aux _ _, ancOrSelf_refl w⟩
        · obtain ⟨o, ho, hoy⟩ := h4 y hy'
          exact ⟨o, noG_mem_tail_aux _ ho, hoy⟩

/-! ### Raising without (G) -/

/-- **Raising keeps the points**, from non-nestedness and coverage alone (no cap): the raised node holds exactly the
points of its emitted subtree. -/
theorem mass_raise {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) :
    mass c (raise E e) = mass c e := by
  obtain ⟨k, -, hr, halone, -⟩ := raise_props hE he
  rw [hr]
  have hre := ancOrSelf_truncate k e
  apply mass_eq_of_sub hre
  intro l hl hrl
  obtain ⟨e', he', he'l⟩ := hcover l hl
  by_cases hee : e' = e
  · rw [← hee]
    exact he'l
  · rcases ancOrSelf_comparable hrl he'l with h1 | h1
    · exact absurd h1 (halone e' he' hee)
    · exact absurd (ancOrSelf_trans h1 hre) (hE e' he' e he hee)

/-- The parent of a raised node overlaps another emitted subtree, so it is heavy (the proof of `raised_spec` (c),
which does not use the cap). -/
theorem raise_parent_heavy {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    {e : Label} (he : e ∈ E) : raise E e = [] ∨ cap < mass c (parent (raise E e)) := by
  obtain ⟨k, hk, hr, -, hmin⟩ := raise_props hE he
  rw [hr]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · refine Or.inl ?_
    rw [h0]
    exact noG_truncate_zero_aux e
  · refine Or.inr ?_
    have hnot := hmin (k - 1) (by omega)
    have hex : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate (k - 1) e) e' := by
      by_cases hx : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate (k - 1) e) e'
      · exact hx
      · exfalso
        apply hnot
        intro e' he' hne' hanc
        exact hx ⟨e', he', hne', hanc⟩
    obtain ⟨e', he', hne, hu⟩ := hex
    rw [parent_truncate hpos hk]
    exact hheavy e' he' e he hne _ hu (ancOrSelf_truncate (k - 1) e)

/-- Raised nodes are not nested: a raised node overlaps no emitted subtree but its own. -/
theorem raise_not_nested {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e e' : Label} (he : e ∈ E) (he' : e' ∈ E) (hne : e ≠ e') : ¬ AncOrSelf (raise E e) (raise E e') := by
  intro h
  obtain ⟨k', -, hr', -, -⟩ := raise_props hE he'
  obtain ⟨k, -, hr, halone, -⟩ := raise_props hE he
  have hr'e : AncOrSelf (raise E e') e' := by
    rw [hr']
    exact ancOrSelf_truncate k' e'
  have h' : AncOrSelf (raise E e) e' := ancOrSelf_trans h hr'e
  rw [hr] at h'
  exact halone e' he' (Ne.symm hne) h'

/-! ### The paving returned by the walk -/

theorem mem_outFinset {x0 : Label} {rest : List Label} {r : Label} :
    r ∈ outFinset cap c x0 rest ↔ ∃ o ∈ walk cap c none x0 rest, r = raise (emitted cap c x0 rest) o := by
  unfold outFinset
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact ⟨o, ho, rfl⟩
  · rintro ⟨o, ho, rfl⟩
    exact ⟨o, ho, rfl⟩

theorem mem_internalOf {out : Finset Label} {u : Label} :
    u ∈ internalOf out ↔ ∃ r ∈ out, ∃ k < r.length, truncate k r = u := by
  unfold internalOf
  first
  | (simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]; done)
  | (rw [Finset.mem_biUnion]
     constructor
     · rintro ⟨r, hr, hu⟩
       rw [Finset.mem_image] at hu
       obtain ⟨k, hk, hku⟩ := hu
       exact ⟨r, hr, k, Finset.mem_range.1 hk, hku⟩
     · rintro ⟨r, hr, k, hk, hku⟩
       refine ⟨r, hr, ?_⟩
       rw [Finset.mem_image]
       exact ⟨k, Finset.mem_range.2 hk, hku⟩)

/-- The internal nodes form a tree: they are closed under taking ancestors. -/
theorem ancClosed_internalOf (out : Finset Label) : AncClosed (· ∈ internalOf out) := by
  intro j u hu
  change u ∈ internalOf out at hu
  show truncate j u ∈ internalOf out
  rw [mem_internalOf] at hu ⊢
  obtain ⟨r, hr, k, hk, rfl⟩ := hu
  refine ⟨r, hr, min j k, (show min j k < r.length by omega), ?_⟩
  rw [truncate_truncate]

/-- **Lem-MergeNoG.** Run the walk `W(0)` with no condition (G) over atoms listed in strictly left-right order, each
holding a point and together covering every stored label (the stored depth-`D` labels themselves, possibly
over-full). Then, writing `out` for the raised outputs and `I` for their proper ancestors:
(o) the outputs are pairwise non-nested and cover every stored label, so with `I` they form a regular paving;
(i) every internal node has depth `< D` and holds more than `cap` points, and the paving has at most
`1 + D floor(n/(cap+1))` leaves;
(ii) every output holds at most `cap` points, or holds exactly the points of an atom (a depth-`D` cell) below it. -/
theorem lem_mergeNoG (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, ∀ r' ∈ outFinset cap c x0 rest, r ≠ r' → ¬ AncOrSelf r r') ∧
    (∀ l ∈ c.support, ∃ r ∈ outFinset cap c x0 rest, AncOrSelf r l) ∧
    (∀ u ∈ internalOf (outFinset cap c x0 rest), InternalD D cap c u) ∧
    (leavesOf (internalOf (outFinset cap c x0 rest))).card ≤ 1 + D * (total c / (cap + 1)) ∧
    (∀ r ∈ outFinset cap c x0 rest,
      mass c r ≤ cap ∨ ∃ x ∈ x0 :: rest, AncOrSelf r x ∧ mass c r = mass c x) := by
  have hpw := noG_pairwise_cons_aux hsort
  have hinv : WalkInvN cap c none x0 rest :=
    { cap_w := Or.inr hpw.1
      pos_w := hposA x0 (noG_mem_head_aux _ _)
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      rest_pos := fun y hy => hposA y (noG_mem_tail_aux _ hy)
      last := fun e0 he0 => by cases he0 }
  obtain ⟨h1, h2, h3, h4⟩ := walk_spec_noG hc rest none x0 hinv
  have h2' : (walk cap c none x0 rest).Pairwise IsStrictLeftOf := h2
  have h3' : ConsecHeavy cap c (walk cap c none x0 rest) := h3
  have hE : ∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' → ¬ AncOrSelf e e' := by
    intro e he e' he' hne
    rcases pairwise_or_of_mem _ h2' e e' he he' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  have hheavy : ∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' →
      ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u :=
    fun e he e' he' hne => pairHeavy_of_consec _ h2' h3' e he e' he' hne
  have hcover : ∀ l ∈ c.support, ∃ e ∈ emitted cap c x0 rest, AncOrSelf e l := by
    intro l hl
    obtain ⟨x, hx, hxl⟩ := hcovA l hl
    obtain ⟨o, ho, hox⟩ := h4 x hx
    exact ⟨o, ho, ancOrSelf_trans hox hxl⟩
  -- every output has depth at most `D`: it lies above a stored label
  have hdepth : ∀ r ∈ outFinset cap c x0 rest, r.length ≤ D := by
    intro r hr
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    have hoE : o ∈ emitted cap c x0 rest := ho
    have hpos : 0 < mass c (raise (emitted cap c x0 rest) o) := by
      rw [mass_raise hE hcover hoE]
      exact (h1 o ho).1
    obtain ⟨l, hl, hrl⟩ := exists_of_mass_pos hpos
    have hle := (ancOrSelf_of_truncate_eq hrl).1
    rw [hc l hl] at hle
    exact hle
  -- (i), the internal nodes: each is shallower than `D` and holds more than `cap` points
  have hintD : ∀ u ∈ internalOf (outFinset cap c x0 rest), InternalD D cap c u := by
    intro u hu
    obtain ⟨r, hr, k, hk, rfl⟩ := mem_internalOf.1 hu
    have hrD := hdepth r hr
    obtain ⟨o, ho, hro⟩ := mem_outFinset.1 hr
    have hoE : o ∈ emitted cap c x0 rest := ho
    have hpar := raise_parent_heavy hE hheavy hoE
    rw [← hro] at hpar
    have hrlen : 0 < r.length := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hcap : cap < mass c (parent r) := by
      rcases hpar with h | h
      · exfalso
        rw [h] at hrlen
        first
        | exact Nat.lt_irrefl 0 hrlen
        | (simp at hrlen; done)
      · exact h
    have hparent : parent r = truncate (r.length - 1) r := by
      have hpt := parent_truncate (k := r.length) (l := r) hrlen (Nat.le_refl _)
      rwa [truncate_of_le (p := r) (Nat.le_refl _)] at hpt
    have hanc : AncOrSelf (truncate k r) (parent r) := by
      rw [hparent]
      have e1 : truncate k r = truncate k (truncate (r.length - 1) r) := by
        first
        | (rw [truncate_truncate, min_eq_left (show k ≤ r.length - 1 by omega)]; done)
        | (have hmin : min k (r.length - 1) = k := by omega
           rw [truncate_truncate, hmin])
      rw [e1]
      exact ancOrSelf_truncate k _
    have hint : cap < mass c (truncate k r) := Nat.lt_of_lt_of_le hcap (mass_mono hc hanc)
    have hlen : (truncate k r).length < D := by
      rw [truncate_length]
      omega
    exact ⟨hint, hlen⟩
  refine ⟨?_, ?_, hintD, ?_, ?_⟩
  · -- (o) non-nested
    intro r hr r' hr' hne
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    obtain ⟨o', ho', rfl⟩ := mem_outFinset.1 hr'
    have hoE : o ∈ emitted cap c x0 rest := ho
    have hoE' : o' ∈ emitted cap c x0 rest := ho'
    have hoo : o ≠ o' := fun h => hne (by rw [h])
    exact raise_not_nested hE hoE hoE' hoo
  · -- (o) cover
    intro l hl
    obtain ⟨o, ho, hol⟩ := hcover l hl
    obtain ⟨k, -, hr, -, -⟩ := raise_props hE ho
    refine ⟨raise (emitted cap c x0 rest) o, mem_outFinset.2 ⟨o, ho, rfl⟩, ?_⟩
    rw [hr]
    exact ancOrSelf_trans (ancOrSelf_truncate k o) hol
  · -- (i) the leaf count
    have hsub : internalOf (outFinset cap c x0 rest) ⊆ internalSet cap c D := by
      intro u hu
      rw [mem_internalSet_iff hc]
      exact hintD u hu
    rw [card_leavesOf (ancClosed_internalOf _)]
    have hc1 := Finset.card_le_card hsub
    have hc2 := card_internalSet_le cap c D
    omega
  · -- (ii) the points of an output
    intro r hr
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    have hoE : o ∈ emitted cap c x0 rest := ho
    rw [mass_raise hE hcover hoE]
    rcases (h1 o ho).2 with hle | hmem
    · exact Or.inl hle
    · obtain ⟨k, -, hrk, -, -⟩ := raise_props hE hoE
      refine Or.inr ⟨o, hmem, ?_, rfl⟩
      rw [hrk]
      exact ancOrSelf_truncate k o

/-! ### The empty leaves (Lem-MergeNoG (i), completed) -/

/-- Raising keeps the stored labels: a stored label below the raised node lies below its emitted subtree. -/
theorem sub_raise {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) {l : Label}
    (hl : l ∈ c.support) (hrl : AncOrSelf (raise E e) l) : AncOrSelf e l := by
  obtain ⟨k, -, hr, halone, -⟩ := raise_props hE he
  rw [hr] at hrl
  obtain ⟨e', he', he'l⟩ := hcover l hl
  by_cases hee : e' = e
  · rw [← hee]
    exact he'l
  · rcases ancOrSelf_comparable hrl he'l with h1 | h1
    · exact absurd h1 (halone e' he' hee)
    · exact absurd (ancOrSelf_trans h1 (ancOrSelf_truncate k e)) (hE e' he' e he hee)

/-- In a family of non-nested outputs, no output is an internal node (a proper ancestor of an output). -/
theorem out_not_internal {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    {r : Label} (hr : r ∈ out) : r ∉ internalOf out := by
  intro h
  obtain ⟨r', hr', k, hk, hkr⟩ := mem_internalOf.1 h
  have hlen : r.length = k := by
    rw [← hkr, truncate_length]
    omega
  have hne : r ≠ r' := fun e => by
    rw [e] at hlen
    omega
  exact hnn r hr r' hr' hne ⟨by omega, by rw [hlen]; exact hkr⟩

/-- **Every output is a leaf of the paving.** -/
theorem out_leafOf {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    {r : Label} (hr : r ∈ out) : LeafOf (· ∈ internalOf out) r := by
  refine ⟨out_not_internal hnn hr, ?_⟩
  cases r with
  | nil => exact Or.inl rfl
  | cons b v =>
    refine Or.inr (mem_internalOf.2 ⟨b :: v, hr, v.length, ?_, ?_⟩)
    · first
      | (show v.length < v.length + 1
         omega)
      | (simp; done)
    · first
      | exact truncate_length_cons b v
      | (simpa [parent] using truncate_length_cons b v)

/-- **A leaf holding a point is an output.** If the outputs are non-nested and cover every stored label, every leaf
of the paving that holds a point is an output: it and the output above that point are leaves of one tree. -/
theorem leaf_out_of_mass_pos {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    (hcov : ∀ l ∈ c.support, ∃ r ∈ out, AncOrSelf r l) {v : Label}
    (hv : LeafOf (· ∈ internalOf out) v) (hpos : 0 < mass c v) : v ∈ out := by
  obtain ⟨l, hl, hvl⟩ := exists_of_mass_pos hpos
  obtain ⟨r, hr, hrl⟩ := hcov l hl
  have e := leafOf_unique (ancClosed_internalOf out) hv (out_leafOf hnn hr) hvl hrl.2
  rw [e]
  exact hr

/-- **Lem-MergeNoG (i), the empty leaves.** The outputs are leaves of the paving `π` whose internal nodes are their
proper ancestors, and every other leaf of `π` holds no point. -/
theorem lem_mergeNoG_empty_leaves (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, r ∈ leavesOf (internalOf (outFinset cap c x0 rest))) ∧
    (∀ v ∈ leavesOf (internalOf (outFinset cap c x0 rest)), v ∉ outFinset cap c x0 rest → mass c v = 0) := by
  obtain ⟨hnn, hcov, -, -, -⟩ := lem_mergeNoG (cap := cap) hc x0 rest hsort hposA hcovA
  refine ⟨fun r hr => (mem_leavesOf (ancClosed_internalOf _)).2 (out_leafOf hnn hr), fun v hv hvo => ?_⟩
  rcases Nat.eq_zero_or_pos (mass c v) with h0 | hpos
  · exact h0
  · exact absurd (leaf_out_of_mass_pos hnn hcov ((mem_leavesOf (ancClosed_internalOf _)).1 hv) hpos) hvo

/-! ### The paving `π*_D` (Lem-MergeNoG (iii)) -/

theorem mem_starSet (hc : AtDepth D c) {u : Label} : u ∈ starSet D cap c ↔ InternalStar D cap c u := by
  classical
  unfold starSet
  first
  | (rw [Finset.mem_filter, mem_internalSet_iff hc]
     constructor
     · rintro ⟨⟨h1, h2⟩, h3⟩
       exact ⟨h2, h1, h3⟩
     · rintro ⟨h2, h1, h3⟩
       exact ⟨⟨h1, h2⟩, h3⟩)
  | (constructor
     · intro h
       obtain ⟨hs, h3⟩ := Finset.mem_filter.1 h
       obtain ⟨h1, h2⟩ := (mem_internalSet_iff hc).1 hs
       exact ⟨h2, h1, h3⟩
     · rintro ⟨h2, h1, h3⟩
       exact Finset.mem_filter.2 ⟨(mem_internalSet_iff hc).2 ⟨h1, h2⟩, h3⟩)

/-- A proper ancestor of a raised node contains two distinct emitted subtrees: the raising stopped below it. -/
theorem two_emitted_below {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) {j : ℕ} (hj : j < (raise E e).length) :
    ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate j (raise E e)) e' ∧ AncOrSelf (truncate j (raise E e)) e := by
  obtain ⟨k, -, hr, -, hmin⟩ := raise_props hE he
  rw [hr] at hj ⊢
  have hjk : j < k := by
    rw [truncate_length] at hj
    omega
  have htt : truncate j (truncate k e) = truncate j e := by
    first
    | (rw [truncate_truncate, min_eq_left (show j ≤ k by omega)]; done)
    | (have hmin' : min j k = j := by omega
       rw [truncate_truncate, hmin'])
  rw [htt]
  have hnot := hmin j hjk
  have hex : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate j e) e' := by
    by_cases hx : ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate j e) e'
    · exact hx
    · exfalso
      apply hnot
      intro e' he' hne' hanc
      exact hx ⟨e', he', hne', hanc⟩
  obtain ⟨e', he', hne, hu⟩ := hex
  exact ⟨e', he', hne, hu, ancOrSelf_truncate j e⟩

/-- The walk's emitted subtrees without (G): non-nested; each holds a point and at most `cap` points or is an atom;
together they cover every stored label. -/
theorem emitted_spec_noG (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ emitted cap c x0 rest, 0 < mass c e ∧ (mass c e ≤ cap ∨ e ∈ x0 :: rest)) ∧
    (∀ l ∈ c.support, ∃ e ∈ emitted cap c x0 rest, AncOrSelf e l) := by
  have hpw := noG_pairwise_cons_aux hsort
  have hinv : WalkInvN cap c none x0 rest :=
    { cap_w := Or.inr hpw.1
      pos_w := hposA x0 (noG_mem_head_aux _ _)
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      rest_pos := fun y hy => hposA y (noG_mem_tail_aux _ hy)
      last := fun e0 he0 => by cases he0 }
  obtain ⟨h1, h2, -, h4⟩ := walk_spec_noG hc rest none x0 hinv
  have h2' : (walk cap c none x0 rest).Pairwise IsStrictLeftOf := h2
  refine ⟨?_, fun e he => h1 e he, ?_⟩
  · intro e he e' he' hne
    rcases pairwise_or_of_mem _ h2' e e' he he' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  · intro l hl
    obtain ⟨x, hx, hxl⟩ := hcovA l hl
    obtain ⟨o, ho, hox⟩ := h4 x hx
    exact ⟨o, ho, ancOrSelf_trans hox hxl⟩

/-- **Lem-MergeNoG (iii).** If every atom holds at most `cap` points or all its points lie in one depth-`D` cell, the
internal nodes of the paving returned by `W(0)` are exactly `I*`: `π = π*_D`. -/
theorem lem_mergeNoG_iii (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l)
    (hatom : ∀ x ∈ x0 :: rest, mass c x ≤ cap ∨ OneCell c x) :
    internalOf (outFinset cap c x0 rest) = starSet D cap c := by
  obtain ⟨hE, hemit, hcover⟩ := emitted_spec_noG (cap := cap) hc x0 rest hsort hposA hcovA
  obtain ⟨hnn, hcov, hint, -, -⟩ := lem_mergeNoG (cap := cap) hc x0 rest hsort hposA hcovA
  ext u
  rw [mem_starSet hc]
  constructor
  · -- `I(π) ⊆ I*`: an internal node holds points of two disjoint emitted subtrees
    intro hu
    obtain ⟨hcap, hlen⟩ := hint u hu
    refine ⟨hlen, hcap, ?_⟩
    obtain ⟨r, hr, j, hj, rfl⟩ := mem_internalOf.1 hu
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    have hoE : o ∈ emitted cap c x0 rest := ho
    obtain ⟨e', he', hne, hu', huo⟩ := two_emitted_below hE hoE hj
    rintro ⟨l0, hl0⟩
    obtain ⟨l, hl, hol⟩ := exists_of_mass_pos (hemit o hoE).1
    obtain ⟨l', hl', hel'⟩ := exists_of_mass_pos (hemit e' he').1
    have h1 := hl0 l hl (ancOrSelf_trans huo (ancOrSelf_of_truncate_eq hol))
    have h2 := hl0 l' hl' (ancOrSelf_trans hu' (ancOrSelf_of_truncate_eq hel'))
    have hll : l = l' := h1.trans h2.symm
    rw [hll] at hol
    rcases ancOrSelf_comparable (ancOrSelf_of_truncate_eq hol) (ancOrSelf_of_truncate_eq hel') with h | h
    · exact hE o hoE e' he' (Ne.symm hne) h
    · exact hE e' he' o hoE hne h
  · -- `I* ⊆ I(π)`: otherwise `u` lies below an output, which would hold all its points in one cell
    rintro ⟨-, hcap, hone⟩
    by_cases hin : u ∈ internalOf (outFinset cap c x0 rest)
    · exact hin
    · exfalso
      obtain ⟨k, -, hleaf⟩ := exists_leafOf (ancClosed_internalOf (outFinset cap c x0 rest)) hin
      have hvu : AncOrSelf (truncate k u) u := ancOrSelf_truncate k u
      have hmu := mass_mono hc hvu
      have hposv : 0 < mass c (truncate k u) := by omega
      have hvout := leaf_out_of_mass_pos hnn hcov hleaf hposv
      obtain ⟨o, ho, hro⟩ := mem_outFinset.1 hvout
      have hoE : o ∈ emitted cap c x0 rest := ho
      have hmr : mass c (truncate k u) = mass c o := by
        rw [hro]
        exact mass_raise hE hcover hoE
      rcases (hemit o hoE).2 with hle | hmem
      · omega
      · rcases hatom o hmem with hle | ⟨l0, hl0⟩
        · omega
        · apply hone
          refine ⟨l0, fun l hl hul => hl0 l hl ?_⟩
          have hrl : AncOrSelf (raise (emitted cap c x0 rest) o) l := by
            rw [← hro]
            exact ancOrSelf_trans hvu hul
          exact sub_raise hE hcover hoE hl hrl

/-- **So `π` depends on the counts alone**: two atom lists meeting (iii)'s hypotheses give the same paving. -/
theorem lem_mergeNoG_iii_indep (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l)
    (hatom : ∀ x ∈ x0 :: rest, mass c x ≤ cap ∨ OneCell c x)
    (y0 : Label) (ys : List Label)
    (hsort' : (y0 :: ys).Pairwise IsStrictLeftOf) (hposA' : ∀ y ∈ y0 :: ys, 0 < mass c y)
    (hcovA' : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l)
    (hatom' : ∀ y ∈ y0 :: ys, mass c y ≤ cap ∨ OneCell c y) :
    internalOf (outFinset cap c x0 rest) = internalOf (outFinset cap c y0 ys) := by
  rw [lem_mergeNoG_iii hc x0 rest hsort hposA hcovA hatom, lem_mergeNoG_iii hc y0 ys hsort' hposA' hcovA' hatom']

/-- **Under (G), `I* = S_#`**: a node holding more than `cap` points cannot have them all in one depth-`D` cell. -/
theorem internalStar_iff_of_condG (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    InternalStar D cap c u ↔ Internal cap c u := by
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨internal_depth_lt hc hG h, h, ?_⟩
    have h' : cap < mass c u := h
    rintro ⟨l0, hl0⟩
    obtain ⟨l, hl, hul⟩ := exists_of_mass_pos (show 0 < mass c u by omega)
    have hll := hl0 l hl (ancOrSelf_of_truncate_eq hul)
    rw [hll] at hl hul
    have hsub : ∀ l' ∈ c.support, AncOrSelf u l' → AncOrSelf l0 l' := by
      intro l' hl' hul'
      rw [hl0 l' hl' hul']
      exact ancOrSelf_refl l0
    have hm : mass c u = mass c l0 := mass_eq_of_sub (ancOrSelf_of_truncate_eq hul) hsub
    rw [hm, mass_eq_apply_of_depth hc (hc l0 hl)] at h'
    have hg := hG l0 (hc l0 hl)
    omega

/-- **Under (G), `π*_D = s*`**: `I*` is the internal-node set of the threshold paving. -/
theorem starSet_eq_of_condG (hc : AtDepth D c) (hG : CondG D cap c) : starSet D cap c = internalSet cap c D := by
  ext u
  rw [mem_starSet hc, mem_internalSet hc hG, internalStar_iff_of_condG hc hG]

end ProveDog.DecisionTheory.L1MDE.MergeNoG

#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.walk_spec_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.mass_raise
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.raise_parent_heavy
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.raise_not_nested
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.mem_outFinset
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.mem_internalOf
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.ancClosed_internalOf
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.lem_mergeNoG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.sub_raise
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.out_not_internal
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.out_leafOf
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.leaf_out_of_mass_pos
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.lem_mergeNoG_empty_leaves
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.mem_starSet
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.two_emitted_below
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.emitted_spec_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.lem_mergeNoG_iii
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.lem_mergeNoG_iii_indep
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.internalStar_iff_of_condG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoG.starSet_eq_of_condG
