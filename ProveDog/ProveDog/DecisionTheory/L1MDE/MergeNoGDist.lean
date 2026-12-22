/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels

/-!
# Lem-MergeNoG (iv), the distributed merge without condition (G): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist. Of the three layers (definitions, statements,
proofs), this is the proof layer. The definitions (`WalkInvDN`, `localWalk`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoGDist`, which this module never imports. It imports the Defs
layers of this module and of MergeNoG, MergeWalk, ThresholdPaving, CountMap and Labels (the Statements' own six); the
proof modules of MergeNoG, MergeWalk, ThresholdPaving and Labels, for their frozen theorems (MergeNoG's
`lem_mergeNoG_iii`; MergeWalk's `exists_of_mass_pos`, `mass_localCounts`, `local_outputs_not_nested`, `mass_mono`,
`raiseD_props`, `raiseD_anc`, `raiseD_depth`, `mass_raiseD`, `raiseD_not_nested`, `mem_support_localCounts` and
`atDepth_localCounts`; ThresholdPaving's `mass_eq_apply_of_depth`; Labels' `ancOrSelf_refl`, `ancOrSelf_trans`,
`ancOrSelf_of_truncate_eq`, `ancOrSelf_truncate`, `ancOrSelf_comparable`, `eq_of_ancOrSelf_of_length_le`,
`join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_eq_of_ancOrSelf`, `strictLeft_not_nested`,
`strictLeft_of_ext_right`, `strictLeft_of_ext_left`, `leftRight_trans` and `pairwise_or_of_mem`), cited, never
re-proved; and no Mathlib file of its own, as the Statements import none (the one Mathlib name used,
`Finsupp.mem_support_iff`, comes through the modules imported; every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/MergeNoGDist.lean` (namespace `ProveDog.DecisionTheory.L1MDE.MergeNoGDist`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.MergeWalk` and `IasCert.L1MDE.MergeNoG` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.MergeWalk`
and `ProveDog.DecisionTheory.L1MDE.MergeNoG`; the source's `open IasCert.L1MDE` is dropped, as in the Statements.
MergeNoG's proof module is ported in parallel and is cited by its frozen Statements name. Every hypothesis is the
statement's own. The definitions moved to the Defs layer. Where a proof differs from the source's:
- Private helpers (suffix `_aux`), the release MergeWalk's and MergeNoG's private helpers re-stated here (they are
  private there): the list facts `dist_mem_cons_aux`, `dist_mem_head_aux`, `dist_mem_tail_aux`,
  `dist_mem_singleton_aux`, `dist_pairwise_cons_aux`, `dist_pairwise_cons_mk_aux`, `dist_pairwise_singleton_aux` and
  `dist_pairwise_pair_aux`, which stand for the source's `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`,
  `List.mem_singleton` and `List.pairwise_cons` (whose argument kinds moved between the Lean pins) and for its `simp` /
  `simp [hl]` on singleton and pair lists (`walkD_spec_noG`, `local_walk_props_noG`); and
  `dist_overlapsLast_false_aux`, `dist_overlapsLast_of_not_aux`, which stand for the source's `simpa [overlapsLast]`
  (`walkD_spec_noG`).
- Tactics outside the imports are replaced: `left` (`walkD_spec_noG`) and `right` (`driver_atom_props_noG`) by
  `refine Or.inl ?_` / `refine Or.inr ?_`.
- Order lemmas: `lt_of_lt_of_le` (`walkD_spec_noG`) becomes `Nat.lt_of_lt_of_le`.
- `simpa using` a hypothesis whose type is the goal's up to unfolding `Option.toList` and `++` (`walkD_spec_noG`,
  `local_walk_props_noG`) becomes a type ascription.
- `sub_raiseD` puts the source's step after its first `by_cases` branch under a second bullet;
  `driver_atom_props_noG` gives its `by omega` argument its type (`show l'.length ≤ e.length by omega`);
  `localWalk_props` states the empty partition's emptiness once, as a `have`, for both of its first two clauses.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `walkD_spec_noG` (the walk's equations: `simp only [walkD]` against `rfl` on the empty list, and
  `simp only [walkD, if_pos hcond]` / `simp only [walkD, if_neg hcond]` against a `show` of the unfolded `if` closed by
  `if_pos` / `if_neg`), `localWalk_props` (`simp [localWalk] at he` against a type ascription to `e ∈ []` and `cases`;
  `simp at hnil` against `cases hnil`), and the helpers `dist_pairwise_cons_aux`, `dist_pairwise_cons_mk_aux` and the
  two `overlapsLast` helpers.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoGDist

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem dist_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem dist_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem dist_mem_tail_aux {α : Type} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The member of a singleton (core's `List.mem_singleton`, one way). -/
private theorem dist_mem_singleton_aux {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  rcases dist_mem_cons_aux h with h1 | h1
  · exact h1
  · cases h1

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem dist_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem dist_pairwise_cons_mk_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.2 ⟨h1, h2⟩

/-- A singleton is strictly left-right sorted. -/
private theorem dist_pairwise_singleton_aux (w : Label) : [w].Pairwise IsStrictLeftOf :=
  dist_pairwise_cons_mk_aux (fun _ ha => by cases ha) List.Pairwise.nil

/-- A pair in strictly left-right order is strictly left-right sorted. -/
private theorem dist_pairwise_pair_aux {e0 w : Label} (h : IsStrictLeftOf e0 w) :
    [e0, w].Pairwise IsStrictLeftOf := by
  refine dist_pairwise_cons_mk_aux (fun a ha => ?_) (dist_pairwise_singleton_aux w)
  rw [dist_mem_singleton_aux ha]
  exact h

/-- If `A` does not overlap the last emitted subtree `e0`, then `A` does not contain `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem dist_overlapsLast_false_aux {e0 A : Label} (h : overlapsLast (some e0) A = false) :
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
private theorem dist_overlapsLast_of_not_aux {e0 A : Label} (h : ¬ AncOrSelf A e0) :
    overlapsLast (some e0) A = false := by
  show decide (AncOrSelf A e0) = false
  first
  | exact decide_eq_false h
  | (simp [h]; done)

/-! ### The local walk `W(delta)` without (G) -/

/-- **The local walk's properties without (G)**: each emitted subtree holds a point, has depth `>= delta`, and holds
at most `cap` points or is the current subtree or a remaining atom; sorted output; coverage. -/
theorem walkD_spec_noG (hc : AtDepth D c) (δ : ℕ) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvDN δ cap c e w rest →
      (∀ o ∈ walkD δ cap c e w rest, 0 < mass c o ∧ δ ≤ o.length ∧ (mass c o ≤ cap ∨ o ∈ w :: rest)) ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walkD δ cap c e w rest, AncOrSelf o y) := by
  induction rest with
  | nil =>
    intro e w hinv
    have hw : walkD δ cap c e w [] = [w] := by
      first
      | (simp only [walkD]; done)
      | rfl
    rw [hw]
    refine ⟨?_, ?_, ?_⟩
    · intro o ho
      rw [dist_mem_singleton_aux ho]
      exact ⟨hinv.pos_w, hinv.depth_w, Or.inr (dist_mem_head_aux w [])⟩
    · cases e with
      | none =>
        show [w].Pairwise IsStrictLeftOf
        exact dist_pairwise_singleton_aux w
      | some e0 =>
        have hl := hinv.last e0 rfl
        show [e0, w].Pairwise IsStrictLeftOf
        exact dist_pairwise_pair_aux hl
    · intro y hy
      refine ⟨w, dist_mem_head_aux w [], ?_⟩
      rw [dist_mem_singleton_aux hy]
      exact ancOrSelf_refl w
  | cons x rest ih =>
    intro e w hinv
    have hrest := dist_pairwise_cons_aux hinv.rest_sorted
    have hAw := join_ancOrSelf_left w x
    have hAx := join_ancOrSelf_right w x
    by_cases hcond : δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false
    · -- EXTEND to `join w x`
      have hwalk : walkD δ cap c e w (x :: rest) = walkD δ cap c e (join w x) rest := by
        first
        | (simp only [walkD, if_pos hcond]; done)
        | (show (if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walkD δ cap c e (join w x) rest else w :: walkD δ cap c (some w) x rest) = _
           exact if_pos hcond)
      rw [hwalk]
      have hinv' : WalkInvDN δ cap c e (join w x) rest :=
        { cap_w := Or.inl hcond.2.1
          pos_w := Nat.lt_of_lt_of_le hinv.pos_w (mass_mono hc hAw)
          depth_w := hcond.1
          rest_right := fun y hy => by
            by_cases hAy : AncOrSelf (join w x) y
            · exact Or.inl hAy
            · exact Or.inr (strictLeft_of_ext_right hAx (hrest.1 y hy) hAy)
          rest_sorted := hrest.2
          rest_pos := fun y hy => hinv.rest_pos y (dist_mem_tail_aux _ hy)
          rest_depth := fun y hy => hinv.rest_depth y (dist_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hlt := hinv.last e0 he0
            have h2 := hcond.2.2
            rw [he0] at h2
            have hov : ¬ AncOrSelf (join w x) e0 := dist_overlapsLast_false_aux h2
            exact strictLeft_of_ext_left hlt hAw hov }
      obtain ⟨h1, h2, h4⟩ := ih e (join w x) hinv'
      refine ⟨fun o ho => ?_, h2, ?_⟩
      · obtain ⟨hpos, hdep, hor⟩ := h1 o ho
        refine ⟨hpos, hdep, ?_⟩
        rcases hor with hle | hmem
        · exact Or.inl hle
        · rcases dist_mem_cons_aux hmem with hoA | hor'
          · refine Or.inl ?_
            rw [hoA]
            exact hcond.2.1
          · exact Or.inr (dist_mem_tail_aux _ (dist_mem_tail_aux _ hor'))
      · intro y hy
        obtain ⟨o, ho, hoA⟩ := h4 (join w x) (dist_mem_head_aux _ _)
        rcases dist_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨o, ho, ancOrSelf_trans hoA hAw⟩
        · rcases dist_mem_cons_aux hy' with hyx | hy''
          · rw [hyx]
            exact ⟨o, ho, ancOrSelf_trans hoA hAx⟩
          · exact h4 y (dist_mem_tail_aux _ hy'')
    · -- EMIT `w`, start again at `x`
      have hwalk : walkD δ cap c e w (x :: rest) = w :: walkD δ cap c (some w) x rest := by
        first
        | (simp only [walkD, if_neg hcond]; done)
        | (show (if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
              walkD δ cap c e (join w x) rest else w :: walkD δ cap c (some w) x rest) = _
           exact if_neg hcond)
      rw [hwalk]
      have hwx : IsStrictLeftOf w x := by
        rcases hinv.rest_right x (dist_mem_head_aux _ _) with h | h
        · exfalso
          rcases hinv.cap_w with hcw | hright
          · apply hcond
            rw [join_eq_of_ancOrSelf h]
            refine ⟨hinv.depth_w, hcw, ?_⟩
            cases e with
            | none => rfl
            | some e0 =>
              exact dist_overlapsLast_of_not_aux (strictLeft_not_nested (hinv.last e0 rfl)).2
          · exact (strictLeft_not_nested (hright x (dist_mem_head_aux _ _))).1 h
        · exact h
      have hinv' : WalkInvDN δ cap c (some w) x rest :=
        { cap_w := Or.inr (fun y hy => hrest.1 y hy)
          pos_w := hinv.rest_pos x (dist_mem_head_aux _ _)
          depth_w := hinv.rest_depth x (dist_mem_head_aux _ _)
          rest_right := fun y hy => Or.inr (hrest.1 y hy)
          rest_sorted := hrest.2
          rest_pos := fun y hy => hinv.rest_pos y (dist_mem_tail_aux _ hy)
          rest_depth := fun y hy => hinv.rest_depth y (dist_mem_tail_aux _ hy)
          last := fun e0 he0 => by
            have hw0 : e0 = w := (Option.some.inj he0).symm
            rw [hw0]
            exact hwx }
      obtain ⟨h1, h2, h4⟩ := ih (some w) x hinv'
      have h2' : (w :: walkD δ cap c (some w) x rest).Pairwise IsStrictLeftOf := h2
      refine ⟨?_, ?_, ?_⟩
      · intro o ho
        rcases dist_mem_cons_aux ho with how | ho'
        · rw [how]
          exact ⟨hinv.pos_w, hinv.depth_w, Or.inr (dist_mem_head_aux _ _)⟩
        · obtain ⟨hpos, hdep, hor⟩ := h1 o ho'
          refine ⟨hpos, hdep, ?_⟩
          rcases hor with hle | hmem
          · exact Or.inl hle
          · exact Or.inr (dist_mem_tail_aux _ hmem)
      · cases e with
        | none => exact h2'
        | some e0 =>
          have hlt := hinv.last e0 rfl
          show (e0 :: w :: walkD δ cap c (some w) x rest).Pairwise IsStrictLeftOf
          refine dist_pairwise_cons_mk_aux (fun o ho => ?_) h2'
          rcases dist_mem_cons_aux ho with hoe | ho'
          · rw [hoe]
            exact hlt
          · exact leftRight_trans hlt ((dist_pairwise_cons_aux h2').1 o ho')
      · intro y hy
        rcases dist_mem_cons_aux hy with hyw | hy'
        · rw [hyw]
          exact ⟨w, dist_mem_head_aux _ _, ancOrSelf_refl w⟩
        · obtain ⟨o, ho, hoy⟩ := h4 y hy'
          exact ⟨o, dist_mem_tail_aux _ ho, hoy⟩

/-- **A partition's local walk without (G)** over its stored labels in strictly left-right order (`delta <= D`): its
emitted subtrees are non-nested, each holds a point and has depth `>= delta`, each holds at most `cap` points
locally or is one of the partition's stored labels, and together they cover the partition's stored labels. -/
theorem local_walk_props_noG (hc : AtDepth D c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) :
    (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest, ∀ e' ∈ walkD δ cap (localCounts part p c) none x0 rest,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest,
      0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
        (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support)) ∧
    (∀ l ∈ (localCounts part p c).support,
      ∃ e ∈ walkD δ cap (localCounts part p c) none x0 rest, AncOrSelf e l) := by
  have hcl := atDepth_localCounts hc part p
  have hatom : ∀ x ∈ x0 :: rest, 0 < mass (localCounts part p c) x ∧ δ ≤ x.length := by
    intro x hx
    have hxs := (hlist x).2 hx
    have hlen : x.length = D := hcl x hxs
    rw [mass_eq_apply_of_depth hcl hlen]
    exact ⟨Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hxs), by omega⟩
  have hpw := dist_pairwise_cons_aux hsort
  have hinv : WalkInvDN δ cap (localCounts part p c) none x0 rest :=
    { cap_w := Or.inr hpw.1
      pos_w := (hatom x0 (dist_mem_head_aux _ _)).1
      depth_w := (hatom x0 (dist_mem_head_aux _ _)).2
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      rest_pos := fun y hy => (hatom y (dist_mem_tail_aux _ hy)).1
      rest_depth := fun y hy => (hatom y (dist_mem_tail_aux _ hy)).2
      last := fun e0 he0 => by cases he0 }
  obtain ⟨h1, h2, h4⟩ := walkD_spec_noG hcl δ rest none x0 hinv
  have h2' : (walkD δ cap (localCounts part p c) none x0 rest).Pairwise IsStrictLeftOf := h2
  refine ⟨?_, fun e he => ?_, ?_⟩
  · intro e he e' he' hne
    rcases pairwise_or_of_mem _ h2' e e' he he' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  · obtain ⟨hpos, hdep, hor⟩ := h1 e he
    refine ⟨hpos, hdep, ?_⟩
    rcases hor with hle | hmem
    · exact Or.inl hle
    · exact Or.inr ((hlist e).2 hmem)
  · intro l hl
    exact h4 l ((hlist l).1 hl)

/-! ### The driver's atoms without (G) -/

/-- Raising within a partition keeps the partition's stored labels: a stored label below the raised node lies below
its emitted subtree. -/
theorem sub_raiseD {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length)
    {l : Label} (hl : l ∈ c.support) (hrl : AncOrSelf (raiseD δ E e) l) : AncOrSelf e l := by
  obtain ⟨k, -, -, hr, halone⟩ := raiseD_props hE he hδ
  rw [hr] at hrl
  obtain ⟨e', he', he'l⟩ := hcover l hl
  by_cases hee : e' = e
  · rw [← hee]
    exact he'l
  · rcases ancOrSelf_comparable hrl he'l with h1 | h1
    · exact absurd h1 (halone e' he' hee)
    · exact absurd (ancOrSelf_trans h1 (ancOrSelf_truncate k e)) (hE e' he' e he hee)

/-- **Every driver atom holds a point and, globally, at most `cap` points or all its points in one stored cell.**
Local count = global count under a safe `delta`; an over-full local output is a stored label `e`, and every stored
label below its raised node is on its partition (safety) and below `e` (the raising), so it is `e`. -/
theorem driver_atom_props_noG (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    {y : Label} (hy : y ∈ driverAtoms δ E) : 0 < mass c y ∧ (mass c y ≤ cap ∨ OneCell c y) := by
  obtain ⟨p, e, he, rfl⟩ := hy
  obtain ⟨hpos, hδ, hor⟩ := hloc p e he
  have hmeq := mass_raiseD (hE p) (hcovL p) he hδ
  obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
  rw [mem_support_localCounts] at hl
  have hry : AncOrSelf (raiseD δ (E p) e) l :=
    ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
  have hglob := mass_localCounts hsafe (raiseD_depth (hE p) he hδ) hl.1 hry
  rw [hl.2] at hglob
  rw [← hglob, hmeq]
  refine ⟨hpos, ?_⟩
  rcases hor with hcap | hmem
  · exact Or.inl hcap
  · refine Or.inr ?_
    obtain ⟨hes, hep⟩ := mem_support_localCounts.1 hmem
    refine ⟨e, fun l' hl' hyl' => ?_⟩
    have hp' : part l' = p := by
      rw [← hep]
      exact hsafe _ (raiseD_depth (hE p) he hδ) l' hl' e hes hyl' (raiseD_anc (hE p) he hδ)
    have hl'loc : l' ∈ (localCounts part p c).support := mem_support_localCounts.2 ⟨hl', hp'⟩
    have hel' := sub_raiseD (hE p) (hcovL p) he hδ hl'loc hyl'
    have hlen_e : e.length = D := hc e hes
    have hlen_l' : l'.length = D := hc l' hl'
    exact (eq_of_ancOrSelf_of_length_le hel' (show l'.length ≤ e.length by omega)).symm

/-- **The driver atoms cover every stored label** (no cap on the local outputs). -/
theorem driver_atoms_cover_noG {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l) :
    ∀ l ∈ c.support, ∃ y ∈ driverAtoms δ E, AncOrSelf y l := by
  intro l hl
  have hlp : l ∈ (localCounts part (part l) c).support := mem_support_localCounts.2 ⟨hl, rfl⟩
  obtain ⟨e, he, hel⟩ := hcovL (part l) l hlp
  have hδ := (hlocD (part l) e he).2
  exact ⟨raiseD δ (E (part l)) e, ⟨part l, e, he, rfl⟩, ancOrSelf_trans (raiseD_anc (hE _) he hδ) hel⟩

/-- **The driver atoms form an antichain** (no cap on the local outputs): within a partition by the raising, across
partitions by safety; so the driver's sort sorts an antichain. -/
theorem driver_atoms_antichain_noG {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hsafe : SafeDepth part δ c) {y y' : Label} (hy : y ∈ driverAtoms δ E)
    (hy' : y' ∈ driverAtoms δ E) (hne : y ≠ y') : ¬ AncOrSelf y y' := by
  obtain ⟨p, e, he, rfl⟩ := hy
  obtain ⟨p', e', he', rfl⟩ := hy'
  obtain ⟨hpos, hδ⟩ := hlocD p e he
  obtain ⟨hpos', hδ'⟩ := hlocD p' e' he'
  by_cases hpp : p = p'
  · subst hpp
    have hee : e ≠ e' := fun h => hne (by rw [h])
    exact raiseD_not_nested (hE _) he he' hδ hδ' hee
  · obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
    obtain ⟨l', hl', hle'⟩ := exists_of_mass_pos hpos'
    rw [mem_support_localCounts] at hl hl'
    have hyl := ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
    have hyl' := ancOrSelf_trans (raiseD_anc (hE p') he' hδ') (ancOrSelf_of_truncate_eq hle')
    have hpl : part l ≠ part l' := by
      rw [hl.2, hl'.2]
      exact hpp
    exact (local_outputs_not_nested hsafe (raiseD_depth (hE p) he hδ) (raiseD_depth (hE p') he' hδ')
      hl.1 hyl hl'.1 hyl' hpl).1

/-- **The driver's counts are the global counts.** Under a safe `delta`, a raised local output's count on its
partition is the global count of its node, so the driver's walk over the records' own counts is the walk over the
global counts `mass c` that `lem_mergeNoG_iv` runs. -/
theorem driver_atom_mass_local {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hsafe : SafeDepth part δ c) {p : ℕ} {e : Label} (he : e ∈ E p) :
    mass (localCounts part p c) (raiseD δ (E p) e) = mass c (raiseD δ (E p) e) := by
  obtain ⟨hpos, hδ⟩ := hlocD p e he
  obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
  rw [mem_support_localCounts] at hl
  have hry : AncOrSelf (raiseD δ (E p) e) l :=
    ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)
  have hglob := mass_localCounts hsafe (raiseD_depth (hE p) he hδ) hl.1 hry
  rw [hl.2] at hglob
  exact hglob

/-! ### Lem-MergeNoG (iv) -/

/-- **Lem-MergeNoG (iv).** Under a safe `delta`, let each partition's emitted local subtrees be non-nested, each
holding a point, of depth `>= delta`, and within `cap` locally or a stored label (an over-full stored label kept as
an atom), covering the partition's stored labels. Then the driver's walk `W(0)` over the raised local outputs, in
left-right order, returns `π*_D`: its internal nodes are exactly `I*`. -/
theorem lem_mergeNoG_iv (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ E) :
    internalOf (outFinset cap c y0 ys) = starSet D cap c := by
  have hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length :=
    fun p e he => ⟨(hloc p e he).1, (hloc p e he).2.1⟩
  refine lem_mergeNoG_iii hc y0 ys hsort
    (fun y hy => (driver_atom_props_noG hc hsafe hE hloc hcovL ((hlist y).1 hy)).1)
    (fun l hl => ?_)
    (fun y hy => (driver_atom_props_noG hc hsafe hE hloc hcovL ((hlist y).1 hy)).2)
  obtain ⟨y, hy, hyl⟩ := driver_atoms_cover_noG hE hlocD hcovL l hl
  exact ⟨y, (hlist y).2 hy, hyl⟩

/-- `local_walk_props_noG` for any partition, empty ones included. -/
theorem localWalk_props (hc : AtDepth D c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D) (L : List Label)
    (hsort : L.Pairwise IsStrictLeftOf) (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ L) :
    (∀ e ∈ localWalk δ cap (localCounts part p c) L, ∀ e' ∈ localWalk δ cap (localCounts part p c) L,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ localWalk δ cap (localCounts part p c) L, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support)) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ localWalk δ cap (localCounts part p c) L, AncOrSelf e l) := by
  cases L with
  | nil =>
    have h0 : ∀ e, e ∉ localWalk δ cap (localCounts part p c) [] := by
      intro e he
      first
      | (simp [localWalk] at he; done)
      | (have he' : e ∈ ([] : List Label) := he
         cases he')
    refine ⟨fun e he => absurd he (h0 e), fun e he => absurd he (h0 e), fun l hl => ?_⟩
    have hnil := (hlist l).1 hl
    first
    | (simp at hnil; done)
    | cases hnil
  | cons x0 rest =>
    exact local_walk_props_noG hc hδD x0 rest hsort hlist

/-- **Lem-MergeNoG (iv), with the local walks written out.** Every partition `p` runs `W(delta)` over its stored
labels `xs p`, sorted, keeping an over-full stored label as an atom; the driver runs `W(0)` over the raised local
outputs in left-right order. For every safe `delta <= D` the result is `π*_D`. -/
theorem lem_mergeNoG_iv_walks (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (hsafe : SafeDepth part δ c) (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔
      y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) :
    internalOf (outFinset cap c y0 ys) = starSet D cap c := by
  refine lem_mergeNoG_iv (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})
    hc hsafe ?_ ?_ ?_ y0 ys hsort hlist
  · intro p e he e' he' hne
    exact (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).1 e he e' he' hne
  · intro p e he
    exact (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).2.1 e he
  · intro p l hl
    obtain ⟨e, he, hel⟩ := (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).2.2 l hl
    exact ⟨e, he, hel⟩

end ProveDog.DecisionTheory.L1MDE.MergeNoGDist

#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.walkD_spec_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.local_walk_props_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.sub_raiseD
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atom_props_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atoms_cover_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atoms_antichain_noG
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atom_mass_local
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.lem_mergeNoG_iv
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGDist.lem_mergeNoG_iv_walks
