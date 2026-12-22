/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.StreamCounts
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDog.ProveDog.RegularPaving.PropBlock
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Merge (iii) and Prop-OpCost (iv), the streaming walk's counts and tests: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts.
Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`lookSum`,
`streamWalkC`, `streamTests`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.StreamCounts`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.StreamCounts`, which this module never imports. It imports the Defs
layers of this module and of Stream, MergeWalk, CountMap and Labels (the Statements' own five); the proof modules of
Stream (ported in parallel; cited by its frozen Statements names `runSum_eq`, `lookEnds_iff`, `lookReads_le_lookAdds`,
`runSum_eq_mass`, `lem_merge_iii` and `prop_opCost_iv`), PropBlock (`strictLeft_of_ancOrSelf`) and Labels
(`ancOrSelf_refl`, `ancOrSelf_trans`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `strictLeft_not_nested`,
`strictLeft_of_ext_right`, `strictLeft_of_ext_left` and `leftRight_trans`), all cited, never re-proved; and exactly the
Mathlib files of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/StreamCounts.lean`
(namespace `ProveDog.L1MDE.Stream.Counts`, nested in Stream's), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`
and `IasCert.L1MDE.MergeWalk` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`
and `ProveDog.DecisionTheory.L1MDE.MergeWalk`, and Stream's names, which the source reached through its parent
namespace, reached by `open ProveDog.DecisionTheory.L1MDE.Stream`. Every hypothesis is the statement's own. The
definitions moved to the Defs layer. Where a proof differs from the source's:
- The opens are the Statements' (Labels, CountMap, MergeWalk, Stream). The source's open of `IasCert.L1MDE.Raise` was
  unused and is dropped. The v4.32 PropBlock declared `strictLeft_of_ancOrSelf` into Labels' namespace; here it is
  written with its release name `ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf` (`streamInv_refuse`).
- Private helpers (prefix `counts_`): the list facts `counts_mem_cons_aux`, `counts_mem_head_aux`,
  `counts_mem_tail_aux` and `counts_pairwise_cons_aux`, which stand for the source's `List.mem_cons`,
  `List.mem_cons_self`, `List.mem_cons_of_mem` and `List.pairwise_cons` (whose argument kinds moved between the Lean
  pins; as in the release Stream and MergeNoG, whose helpers are private there) in `streamInv_start`,
  `streamInv_drop`, `streamInv_refuse` and `streamInv_extend`; `counts_overlapsLast_false_aux`, which stands for the
  source's `simpa [overlapsLast]` (`streamInv_extend`); and the cons equations `counts_lookSum_cons`,
  `counts_runSum_cons`, `counts_lookEnds_cons`, `counts_lookAdds_cons`, `counts_runOf_cons`, `counts_streamWalkC_cons`,
  `counts_streamWalk_cons`, `counts_streamTests_cons` and `counts_streamAdds_cons` (each by `rfl`, with `simp only`
  second, as in the release Stream), which carry the second alternative wherever the source unfolds one of these
  definitions with `simp only`.
- Restated steps: `streamTests_le_adds` states the length of `x :: rest` as a fact for `omega` (`hlen`) in place of the
  source's `rw [List.length_cons]` on the goal; `prop_opCost_iv_tests` ascribes `prop_opCost_iv`'s bound its type, so
  that `omega` reads it with this module's terms; `streamWalkC_eq`'s refusal closes its source step with `done`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in: the helpers
  (`⟨h1, h2⟩` against `⟨h2, h1⟩`; `decide_eq_true` against `simp`; the cons equations, `rfl` against `simp only`);
  `lookSum_eq_runSum` and `lookAdds_eq_length` (the empty list: `simp only` against `rfl`; a record: the source's
  `simp only [<definition>, if_pos ..., if_neg ...]` against `rw` with the cons equations and `if_pos` / `if_neg`; the
  sum over `cap`: `simp [lookEnds, hs] at h` against `rw` then `cases`); `streamWalkC_fst` (the empty list: `simp`
  against `rfl`; a record: as before, the refusal's closing `simp only [..., List.map_cons, ih]` against `rw` and
  `all_goals rfl`); `streamInv_extend` (`simpa [overlapsLast]` against `counts_overlapsLast_false_aux`;
  `rw [← hkey]` against `omega`); `streamWalkC_eq` (the empty list: `simp only` against `show` and `rw`; a record: as
  before); `lem_merge_iii_counts` (`rw` against `Eq.trans`); `streamTests_le_adds` (the empty list: `simp only` with
  `omega` against `Nat.zero_le`; a record: as before, each with `omega`; the length fact, `List.length_cons` against
  `rfl`); `prop_opCost_iv_tests` (`rw [Nat.mul_add]` against the term `Nat.mul_add ..`; `simp` against
  `rw [List.length_cons]` with `omega`; the closing `omega` against `Nat.le_trans` with `Nat.add_le_add`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.StreamCounts

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk
  ProveDog.DecisionTheory.L1MDE.Stream

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem counts_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem counts_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem counts_mem_tail_aux {α : Type} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem counts_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- If `A` does not overlap the last emitted subtree `e0`, then `A` does not contain `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem counts_overlapsLast_false_aux {e0 A : Label} (h : overlapsLast (some e0) A = false) :
    ¬ AncOrSelf A e0 := by
  intro hA
  have h3 : overlapsLast (some e0) A = true := by
    show decide (AncOrSelf A e0) = true
    first
    | exact decide_eq_true hA
    | (simp [hA]; done)
  rw [h3] at h
  cases h

/-- `lookSum` on a cons (its second equation). -/
private theorem counts_lookSum_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookSum κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookSum κ cap A (s + κ y) ys else s) else s := by
  first
  | rfl
  | (simp only [lookSum]; done)

/-- Stream's `runSum` on a cons (its second equation). -/
private theorem counts_runSum_cons (κ : Label → ℕ) (A : Label) (s : ℕ) (y : Label) (ys : List Label) :
    runSum κ A s (y :: ys) = if AncOrSelf A y then runSum κ A (s + κ y) ys else s := by
  first
  | rfl
  | (simp only [runSum]; done)

/-- Stream's `lookEnds` on a cons (its second equation). -/
private theorem counts_lookEnds_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookEnds κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookEnds κ cap A (s + κ y) ys else true) else false := by
  first
  | rfl
  | (simp only [lookEnds]; done)

/-- Stream's `lookAdds` on a cons (its second equation). -/
private theorem counts_lookAdds_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookAdds κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookAdds κ cap A (s + κ y) ys + 1 else 0) else 0 := by
  first
  | rfl
  | (simp only [lookAdds]; done)

/-- Stream's `runOf` on a cons (its second equation). -/
private theorem counts_runOf_cons (A y : Label) (ys : List Label) :
    runOf A (y :: ys) = if AncOrSelf A y then y :: runOf A ys else [] := by
  first
  | rfl
  | (simp only [runOf]; done)

/-- `streamWalkC` on a cons (its second equation). -/
private theorem counts_streamWalkC_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
    (x : Label) (rest : List Label) :
    streamWalkC δ cap κ e w n (x :: rest) =
      if AncOrSelf w x then streamWalkC δ cap κ e w n rest
      else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
          lookEnds κ cap (join w x) (n + κ x) rest = true then
        streamWalkC δ cap κ e (join w x) (lookSum κ cap (join w x) (n + κ x) rest) rest
      else (w, n) :: streamWalkC δ cap κ (some w) x (κ x) rest := by
  first
  | rfl
  | (simp only [streamWalkC]; done)

/-- Stream's `streamWalk` on a cons (its second equation). -/
private theorem counts_streamWalk_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
    (x : Label) (rest : List Label) :
    streamWalk δ cap κ e w n (x :: rest) =
      if AncOrSelf w x then streamWalk δ cap κ e w n rest
      else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
          lookEnds κ cap (join w x) (n + κ x) rest = true then
        streamWalk δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
      else w :: streamWalk δ cap κ (some w) x (κ x) rest := by
  first
  | rfl
  | (simp only [streamWalk]; done)

/-- `streamTests` on a cons (its second equation). -/
private theorem counts_streamTests_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
    (x : Label) (rest : List Label) :
    streamTests δ cap κ e w n (x :: rest) =
      if AncOrSelf w x then 1 + streamTests δ cap κ e w n rest
      else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
        if lookEnds κ cap (join w x) (n + κ x) rest = true then
          2 + lookReads κ cap (join w x) (n + κ x) rest +
            streamTests δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
        else 2 + lookReads κ cap (join w x) (n + κ x) rest + streamTests δ cap κ (some w) x (κ x) rest
      else 2 + streamTests δ cap κ (some w) x (κ x) rest := by
  first
  | rfl
  | (simp only [streamTests]; done)

/-- Stream's `streamAdds` on a cons (its second equation). -/
private theorem counts_streamAdds_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
    (x : Label) (rest : List Label) :
    streamAdds δ cap κ e w n (x :: rest) =
      if AncOrSelf w x then streamAdds δ cap κ e w n rest
      else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
        if lookEnds κ cap (join w x) (n + κ x) rest = true then
          1 + lookAdds κ cap (join w x) (n + κ x) rest +
            streamAdds δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
        else 1 + lookAdds κ cap (join w x) (n + κ x) rest + streamAdds δ cap κ (some w) x (κ x) rest
      else streamAdds δ cap κ (some w) x (κ x) rest := by
  first
  | rfl
  | (simp only [streamAdds]; done)

/-! ### The look-ahead's own running sum -/

/-- **The look-ahead's own sum is `runSum`** (Lem-Merge (iii)): when its run ends first, the running sum the
look-ahead stops with is `runSum`, the count `streamWalk` gives the extended subtree. -/
theorem lookSum_eq_runSum (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true → lookSum κ cap A s ys = runSum κ A s ys
  | s, [], _ => by
    first
    | (simp only [lookSum, runSum]; done)
    | rfl
  | s, y :: ys, h => by
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf A y
      · first
        | (simp only [lookEnds, if_pos hs, if_pos hA] at h
           simp only [lookSum, runSum, if_pos hs, if_pos hA]
           exact lookSum_eq_runSum κ cap A (s + κ y) ys h)
        | (rw [counts_lookEnds_cons, if_pos hs, if_pos hA] at h
           rw [counts_lookSum_cons, counts_runSum_cons, if_pos hs, if_pos hA, if_pos hA]
           exact lookSum_eq_runSum κ cap A (s + κ y) ys h)
      · first
        | (simp only [lookSum, runSum, if_pos hs, if_neg hA]; done)
        | (rw [counts_lookSum_cons, counts_runSum_cons, if_pos hs, if_neg hA, if_neg hA]; done)
    · first
      | (simp [lookEnds, hs] at h; done)
      | (rw [counts_lookEnds_cons, if_neg hs] at h
         cases h)

/-- When its run ends first, the look-ahead added exactly the records of the run: `lookAdds` is the run's length. -/
theorem lookAdds_eq_length (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true → lookAdds κ cap A s ys = (runOf A ys).length
  | s, [], _ => by
    first
    | (simp only [lookAdds, runOf, List.length_nil]; done)
    | rfl
  | s, y :: ys, h => by
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf A y
      · first
        | (simp only [lookEnds, if_pos hs, if_pos hA] at h
           have ih := lookAdds_eq_length κ cap A (s + κ y) ys h
           simp only [lookAdds, runOf, if_pos hs, if_pos hA, List.length_cons]
           omega)
        | (rw [counts_lookEnds_cons, if_pos hs, if_pos hA] at h
           have ih := lookAdds_eq_length κ cap A (s + κ y) ys h
           rw [counts_lookAdds_cons, counts_runOf_cons, if_pos hs, if_pos hA, if_pos hA, List.length_cons]
           omega)
      · first
        | (simp only [lookAdds, runOf, if_pos hs, if_neg hA, List.length_nil]; done)
        | (rw [counts_lookAdds_cons, counts_runOf_cons, if_pos hs, if_neg hA, if_neg hA, List.length_nil]; done)
    · first
      | (simp [lookEnds, hs] at h; done)
      | (rw [counts_lookEnds_cons, if_neg hs] at h
         cases h)

/-- **The shadow-count bridge** (Lem-Merge (iii)): when the look-ahead's run ends first, the sum it
stops with is `runSum`, it made exactly `lookAdds` additions, one per record of the run, and its sum is `s` plus the
counts of those records. -/
theorem lookAhead_ends (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (ys : List Label)
    (h : lookEnds κ cap A s ys = true) :
    lookSum κ cap A s ys = runSum κ A s ys ∧ lookAdds κ cap A s ys = (runOf A ys).length ∧
      lookSum κ cap A s ys = s + ((runOf A ys).map κ).sum :=
  ⟨lookSum_eq_runSum κ cap A s ys h, lookAdds_eq_length κ cap A s ys h,
    (lookSum_eq_runSum κ cap A s ys h).trans (runSum_eq κ A s ys)⟩

/-! ### The emitted counts -/

/-- The walk carrying the look-ahead's own sum emits `streamWalk`'s labels (any counts, no hypothesis). -/
theorem streamWalkC_fst (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (streamWalkC δ cap κ e w n rest).map Prod.fst = streamWalk δ cap κ e w n rest
  | [], e, w, n => by
    first
    | (simp [streamWalkC, streamWalk]; done)
    | rfl
  | x :: rest, e, w, n => by
    by_cases hxw : AncOrSelf w x
    · first
      | (simp only [streamWalkC, streamWalk, if_pos hxw]
         exact streamWalkC_fst δ cap κ rest e w n)
      | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_pos hxw, if_pos hxw]
         exact streamWalkC_fst δ cap κ rest e w n)
    · by_cases hc : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
          lookEnds κ cap (join w x) (n + κ x) rest = true
      · first
        | (simp only [streamWalkC, streamWalk, if_neg hxw, if_pos hc]
           rw [lookSum_eq_runSum κ cap (join w x) (n + κ x) rest hc.2.2]
           exact streamWalkC_fst δ cap κ rest e (join w x) _)
        | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_neg hxw, if_neg hxw, if_pos hc, if_pos hc,
             lookSum_eq_runSum κ cap (join w x) (n + κ x) rest hc.2.2]
           exact streamWalkC_fst δ cap κ rest e (join w x) _)
      · have ih := streamWalkC_fst δ cap κ rest (some w) x (κ x)
        first
        | (simp only [streamWalkC, streamWalk, if_neg hxw, if_neg hc, List.map_cons, ih]; done)
        | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_neg hxw, if_neg hxw, if_neg hc, if_neg hc,
             List.map_cons, ih]
           all_goals rfl)

/-- The invariant at the start (from the proof of `lem_merge_iii`). -/
theorem streamInv_start {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {x0 : Label} {rest : List Label}
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    StreamInv δ cap κ c none x0 (κ x0) rest := by
  have hpw := counts_pairwise_cons_aux hsort
  exact
    { count_w := hκ x0 (counts_mem_head_aux _ _)
      count_rest := fun y hy => hκ y (counts_mem_tail_aux _ hy)
      w_ok := Or.inr hpw.1
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      last := fun e0 he0 => by cases he0
      cover := fun l hl => by
        obtain ⟨y, hy, hyl⟩ := hcov l hl
        rcases counts_mem_cons_aux hy with h | h
        · rw [h] at hyl
          exact Or.inl hyl
        · exact Or.inr (Or.inl ⟨y, h, hyl⟩) }

/-- The invariant after a dropped record (from the proof of `stream_eq_walkD`). -/
theorem streamInv_drop {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : AncOrSelf w x) :
    StreamInv δ cap κ c e w n rest := by
  have hrest := counts_pairwise_cons_aux hinv.rest_sorted
  have hw_ok : mass c w ≤ cap ∧ δ ≤ w.length := by
    rcases hinv.w_ok with h | h
    · exact h
    · exact absurd (h x (counts_mem_head_aux _ _)) (fun h' => (strictLeft_not_nested h').1 hxw)
  exact
    { count_w := hinv.count_w
      count_rest := fun y hy => hinv.count_rest y (counts_mem_tail_aux _ hy)
      w_ok := Or.inl hw_ok
      rest_right := fun y hy => hinv.rest_right y (counts_mem_tail_aux _ hy)
      rest_sorted := hrest.2
      last := hinv.last
      cover := fun l hl => by
        rcases hinv.cover l hl with h | ⟨y, hy, hyl⟩ | h
        · exact Or.inl h
        · rcases counts_mem_cons_aux hy with hyx | hy'
          · rw [hyx] at hyl
            exact Or.inl (ancOrSelf_trans hxw hyl)
          · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
        · exact Or.inr (Or.inr h) }

/-- The invariant after a refusal at `x` (from the proof of `stream_eq_walkD`). -/
theorem streamInv_refuse {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x) :
    StreamInv δ cap κ c (some w) x (κ x) rest := by
  have hrest := counts_pairwise_cons_aux hinv.rest_sorted
  have hwx : IsStrictLeftOf w x := by
    rcases hinv.rest_right x (counts_mem_head_aux _ _) with h | h
    · exact absurd h hxw
    · exact h
  exact
    { count_w := hinv.count_rest x (counts_mem_head_aux _ _)
      count_rest := fun y hy => hinv.count_rest y (counts_mem_tail_aux _ hy)
      w_ok := Or.inr hrest.1
      rest_right := fun y hy => Or.inr (hrest.1 y hy)
      rest_sorted := hrest.2
      last := fun e0 he0 => by
        have hw0 : e0 = w := (Option.some.inj he0).symm
        rw [hw0]
        exact hwx
      cover := fun l hl => by
        rcases hinv.cover l hl with h | ⟨y, hy, hyl⟩ | ⟨e0, he0, h⟩
        · exact Or.inr (Or.inr ⟨w, rfl, Or.inl h⟩)
        · rcases counts_mem_cons_aux hy with hyx | hy'
          · rw [hyx] at hyl
            exact Or.inl hyl
          · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
        · have hlt := hinv.last e0 he0
          refine Or.inr (Or.inr ⟨w, rfl, Or.inr ?_⟩)
          rcases h with h | h
          · exact ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hlt h (ancOrSelf_refl w)
          · exact leftRight_trans h hlt }

/-- The invariant after an extension to `A = w ∧ x` with the run's sum as count (from the proof of
`stream_eq_walkD`; the bound `#(A) <= cap` is the look-ahead's verdict, `lookEnds_iff` and `runSum_eq_mass`). -/
theorem streamInv_extend {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x)
    (hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false)
    (hend : lookEnds κ cap (join w x) (n + κ x) rest = true) :
    StreamInv δ cap κ c e (join w x) (runSum κ (join w x) (n + κ x) rest) rest := by
  have hrest := counts_pairwise_cons_aux hinv.rest_sorted
  have hAw := join_ancOrSelf_left w x
  have hAx := join_ancOrSelf_right w x
  have hov : ∀ e0, e = some e0 → ¬ AncOrSelf (join w x) e0 := by
    intro e0 he0
    have h2 := hdo.2
    rw [he0] at h2
    first
    | (simpa [overlapsLast] using h2)
    | exact counts_overlapsLast_false_aux h2
  have hkey := runSum_eq_mass hinv hxw hov
  have hm : mass c (join w x) ≤ cap := by
    first
    | (rw [← hkey]
       exact (lookEnds_iff κ cap (join w x) (n + κ x) rest).1 hend)
    | (have h1 := (lookEnds_iff κ cap (join w x) (n + κ x) rest).1 hend
       omega)
  exact
    { count_w := hkey
      count_rest := fun y hy => hinv.count_rest y (counts_mem_tail_aux _ hy)
      w_ok := Or.inl ⟨hm, hdo.1⟩
      rest_right := fun y hy => by
        by_cases hAy : AncOrSelf (join w x) y
        · exact Or.inl hAy
        · exact Or.inr (strictLeft_of_ext_right hAx (hrest.1 y hy) hAy)
      rest_sorted := hrest.2
      last := fun e0 he0 => strictLeft_of_ext_left (hinv.last e0 he0) hAw (hov e0 he0)
      cover := fun l hl => by
        rcases hinv.cover l hl with h | ⟨y, hy, hyl⟩ | h
        · exact Or.inl (ancOrSelf_trans hAw h)
        · rcases counts_mem_cons_aux hy with hyx | hy'
          · rw [hyx] at hyl
            exact Or.inl (ancOrSelf_trans hAx hyl)
          · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
        · exact Or.inr (Or.inr h) }

/-- **The counts the streaming walk emits** (Lem-Merge (iii), Dfn-Walk's output counts; by induction on the input
list): from an invariant state, the walk carrying the look-ahead's sum emits `streamWalk`'s subtrees, each with its
count `#`. -/
theorem streamWalkC_eq (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ), StreamInv δ cap κ c e w n rest →
      streamWalkC δ cap κ e w n rest = (streamWalk δ cap κ e w n rest).map (fun o => (o, mass c o))
  | [], e, w, n, hinv => by
    first
    | (simp only [streamWalkC, streamWalk, List.map_cons, List.map_nil, hinv.count_w]; done)
    | (show [(w, n)] = [(w, mass c w)]
       rw [hinv.count_w])
  | x :: rest, e, w, n, hinv => by
    by_cases hxw : AncOrSelf w x
    · first
      | (simp only [streamWalkC, streamWalk, if_pos hxw]
         exact streamWalkC_eq δ cap κ c rest e w n (streamInv_drop hinv hxw))
      | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_pos hxw, if_pos hxw]
         exact streamWalkC_eq δ cap κ c rest e w n (streamInv_drop hinv hxw))
    · by_cases hc : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
          lookEnds κ cap (join w x) (n + κ x) rest = true
      · first
        | (simp only [streamWalkC, streamWalk, if_neg hxw, if_pos hc]
           rw [lookSum_eq_runSum κ cap (join w x) (n + κ x) rest hc.2.2]
           exact streamWalkC_eq δ cap κ c rest e (join w x) _ (streamInv_extend hinv hxw ⟨hc.1, hc.2.1⟩ hc.2.2))
        | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_neg hxw, if_neg hxw, if_pos hc, if_pos hc,
             lookSum_eq_runSum κ cap (join w x) (n + κ x) rest hc.2.2]
           exact streamWalkC_eq δ cap κ c rest e (join w x) _ (streamInv_extend hinv hxw ⟨hc.1, hc.2.1⟩ hc.2.2))
      · have ih := streamWalkC_eq δ cap κ c rest (some w) x (κ x) (streamInv_refuse hinv hxw)
        first
        | (simp only [streamWalkC, streamWalk, if_neg hxw, if_neg hc, List.map_cons]
           rw [ih, hinv.count_w]
           done)
        | (rw [counts_streamWalkC_cons, counts_streamWalk_cons, if_neg hxw, if_neg hxw, if_neg hc, if_neg hc,
             List.map_cons, ih, hinv.count_w]
           all_goals rfl)

/-- Every subtree the walk emits from an invariant state carries its count: `(w, n)` emitted gives `n = #(w)`. -/
theorem streamWalkC_count (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) (rest : List Label) (e : Option Label)
    (w : Label) (n : ℕ) (hinv : StreamInv δ cap κ c e w n rest) :
    ∀ p ∈ streamWalkC δ cap κ e w n rest, p.2 = mass c p.1 := by
  intro p hp
  rw [streamWalkC_eq δ cap κ c rest e w n hinv] at hp
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hp
  rfl

/-- **Lem-Merge (iii), the emitted counts.** For atoms `x0 :: rest` in strictly left-right order, each record
carrying its count (`κ y = #(y)`), covering the stored labels (`lem_merge_iii`'s hypotheses): the streaming walk,
carrying the look-ahead's own running sum, emits exactly `W(δ)`'s emitted subtrees (`walkD`), each with its count. -/
theorem lem_merge_iii_counts (δ cap : ℕ) {κ : Label → ℕ} {c : CountMap} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    streamWalkC δ cap κ none x0 (κ x0) rest = (walkD δ cap c none x0 rest).map (fun o => (o, mass c o)) ∧
      (streamWalkC δ cap κ none x0 (κ x0) rest).map Prod.fst = walkD δ cap c none x0 rest ∧
      ∀ p ∈ streamWalkC δ cap κ none x0 (κ x0) rest, p.2 = mass c p.1 := by
  have hinv : StreamInv δ cap κ c none x0 (κ x0) rest := streamInv_start hsort hκ hcov
  have h1 := (lem_merge_iii δ cap x0 rest hsort hκ hcov).1
  have h2 := streamWalkC_eq δ cap κ c rest none x0 (κ x0) hinv
  refine ⟨?_, ?_, streamWalkC_count δ cap κ c rest none x0 (κ x0) hinv⟩
  · first
    | (rw [h2, h1]; done)
    | exact h2.trans (congrArg (List.map (fun o => (o, mass c o))) h1)
  · first
    | (rw [streamWalkC_fst δ cap κ rest none x0 (κ x0), h1]; done)
    | exact (streamWalkC_fst δ cap κ rest none x0 (κ x0)).trans h1

/-! ### The containment tests: Prop-OpCost (iv) -/

/-- **The tests are paid by the additions**: at most the additions plus two per record (any counts), since a
look-ahead reads at most one record more than it adds. -/
theorem streamTests_le_adds (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      streamTests δ cap κ e w n rest ≤ streamAdds δ cap κ e w n rest + 2 * rest.length
  | [], e, w, n => by
    first
    | (simp only [streamTests, streamAdds, List.length_nil] <;> omega)
    | exact Nat.zero_le _
  | x :: rest, e, w, n => by
    have hrl := lookReads_le_lookAdds κ cap (join w x) (n + κ x) rest
    have hlen : (x :: rest).length = rest.length + 1 := by
      first
      | (rw [List.length_cons]; done)
      | rfl
    by_cases hxw : AncOrSelf w x
    · have ih := streamTests_le_adds δ cap κ rest e w n
      first
      | (simp only [streamTests, streamAdds, if_pos hxw] <;> omega)
      | (rw [counts_streamTests_cons, counts_streamAdds_cons, if_pos hxw, if_pos hxw] <;> omega)
    · by_cases hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false
      · by_cases hend : lookEnds κ cap (join w x) (n + κ x) rest = true
        · have ih := streamTests_le_adds δ cap κ rest e (join w x) (runSum κ (join w x) (n + κ x) rest)
          first
          | (simp only [streamTests, streamAdds, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
          | (rw [counts_streamTests_cons, counts_streamAdds_cons, if_neg hxw, if_neg hxw, if_pos hdo, if_pos hdo,
               if_pos hend, if_pos hend] <;> omega)
        · have ih := streamTests_le_adds δ cap κ rest (some w) x (κ x)
          first
          | (simp only [streamTests, streamAdds, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
          | (rw [counts_streamTests_cons, counts_streamAdds_cons, if_neg hxw, if_neg hxw, if_pos hdo, if_pos hdo,
               if_neg hend, if_neg hend] <;> omega)
      · have ih := streamTests_le_adds δ cap κ rest (some w) x (κ x)
        first
        | (simp only [streamTests, streamAdds, if_neg hxw, if_neg hdo] <;> omega)
        | (rw [counts_streamTests_cons, counts_streamAdds_cons, if_neg hxw, if_neg hxw, if_neg hdo,
             if_neg hdo] <;> omega)

/-- **Prop-OpCost (iv), the containment tests.** On `ν` atoms in strictly left-right order, of depth at most `D`,
with counts at least `1` (`prop_opCost_iv`'s hypotheses), the streaming walk makes at most its additions plus
`2 (ν - 1)` containment tests, hence at most `ν (min(D, cap + 1) + 2)`. -/
theorem prop_opCost_iv_tests (δ cap D : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ x0 :: rest, y.length ≤ D)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamTests δ cap κ none x0 (κ x0) rest ≤ streamAdds δ cap κ none x0 (κ x0) rest + 2 * rest.length ∧
      streamTests δ cap κ none x0 (κ x0) rest ≤ (x0 :: rest).length * (min D (cap + 1) + 2) := by
  have h1 := streamTests_le_adds δ cap κ rest none x0 (κ x0)
  have h2 : streamAdds δ cap κ none x0 (κ x0) rest ≤ (x0 :: rest).length * min D (cap + 1) :=
    (prop_opCost_iv δ cap D x0 rest hsort hD hκ).2.2
  have h3 : (x0 :: rest).length * (min D (cap + 1) + 2) =
      (x0 :: rest).length * min D (cap + 1) + (x0 :: rest).length * 2 := by
    first
    | (rw [Nat.mul_add]; done)
    | exact Nat.mul_add ..
  have h4 : rest.length ≤ (x0 :: rest).length := by
    first
    | (simp; done)
    | (rw [List.length_cons]; omega)
  refine ⟨h1, ?_⟩
  first
  | omega
  | (rw [h3]
     exact Nat.le_trans h1 (Nat.add_le_add h2 (by omega)))

end ProveDog.DecisionTheory.L1MDE.StreamCounts

#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.lookSum_eq_runSum
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.lookAdds_eq_length
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.lookAhead_ends
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamWalkC_fst
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamInv_start
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamInv_drop
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamInv_refuse
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamInv_extend
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamWalkC_eq
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamWalkC_count
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.lem_merge_iii_counts
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.streamTests_le_adds
#print axioms ProveDog.DecisionTheory.L1MDE.StreamCounts.prop_opCost_iv_tests
