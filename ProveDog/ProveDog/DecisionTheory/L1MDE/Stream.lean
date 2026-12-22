/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Raise
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.PropBlock
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Merge (iii), the streaming merge walk: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Stream. Of
the three layers (definitions, statements, proofs), this is the proof layer. The definitions (`runOf`, `runSum`,
`lookEnds`, `lookReads`, `lookAdds`, `streamWalk`, `streamAdds`, `streamBuf`, `StreamInv`, `raiseNb`, `delayRaise`,
`raiseStream`, `streamOutput`, `joinSlack`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements
layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Stream`, which this module never imports. It imports the Defs
layers of this module and of Raise, MergeWalk, ThresholdPaving, CountMap and Labels, the proof modules of Raise (ported
in parallel; cited by its frozen Statements names `join_swap`, `join_length_lt_left`, `join_length_lt_right`,
`left_right_join`, `join_length_le_of_between`, `join_length_le_of_between'`, `raiseD_eq_of_max`, `clamp_truncate`,
`deeper_truncate`), ThresholdPaving (`mass_eq_apply_of_depth`), PropBlock (`strictLeft_of_ancOrSelf`), CountMap
(`mass_eq_sum`) and Labels (`ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`, `ancOrSelf_comparable`,
`ancOrSelf_between`, `eq_of_ancOrSelf_of_length_le`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest`,
`join_eq_of_ancOrSelf`, `strictLeft_not_nested`, `strictLeft_of_ext_right`, `strictLeft_of_ext_left`,
`pairwise_or_of_mem`, `leftRight_trans`, `leftRight_asymm`, `leftRight_irrefl`), all cited, never re-proved, and exactly
the Mathlib files of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/Stream.lean`
(namespace `ProveDog.L1MDE.Stream`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.MergeWalk`,
`IasCert.L1MDE.Raise` and `IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.DecisionTheory.L1MDE.MergeWalk`, `ProveDog.DecisionTheory.L1MDE.Raise` and
`ProveDog.RegularPaving.ThresholdPaving`. Every hypothesis is the statement's own. The definitions moved to the Defs
layer. Where a proof differs from the source's:
- The opens are the Statements' (Labels, CountMap, MergeWalk). The source also opened Raise; here Raise's theorems and
  its definitions `clamp` and `deeper` (in two `show` steps of `raiseNb_eq_raiseD`) are written with their full names,
  as are PropBlock's `strictLeft_of_ancOrSelf` and ThresholdPaving's `mass_eq_apply_of_depth`. The generic label
  lemmas the source took from MergeWalk (`ancOrSelf_of_truncate_eq` among them, which it qualified) are Labels'.
- Private helpers (prefix `stream_`): the list facts `stream_mem_cons_aux`, `stream_mem_head_aux`,
  `stream_mem_tail_aux`, `stream_pairwise_cons_aux`, `stream_pairwise_cons_mk_aux`, `stream_pairwise_singleton_aux`,
  `stream_pairwise_pair_aux` and `stream_map_congr_aux`, which stand for the source's `List.mem_cons`,
  `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.pairwise_cons`, `List.map_congr_left` and its `simp` / `simpa` on
  singleton and pair lists (as in the release MergeWalk, whose helpers are private there);
  `stream_overlapsLast_false_aux` and `stream_overlapsLast_of_not_aux`, which stand for the source's
  `simpa [overlapsLast]` (`stream_eq_walkD`); and the
  cons equations `stream_runOf_cons`, `stream_runSum_cons`, `stream_lookEnds_cons`, `stream_lookReads_cons`,
  `stream_lookAdds_cons`, `stream_streamWalk_cons`, `stream_walkD_cons`, `stream_streamAdds_cons` and
  `stream_streamBuf_cons` (each by `rfl`, with `simp only` second), which carry the second alternative wherever the
  source unfolds one of these definitions with `simp only`.
- Tactics outside the imports are replaced: `by_contra` (`raiseNb_eq_raiseD`) by `by_cases`; `by_contra` with `push_neg`
  (`join_length_lt_of_between`, `length_lt_of_below`) by a case split on `Nat.lt_or_ge`.
- Order lemmas: `le_refl` and `le_antisymm` (`raiseD_alone`), `le_of_eq` and `le_trans` (`raiseNb_eq_raiseD`,
  `sum_slack_le`, `streamAdds_le_depth`, `prop_opCost_iv`, `lem_merge_iii_partition`) become their `Nat.` forms;
  `le_max_left`, `le_max_right`, `le_total`, `max_eq_left`, `max_eq_right` (`raiseNb_eq_raiseD`) and `le_total`,
  `min_eq_left`, `min_eq_right` (`prop_opCost_iv`) become `Nat.lt_or_ge` with `omega`; `Nat.mul_le_mul (by simp)
  (le_refl _)` (`prop_opCost_iv`) becomes `Nat.mul_le_mul_right` over a length fact proved by `omega`.
- `simp at` a membership in `[]` (`listSum_eq_single`, `mem_runOf_of_below`, `delayRaise_eq`) becomes `cases`; `simpa
  using` a hypothesis whose type is the goal's up to unfolding `Option.toList` and `++` (`pairwise_emit`,
  `lem_merge_iii`) becomes a type ascription; `simp [hl]` on a pair list (`stream_eq_walkD`) becomes a `show` and
  `stream_pairwise_pair_aux`; in `raiseNb_eq_raiseD` a `le_of_eq (congrArg ...)` bound is kept, the bounds against a
  `max` are closed by `omega`, and the attained join is chosen by `Nat.lt_or_ge`.
- A `rw [...]` followed by a closing tactic is written `rw [...] <;> omega` (or `all_goals`), so a rewrite that already
  closes its goal does not fail.
- `first` keeps the source's step first and a direct proof second (third where listed), each closing its goal on its
  own, in: the helpers (`List.Pairwise.cons` against `List.pairwise_cons`; `decide_eq_true` / `decide_eq_false`
  against `simp`; the cons equations, `rfl` against `simp only`); `listSum_eq_zero` (`simp` against `rfl`);
  `listSum_eq_single` (`cases` against `simp at`); `listSum_finsupp_sum` (nil: `simp` against `simp only` with
  `unfold Finsupp.sum`; cons: `simp only` then `rw` against `rfl` equations then `rw`); `mass_eq_sum_cover` (the
  source's `rw [if_neg]` against `simp`; its closing `rw [..., if_pos / if_neg]` against `rw` then `simp`);
  `runSum_eq`, `le_runSum`, `lookEnds_iff`, `lookReads_le`, `lookAdds_le`, `lookReads_le_lookAdds`,
  `lookReads_zero_counts`, `mem_runOf`, `runOf_pairwise`, `mem_runOf_of_below`,
  `streamBuf_le`, `slack_refuse`, `slack_extend`, `streamAdds_le_slack` and `streamAdds_le_cap` (the source's
  `simp only [<definition>, if_pos ..., if_neg ...]` against `rw` with the cons equations and `if_pos` / `if_neg`; the
  empty-list cases against `rfl`, `Nat.zero_le`, `Nat.le_refl` or `cases`; `lookEnds_iff`'s `simp [...]` closings
  against `simp only` against `rw`); `runSum_eq_mass` (`List.map_congr_left` against `stream_map_congr_aux`; the closing
  `simp only` against `rw`); `pairwise_emit` (type ascription against `simpa`); `stream_eq_walkD` (the walks'
  equations by `simp only` against `rfl` or the cons equations; `rw [lookEnds_iff, hkey]` against `rw [← hkey]`);
  `raiseD_alone` (`dif_pos` by `exact`, `rw`, `simp only`); `raiseNb_eq_raiseD` (`congr 1` with `omega` against a
  `max` equation by `omega`); `delayRaise_eq` and `raiseStream_eq` (`simp only` against `rw` / `show` / `rfl` /
  `exact`); `lem_merge_iii` (`unfold` against `show`); `joinSlack_of_not` and `joinSlack_of_anc` (`simp only` against
  `show` and `rw`); `join_length_lt_of_between` (`List.cons.inj` against `cases`); `sum_slack_le` (`simp` against
  `Nat.zero_le`; `unfold joinSlack` against the term alone against `show` and `omega`); `prop_opCost_iv`
  (`Nat.mul_le_mul_right` against `Nat.mul_le_mul`; the length fact by `List.length_cons` against `rfl`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Stream

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved). -/
private theorem stream_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem stream_mem_head_aux {α : Type} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem stream_mem_tail_aux {α : Type} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- A pairwise-related cons, taken apart (core's `List.pairwise_cons`, one way). -/
private theorem stream_pairwise_cons_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h : (a :: l).Pairwise R) : (∀ a' ∈ l, R a a') ∧ l.Pairwise R := by
  cases h with
  | cons h1 h2 =>
    first
    | exact ⟨h1, h2⟩
    | exact ⟨h2, h1⟩

/-- A pairwise-related cons, put together (core's `List.pairwise_cons`, the other way). -/
private theorem stream_pairwise_cons_mk_aux {R : Label → Label → Prop} {a : Label} {l : List Label}
    (h1 : ∀ a' ∈ l, R a a') (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  first
  | exact List.Pairwise.cons h1 h2
  | exact List.pairwise_cons.2 ⟨h1, h2⟩

/-- A singleton is strictly left-right sorted. -/
private theorem stream_pairwise_singleton_aux (w : Label) : [w].Pairwise IsStrictLeftOf :=
  stream_pairwise_cons_mk_aux (fun _ ha => by cases ha) List.Pairwise.nil

/-- A pair in strictly left-right order is strictly left-right sorted. -/
private theorem stream_pairwise_pair_aux {e0 w : Label} (h : IsStrictLeftOf e0 w) :
    [e0, w].Pairwise IsStrictLeftOf := by
  refine stream_pairwise_cons_mk_aux (fun a ha => ?_) (stream_pairwise_singleton_aux w)
  rcases stream_mem_cons_aux ha with h1 | h1
  · rw [h1]
    exact h
  · cases h1

/-- Two maps that agree on a list map it alike (core's `List.map_congr_left`, re-proved). -/
private theorem stream_map_congr_aux {f g : Label → ℕ} :
    ∀ (l : List Label), (∀ a ∈ l, f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    have h1 : f a = g a := h a (stream_mem_head_aux _ _)
    have h2 : l.map f = l.map g := stream_map_congr_aux l (fun b hb => h b (stream_mem_tail_aux _ hb))
    show f a :: l.map f = g a :: l.map g
    rw [h1, h2]

/-- If `A` does not overlap the last emitted subtree `e0`, then `A` does not contain `e0` (the source's
`simpa [overlapsLast]`). -/
private theorem stream_overlapsLast_false_aux {e0 A : Label} (h : overlapsLast (some e0) A = false) :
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
private theorem stream_overlapsLast_of_not_aux {e0 A : Label} (h : ¬ AncOrSelf A e0) :
    overlapsLast (some e0) A = false := by
  show decide (AncOrSelf A e0) = false
  first
  | exact decide_eq_false h
  | (simp [h]; done)

/-- `runOf` on a cons (its second equation). -/
private theorem stream_runOf_cons (A y : Label) (ys : List Label) :
    runOf A (y :: ys) = if AncOrSelf A y then y :: runOf A ys else [] := by
  first
  | rfl
  | (simp only [runOf]; done)

/-- `runSum` on a cons (its second equation). -/
private theorem stream_runSum_cons (κ : Label → ℕ) (A : Label) (s : ℕ) (y : Label) (ys : List Label) :
    runSum κ A s (y :: ys) = if AncOrSelf A y then runSum κ A (s + κ y) ys else s := by
  first
  | rfl
  | (simp only [runSum]; done)

/-- `lookEnds` on a cons (its second equation). -/
private theorem stream_lookEnds_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookEnds κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookEnds κ cap A (s + κ y) ys else true) else false := by
  first
  | rfl
  | (simp only [lookEnds]; done)

/-- `lookReads` on a cons (its second equation). -/
private theorem stream_lookReads_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookReads κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookReads κ cap A (s + κ y) ys + 1 else 1) else 0 := by
  first
  | rfl
  | (simp only [lookReads]; done)

/-- `lookAdds` on a cons (its second equation). -/
private theorem stream_lookAdds_cons (κ : Label → ℕ) (cap : ℕ) (A : Label) (s : ℕ) (y : Label)
    (ys : List Label) :
    lookAdds κ cap A s (y :: ys) =
      if s ≤ cap then (if AncOrSelf A y then lookAdds κ cap A (s + κ y) ys + 1 else 0) else 0 := by
  first
  | rfl
  | (simp only [lookAdds]; done)

/-- `streamWalk` on a cons (its second equation). -/
private theorem stream_streamWalk_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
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

/-- MergeWalk's `walkD` on a cons (its second equation). -/
private theorem stream_walkD_cons (δ cap : ℕ) (c : CountMap) (e : Option Label) (w x : Label)
    (rest : List Label) :
    walkD δ cap c e w (x :: rest) =
      if δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false then
        walkD δ cap c e (join w x) rest
      else w :: walkD δ cap c (some w) x rest := by
  first
  | rfl
  | (simp only [walkD]; done)

/-- `streamAdds` on a cons (its second equation). -/
private theorem stream_streamAdds_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n : ℕ)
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

/-- `streamBuf` on a cons (its second equation). -/
private theorem stream_streamBuf_cons (δ cap : ℕ) (κ : Label → ℕ) (e : Option Label) (w : Label) (n a : ℕ)
    (x : Label) (rest : List Label) :
    streamBuf δ cap κ e w n a (x :: rest) =
      if AncOrSelf w x then max (a + 1) (streamBuf δ cap κ e w n (a - 1) rest)
      else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
        if lookEnds κ cap (join w x) (n + κ x) rest = true then
          max (max a (lookReads κ cap (join w x) (n + κ x) rest) + 1)
            (streamBuf δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest)
              (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) rest)
        else
          max (max a (lookReads κ cap (join w x) (n + κ x) rest) + 1)
            (streamBuf δ cap κ (some w) x (κ x) (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) rest)
      else max (a + 1) (streamBuf δ cap κ (some w) x (κ x) (a - 1) rest) := by
  first
  | rfl
  | (simp only [streamBuf]; done)

/-! ### Sums over a covering list of cells (from ThmExact, with their proofs) -/

theorem listSum_eq_zero (Q : Label → ℕ) : ∀ t : List Label, (∀ y ∈ t, Q y = 0) → (t.map Q).sum = 0
  | [], _ => by
    first
    | (simp; done)
    | rfl
  | y :: t, h => by
    rw [List.map_cons, List.sum_cons, h y (stream_mem_head_aux _ _),
      listSum_eq_zero Q t (fun z hz => h z (stream_mem_tail_aux _ hz)), Nat.add_zero]

/-- Over a strictly left-right sorted list (no label twice), a sum with one nonzero term is that term. -/
theorem listSum_eq_single (Q : Label → ℕ) {y₀ : Label} : ∀ (as : List Label), as.Pairwise IsStrictLeftOf →
    y₀ ∈ as → (∀ y ∈ as, y ≠ y₀ → Q y = 0) → (as.map Q).sum = Q y₀
  | [], _, hy₀, _ => by
    first
    | cases hy₀
    | (simp at hy₀; done)
  | a :: t, has, hy₀, hQ => by
    have has' := stream_pairwise_cons_aux has
    rw [List.map_cons, List.sum_cons]
    rcases stream_mem_cons_aux hy₀ with h | h
    · have hz : (t.map Q).sum = 0 := by
        apply listSum_eq_zero Q t
        intro y hy
        apply hQ y (stream_mem_tail_aux _ hy)
        intro hyy
        have h1 := has'.1 y hy
        rw [hyy, h] at h1
        exact leftRight_irrefl a h1
      rw [hz, Nat.add_zero, h]
    · have hQa : Q a = 0 := by
        apply hQ a (stream_mem_head_aux _ _)
        intro hay
        have h1 := has'.1 y₀ h
        rw [← hay] at h1
        exact leftRight_irrefl a h1
      rw [hQa, Nat.zero_add]
      exact listSum_eq_single Q t has'.2 h (fun y hy hne => hQ y (stream_mem_tail_aux _ hy) hne)

/-- A list of sums over one count map is the sum over the map of the list. -/
theorem listSum_finsupp_sum (v : CountMap) (F : Label → ℕ) (H : Label → Label → ℕ → ℕ)
    (hF : ∀ y, F y = v.sum (H y)) :
    ∀ as : List Label, (as.map F).sum = v.sum fun l n => (as.map fun y => H y l n).sum
  | [] => by
    first
    | (simp; done)
    | (simp only [List.map_nil, List.sum_nil]; unfold Finsupp.sum; simp; done)
  | y :: t => by
    first
    | (simp only [List.map_cons, List.sum_cons]
       rw [listSum_finsupp_sum v F H hF t, hF y, ← Finsupp.sum_add]
       done)
    | (have e1 : ((y :: t).map F).sum = F y + (t.map F).sum := rfl
       have e2 : (v.sum fun l n => ((y :: t).map fun y => H y l n).sum) =
           v.sum fun l n => H y l n + (t.map fun y => H y l n).sum := rfl
       rw [e1, e2, listSum_finsupp_sum v F H hF t, hF y, ← Finsupp.sum_add])

/-- **A node holds exactly the points of a covering list of cells below it.** If the cells `M` are in strictly
left-right order, all lie at or below `A`, and every stored label below `A` lies below one of them, then
`#(A) = Σ_{m ∈ M} #(m)`. -/
theorem mass_eq_sum_cover {c : CountMap} {A : Label} (M : List Label) (hM : M.Pairwise IsStrictLeftOf)
    (hbelow : ∀ m ∈ M, AncOrSelf A m) (hcov : ∀ l ∈ c.support, AncOrSelf A l → ∃ m ∈ M, AncOrSelf m l) :
    (M.map (mass c)).sum = mass c A := by
  have hanti : ∀ y ∈ M, ∀ y' ∈ M, y ≠ y' → ¬ AncOrSelf y y' := by
    intro y hy y' hy' hne
    rcases pairwise_or_of_mem M hM y y' hy hy' hne with h | h
    · exact (strictLeft_not_nested h).1
    · exact (strictLeft_not_nested h).2
  have hF : ∀ y, mass c y = c.sum fun l n => if truncate y.length l = y then n else 0 :=
    fun y => mass_eq_sum c y
  calc (M.map (mass c)).sum
      = c.sum fun l n => (M.map fun y => if truncate y.length l = y then n else 0).sum :=
        listSum_finsupp_sum c _ _ hF M
    _ = c.sum fun l n => if truncate A.length l = A then n else 0 := by
        apply Finsupp.sum_congr
        intro l hl
        show (M.map fun y => if truncate y.length l = y then c l else 0).sum =
          if truncate A.length l = A then c l else 0
        by_cases hAl : truncate A.length l = A
        · obtain ⟨y₀, hy₀, hy₀l⟩ := hcov l hl (ancOrSelf_of_truncate_eq hAl)
          have hzero : ∀ y ∈ M, y ≠ y₀ → (if truncate y.length l = y then c l else 0) = 0 := by
            intro y hy hne
            have hyl : ¬ truncate y.length l = y := by
              intro h
              rcases ancOrSelf_comparable (ancOrSelf_of_truncate_eq h) hy₀l with h' | h'
              · exact hanti y hy y₀ hy₀ hne h'
              · exact hanti y₀ hy₀ y hy (Ne.symm hne) h'
            first
            | (rw [if_neg hyl]; done)
            | (simp [hyl]; done)
          first
          | (rw [listSum_eq_single _ M hM hy₀ hzero, if_pos hy₀l.2, if_pos hAl]; done)
          | (rw [listSum_eq_single _ M hM hy₀ hzero]; simp [hy₀l.2, hAl]; done)
        · have hzero : ∀ y ∈ M, (if truncate y.length l = y then c l else 0) = 0 := by
            intro y hy
            have hyl : ¬ truncate y.length l = y := fun h =>
              hAl (ancOrSelf_trans (hbelow y hy) (ancOrSelf_of_truncate_eq h)).2
            first
            | (rw [if_neg hyl]; done)
            | (simp [hyl]; done)
          first
          | (rw [listSum_eq_zero _ M hzero, if_neg hAl]; done)
          | (rw [listSum_eq_zero _ M hzero]; simp [hAl]; done)
    _ = mass c A := (mass_eq_sum c A).symm

/-! ### The look-ahead of one decision -/

theorem runSum_eq (κ : Label → ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), runSum κ A s ys = s + ((runOf A ys).map κ).sum
  | s, [] => by
    first
    | (simp only [runSum, runOf, List.map_nil, List.sum_nil, Nat.add_zero]; done)
    | rfl
  | s, y :: ys => by
    by_cases h : AncOrSelf A y
    · first
      | (simp only [runSum, runOf, if_pos h, List.map_cons, List.sum_cons]
         rw [runSum_eq κ A (s + κ y) ys]
         all_goals omega)
      | (rw [stream_runSum_cons, stream_runOf_cons, if_pos h, if_pos h, List.map_cons, List.sum_cons,
           runSum_eq κ A (s + κ y) ys]
         all_goals omega)
    · first
      | (simp only [runSum, runOf, if_neg h, List.map_nil, List.sum_nil, Nat.add_zero]; done)
      | (rw [stream_runSum_cons, stream_runOf_cons, if_neg h, if_neg h, List.map_nil, List.sum_nil,
           Nat.add_zero])

theorem le_runSum (κ : Label → ℕ) (A : Label) : ∀ (s : ℕ) (ys : List Label), s ≤ runSum κ A s ys
  | s, [] => by
    first
    | (simp only [runSum] <;> omega)
    | exact Nat.le_refl s
  | s, y :: ys => by
    have ih := le_runSum κ A (s + κ y) ys
    by_cases h : AncOrSelf A y
    · first
      | (simp only [runSum, if_pos h] <;> omega)
      | (rw [stream_runSum_cons, if_pos h] <;> omega)
    · first
      | (simp only [runSum, if_neg h] <;> omega)
      | (rw [stream_runSum_cons, if_neg h] <;> omega)

/-- **The look-ahead decides `#_W(A) <= cap` exactly.** Its verdict is `runSum <= cap`: the partial sums never
decrease, so stopping as soon as the sum exceeds `cap`, or at the first record outside `A`, decides it (Lem-Merge
(iii)'s proof; counts of `0` included). -/
theorem lookEnds_iff (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true ↔ runSum κ A s ys ≤ cap
  | s, [] => by
    by_cases hs : s ≤ cap
    · first
      | (simp [lookEnds, runSum, hs]; done)
      | (simp only [lookEnds, runSum, if_pos hs]; exact ⟨fun _ => hs, fun _ => rfl⟩)
      | (show (if s ≤ cap then true else false) = true ↔ s ≤ cap
         rw [if_pos hs]
         exact ⟨fun _ => hs, fun _ => rfl⟩)
    · first
      | (simp [lookEnds, runSum, hs]; done)
      | (simp only [lookEnds, runSum, if_neg hs]; exact ⟨fun h => by cases h, fun h => absurd h hs⟩)
      | (show (if s ≤ cap then true else false) = true ↔ s ≤ cap
         rw [if_neg hs]
         exact ⟨fun h => by cases h, fun h => absurd h hs⟩)
  | s, y :: ys => by
    by_cases hs : s ≤ cap
    · by_cases hy : AncOrSelf A y
      · first
        | (simp only [lookEnds, runSum, if_pos hs, if_pos hy]
           exact lookEnds_iff κ cap A (s + κ y) ys)
        | (rw [stream_lookEnds_cons, stream_runSum_cons, if_pos hs, if_pos hy, if_pos hy]
           exact lookEnds_iff κ cap A (s + κ y) ys)
      · first
        | (simp [lookEnds, runSum, hs, hy]; done)
        | (simp only [lookEnds, runSum, if_pos hs, if_neg hy]; exact ⟨fun _ => hs, fun _ => rfl⟩)
        | (rw [stream_lookEnds_cons, stream_runSum_cons, if_pos hs, if_neg hy, if_neg hy]
           exact ⟨fun _ => hs, fun _ => rfl⟩)
    · have h1 := le_runSum κ A s (y :: ys)
      constructor
      · intro h
        first
        | (simp [lookEnds, hs] at h; done)
        | (rw [stream_lookEnds_cons, if_neg hs] at h
           cases h)
      · intro h
        omega

/-- **The look-ahead reads at most `cap + 1 - s` records** when every count is at least `1` (Lem-Merge (iii), the
buffer: from the sum `s >= 2` of a decision, at most `max(cap - 1, 0)` records beyond the current atom). -/
theorem lookReads_le (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), (∀ y ∈ ys, 1 ≤ κ y) → lookReads κ cap A s ys ≤ cap + 1 - s
  | s, [], _ => by
    first
    | (simp only [lookReads] <;> omega)
    | exact Nat.zero_le _
  | s, y :: ys, hκ => by
    have hy1 := hκ y (stream_mem_head_aux _ _)
    have ih := lookReads_le κ cap A (s + κ y) ys (fun z hz => hκ z (stream_mem_tail_aux _ hz))
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf A y
      · first
        | (simp only [lookReads, if_pos hs, if_pos hA] <;> omega)
        | (rw [stream_lookReads_cons, if_pos hs, if_pos hA] <;> omega)
      · first
        | (simp only [lookReads, if_pos hs, if_neg hA] <;> omega)
        | (rw [stream_lookReads_cons, if_pos hs, if_neg hA] <;> omega)
    · first
      | (simp only [lookReads, if_neg hs] <;> omega)
      | (rw [stream_lookReads_cons, if_neg hs] <;> omega)

/-- The look-ahead adds at most `cap + 1 - s` records when every count is at least `1`. -/
theorem lookAdds_le (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), (∀ y ∈ ys, 1 ≤ κ y) → lookAdds κ cap A s ys ≤ cap + 1 - s
  | s, [], _ => by
    first
    | (simp only [lookAdds] <;> omega)
    | exact Nat.zero_le _
  | s, y :: ys, hκ => by
    have hy1 := hκ y (stream_mem_head_aux _ _)
    have ih := lookAdds_le κ cap A (s + κ y) ys (fun z hz => hκ z (stream_mem_tail_aux _ hz))
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf A y
      · first
        | (simp only [lookAdds, if_pos hs, if_pos hA] <;> omega)
        | (rw [stream_lookAdds_cons, if_pos hs, if_pos hA] <;> omega)
      · first
        | (simp only [lookAdds, if_pos hs, if_neg hA] <;> omega)
        | (rw [stream_lookAdds_cons, if_pos hs, if_neg hA] <;> omega)
    · first
      | (simp only [lookAdds, if_neg hs] <;> omega)
      | (rw [stream_lookAdds_cons, if_neg hs] <;> omega)

/-- A look-ahead reads at most one record more than it adds (the first record outside `A`). -/
theorem lookReads_le_lookAdds (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookReads κ cap A s ys ≤ lookAdds κ cap A s ys + 1
  | s, [] => by
    first
    | (simp only [lookReads, lookAdds] <;> omega)
    | exact Nat.zero_le _
  | s, y :: ys => by
    have ih := lookReads_le_lookAdds κ cap A (s + κ y) ys
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf A y
      · first
        | (simp only [lookReads, lookAdds, if_pos hs, if_pos hA] <;> omega)
        | (rw [stream_lookReads_cons, stream_lookAdds_cons, if_pos hs, if_pos hs, if_pos hA,
             if_pos hA] <;> omega)
      · first
        | (simp only [lookReads, lookAdds, if_pos hs, if_neg hA] <;> omega)
        | (rw [stream_lookReads_cons, stream_lookAdds_cons, if_pos hs, if_pos hs, if_neg hA,
             if_neg hA] <;> omega)
    · first
      | (simp only [lookReads, lookAdds, if_neg hs] <;> omega)
      | (rw [stream_lookReads_cons, stream_lookAdds_cons, if_neg hs, if_neg hs] <;> omega)

/-- **A count of `0` voids the buffer bound** (Prop-OpCost (iv), last sentence): if every record lies below `A` and
has count `0`, a look-ahead that starts within `cap` reads all of them, however many. -/
theorem lookReads_zero_counts (κ : Label → ℕ) (cap : ℕ) (A : Label) {s : ℕ} (hs : s ≤ cap) :
    ∀ (ys : List Label), (∀ y ∈ ys, κ y = 0) → (∀ y ∈ ys, AncOrSelf A y) → lookReads κ cap A s ys = ys.length
  | [], _, _ => by
    first
    | (simp only [lookReads, List.length_nil]; done)
    | rfl
  | y :: ys, h0, hA => by
    have hy0 := h0 y (stream_mem_head_aux _ _)
    have hAy := hA y (stream_mem_head_aux _ _)
    have ih := lookReads_zero_counts κ cap A hs ys (fun z hz => h0 z (stream_mem_tail_aux _ hz))
      (fun z hz => hA z (stream_mem_tail_aux _ hz))
    first
    | (simp only [lookReads, if_pos hs, if_pos hAy, hy0, Nat.add_zero, ih, List.length_cons]; done)
    | (rw [stream_lookReads_cons, if_pos hs, if_pos hAy, hy0, Nat.add_zero, ih, List.length_cons])

/-- Every member of the run `runOf A ys` is a member of `ys` at or below `A`. -/
theorem mem_runOf {A : Label} : ∀ (ys : List Label) (y : Label), y ∈ runOf A ys → y ∈ ys ∧ AncOrSelf A y
  | [], y, h => by
    first
    | (simp [runOf] at h; done)
    | (have h' : y ∈ ([] : List Label) := h
       cases h')
  | z :: zs, y, h => by
    by_cases hz : AncOrSelf A z
    · have h' : y ∈ z :: runOf A zs := by
        first
        | (simp only [runOf, if_pos hz] at h; exact h)
        | (rw [stream_runOf_cons, if_pos hz] at h; exact h)
      rcases stream_mem_cons_aux h' with hyz | hy
      · rw [hyz]
        exact ⟨stream_mem_head_aux _ _, hz⟩
      · obtain ⟨h1, h2⟩ := mem_runOf zs y hy
        exact ⟨stream_mem_tail_aux _ h1, h2⟩
    · exfalso
      first
      | (simp [runOf, hz] at h; done)
      | (rw [stream_runOf_cons, if_neg hz] at h
         cases h)

/-- If `ys` is strictly left-right sorted, so is the run `runOf A ys`. -/
theorem runOf_pairwise {A : Label} : ∀ (ys : List Label), ys.Pairwise IsStrictLeftOf →
    (runOf A ys).Pairwise IsStrictLeftOf
  | [], _ => by
    first
    | (simp [runOf]; done)
    | exact List.Pairwise.nil
  | z :: zs, h => by
    have h' := stream_pairwise_cons_aux h
    by_cases hz : AncOrSelf A z
    · have e : runOf A (z :: zs) = z :: runOf A zs := by
        first
        | (simp only [runOf, if_pos hz]; done)
        | (rw [stream_runOf_cons, if_pos hz])
      rw [e]
      exact stream_pairwise_cons_mk_aux (fun y hy => h'.1 y (mem_runOf zs y hy).1) (runOf_pairwise zs h'.2)
    · have e : runOf A (z :: zs) = [] := by
        first
        | (simp only [runOf, if_neg hz]; done)
        | (rw [stream_runOf_cons, if_neg hz])
      rw [e]
      exact List.Pairwise.nil

/-- In a strictly left-right sorted stream after `x`, every record below `A ⊒ x` lies in the run below `A`
(the records below `A` are contiguous, `Labels.ancOrSelf_between`). -/
theorem mem_runOf_of_below {A x : Label} (hAx : AncOrSelf A x) : ∀ (ys : List Label),
    (∀ y ∈ ys, IsStrictLeftOf x y) → ys.Pairwise IsStrictLeftOf → ∀ (y : Label), y ∈ ys → AncOrSelf A y →
      y ∈ runOf A ys
  | [], _, _, y, hy, _ => by
    first
    | cases hy
    | (simp at hy; done)
  | z :: zs, hx, hs, y, hy, hAy => by
    have hs' := stream_pairwise_cons_aux hs
    by_cases hz : AncOrSelf A z
    · have e : runOf A (z :: zs) = z :: runOf A zs := by
        first
        | (simp only [runOf, if_pos hz]; done)
        | (rw [stream_runOf_cons, if_pos hz])
      rw [e]
      rcases stream_mem_cons_aux hy with hyz | hy'
      · rw [hyz]
        exact stream_mem_head_aux _ _
      · exact stream_mem_tail_aux _
          (mem_runOf_of_below hAx zs (fun u hu => hx u (stream_mem_tail_aux _ hu)) hs'.2 y hy' hAy)
    · exfalso
      rcases stream_mem_cons_aux hy with hyz | hy'
      · rw [hyz] at hAy
        exact hz hAy
      · exact hz (ancOrSelf_between (hx z (stream_mem_head_aux _ _)) (hs'.1 y hy') hAx hAy)

/-! ### The streaming walk -/

/-- **The run's sum is `#(A)`** (Lem-Merge (iii)'s proof): at a decision that passes the depth and overlap tests, the
stored labels below `A = t ∧ x` lie below `t`, below `x`, or below a record of the run (none below the emitted part, as
`A` does not contain the last emitted subtree), so `#(A) = #(t) + κ(x) + Σ_run κ`. -/
theorem runSum_eq_mass {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x)
    (hov : ∀ e0, e = some e0 → ¬ AncOrSelf (join w x) e0) :
    runSum κ (join w x) (n + κ x) rest = mass c (join w x) := by
  have hrest := stream_pairwise_cons_aux hinv.rest_sorted
  have hAw := join_ancOrSelf_left w x
  have hAx := join_ancOrSelf_right w x
  have hwx : IsStrictLeftOf w x := by
    rcases hinv.rest_right x (stream_mem_head_aux _ _) with h | h
    · exact absurd h hxw
    · exact h
  have hrun := runOf_pairwise (A := join w x) rest hrest.2
  have hM : (w :: x :: runOf (join w x) rest).Pairwise IsStrictLeftOf := by
    refine stream_pairwise_cons_mk_aux (fun m hm => ?_)
      (stream_pairwise_cons_mk_aux (fun m hm => hrest.1 m (mem_runOf rest m hm).1) hrun)
    rcases stream_mem_cons_aux hm with h | h
    · rw [h]
      exact hwx
    · exact leftRight_trans hwx (hrest.1 m (mem_runOf rest m h).1)
  have hbelow : ∀ m ∈ w :: x :: runOf (join w x) rest, AncOrSelf (join w x) m := by
    intro m hm
    rcases stream_mem_cons_aux hm with h | h
    · rw [h]
      exact hAw
    · rcases stream_mem_cons_aux h with h | h
      · rw [h]
        exact hAx
      · exact (mem_runOf rest m h).2
  have hcov : ∀ l ∈ c.support, AncOrSelf (join w x) l →
      ∃ m ∈ w :: x :: runOf (join w x) rest, AncOrSelf m l := by
    intro l hl hAl
    rcases hinv.cover l hl with h | ⟨y, hy, hyl⟩ | ⟨e0, he0, h⟩
    · exact ⟨w, stream_mem_head_aux _ _, h⟩
    · rcases stream_mem_cons_aux hy with hyx | hy'
      · rw [hyx] at hyl
        exact ⟨x, stream_mem_tail_aux _ (stream_mem_head_aux _ _), hyl⟩
      · rcases ancOrSelf_comparable hAl hyl with h | h
        · exact ⟨y, stream_mem_tail_aux _ (stream_mem_tail_aux _
            (mem_runOf_of_below hAx rest hrest.1 hrest.2 y hy' h)), hyl⟩
        · exact absurd (ancOrSelf_trans h hAx) (strictLeft_not_nested (hrest.1 y hy')).2
    · exfalso
      have hlt := hinv.last e0 he0
      rcases h with h | h
      · rcases ancOrSelf_comparable hAl h with h' | h'
        · exact hov e0 he0 h'
        · exact (strictLeft_not_nested hlt).1 (ancOrSelf_trans h' hAw)
      · exact hov e0 he0 (ancOrSelf_between h hlt hAl hAw)
  have hsum := mass_eq_sum_cover (w :: x :: runOf (join w x) rest) hM hbelow hcov
  have hmap : (runOf (join w x) rest).map κ = (runOf (join w x) rest).map (mass c) := by
    first
    | exact List.map_congr_left
        (fun y hy => hinv.count_rest y (stream_mem_tail_aux _ (mem_runOf rest y hy).1))
    | exact stream_map_congr_aux _
        (fun y hy => hinv.count_rest y (stream_mem_tail_aux _ (mem_runOf rest y hy).1))
  rw [runSum_eq, hinv.count_w, hinv.count_rest x (stream_mem_head_aux _ _), hmap, ← hsum]
  first
  | (simp only [List.map_cons, List.sum_cons] <;> omega)
  | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] <;> omega)

/-- Emitting `w` keeps the emitted list, preceded by the last emitted subtree, strictly left-right sorted. -/
theorem pairwise_emit {e : Option Label} {w : Label} {L : List Label}
    (hlast : ∀ e0, e = some e0 → IsStrictLeftOf e0 w) (h : ((some w).toList ++ L).Pairwise IsStrictLeftOf) :
    (e.toList ++ w :: L).Pairwise IsStrictLeftOf := by
  have h' : (w :: L).Pairwise IsStrictLeftOf := by
    first
    | exact h
    | simpa using h
  cases e with
  | none =>
    first
    | exact h'
    | simpa using h'
  | some e0 =>
    have hlt := hlast e0 rfl
    show (e0 :: w :: L).Pairwise IsStrictLeftOf
    refine stream_pairwise_cons_mk_aux (fun o ho => ?_) h'
    rcases stream_mem_cons_aux ho with hoe | ho'
    · rw [hoe]
      exact hlt
    · exact leftRight_trans hlt ((stream_pairwise_cons_aux h').1 o ho')

/-- **The streaming walk emits what `W(δ)` emits** (Lem-Merge (iii), by induction on the input list): from an
invariant state, `streamWalk` and `walkD` return the same list, and that list, preceded by the last emitted subtree,
is strictly left-right sorted. -/
theorem stream_eq_walkD (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) (rest : List Label) :
    ∀ (e : Option Label) (w : Label) (n : ℕ), StreamInv δ cap κ c e w n rest →
      streamWalk δ cap κ e w n rest = walkD δ cap c e w rest ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf := by
  induction rest with
  | nil =>
    intro e w n hinv
    have h1 : streamWalk δ cap κ e w n [] = [w] := by
      first
      | (simp only [streamWalk]; done)
      | rfl
    have h2 : walkD δ cap c e w [] = [w] := by
      first
      | (simp only [walkD]; done)
      | rfl
    rw [h1, h2]
    refine ⟨rfl, ?_⟩
    cases e with
    | none =>
      show [w].Pairwise IsStrictLeftOf
      exact stream_pairwise_singleton_aux w
    | some e0 =>
      have hl := hinv.last e0 rfl
      show [e0, w].Pairwise IsStrictLeftOf
      exact stream_pairwise_pair_aux hl
  | cons x rest ih =>
    intro e w n hinv
    have hrest := stream_pairwise_cons_aux hinv.rest_sorted
    have hAw := join_ancOrSelf_left w x
    have hAx := join_ancOrSelf_right w x
    by_cases hxw : AncOrSelf w x
    · -- a buffered record of an absorbed run: dropped; `W(δ)` absorbs it by an extension leaving `t` unchanged
      have hw_ok : mass c w ≤ cap ∧ δ ≤ w.length := by
        rcases hinv.w_ok with h | h
        · exact h
        · exact absurd (h x (stream_mem_head_aux _ _)) (fun h' => (strictLeft_not_nested h').1 hxw)
      have hjoin : join w x = w := join_eq_of_ancOrSelf hxw
      have hov : overlapsLast e w = false := by
        cases e with
        | none => rfl
        | some e0 =>
          exact stream_overlapsLast_of_not_aux (strictLeft_not_nested (hinv.last e0 rfl)).2
      have hcond : δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false := by
        rw [hjoin]
        exact ⟨hw_ok.2, hw_ok.1, hov⟩
      have hs : streamWalk δ cap κ e w n (x :: rest) = streamWalk δ cap κ e w n rest := by
        first
        | (simp only [streamWalk, if_pos hxw]; done)
        | (rw [stream_streamWalk_cons, if_pos hxw])
      have hm : walkD δ cap c e w (x :: rest) = walkD δ cap c e w rest := by
        first
        | (simp only [walkD, if_pos hcond]
           rw [hjoin]
           done)
        | (rw [stream_walkD_cons, if_pos hcond, hjoin])
      have hinv' : StreamInv δ cap κ c e w n rest :=
        { count_w := hinv.count_w
          count_rest := fun y hy => hinv.count_rest y (stream_mem_tail_aux _ hy)
          w_ok := Or.inl hw_ok
          rest_right := fun y hy => hinv.rest_right y (stream_mem_tail_aux _ hy)
          rest_sorted := hrest.2
          last := hinv.last
          cover := fun l hl => by
            rcases hinv.cover l hl with h | ⟨y, hy, hyl⟩ | h
            · exact Or.inl h
            · rcases stream_mem_cons_aux hy with hyx | hy'
              · rw [hyx] at hyl
                exact Or.inl (ancOrSelf_trans hxw hyl)
              · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
            · exact Or.inr (Or.inr h) }
      rw [hs, hm]
      exact ih e w n hinv'
    · have hwx : IsStrictLeftOf w x := by
        rcases hinv.rest_right x (stream_mem_head_aux _ _) with h | h
        · exact absurd h hxw
        · exact h
      -- the state after a refusal at `x`
      have hinvR : StreamInv δ cap κ c (some w) x (κ x) rest :=
        { count_w := hinv.count_rest x (stream_mem_head_aux _ _)
          count_rest := fun y hy => hinv.count_rest y (stream_mem_tail_aux _ hy)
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
            · rcases stream_mem_cons_aux hy with hyx | hy'
              · rw [hyx] at hyl
                exact Or.inl hyl
              · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
            · have hlt := hinv.last e0 he0
              refine Or.inr (Or.inr ⟨w, rfl, Or.inr ?_⟩)
              rcases h with h | h
              · exact ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hlt h (ancOrSelf_refl w)
              · exact leftRight_trans h hlt }
      obtain ⟨hR1, hR2⟩ := ih (some w) x (κ x) hinvR
      have hrefuse : (¬ (δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
            lookEnds κ cap (join w x) (n + κ x) rest = true)) →
          (¬ (δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false)) →
          streamWalk δ cap κ e w n (x :: rest) = walkD δ cap c e w (x :: rest) ∧
          (e.toList ++ walkD δ cap c e w (x :: rest)).Pairwise IsStrictLeftOf := by
        intro hc1 hc2
        have hs : streamWalk δ cap κ e w n (x :: rest) = w :: streamWalk δ cap κ (some w) x (κ x) rest := by
          first
          | (simp only [streamWalk, if_neg hxw, if_neg hc1]; done)
          | (rw [stream_streamWalk_cons, if_neg hxw, if_neg hc1])
        have hm : walkD δ cap c e w (x :: rest) = w :: walkD δ cap c (some w) x rest := by
          first
          | (simp only [walkD, if_neg hc2]; done)
          | (rw [stream_walkD_cons, if_neg hc2])
        rw [hs, hm, hR1]
        exact ⟨rfl, pairwise_emit hinv.last hR2⟩
      by_cases hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false
      · have hov : ∀ e0, e = some e0 → ¬ AncOrSelf (join w x) e0 := by
          intro e0 he0
          have h2 := hdo.2
          rw [he0] at h2
          exact stream_overlapsLast_false_aux h2
        have hkey := runSum_eq_mass hinv hxw hov
        have hiff : lookEnds κ cap (join w x) (n + κ x) rest = true ↔ mass c (join w x) ≤ cap := by
          first
          | (rw [lookEnds_iff, hkey]; done)
          | (rw [← hkey]
             exact lookEnds_iff κ cap (join w x) (n + κ x) rest)
        by_cases hm : mass c (join w x) ≤ cap
        · -- both walks extend to `A`
          have hc1 : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
              lookEnds κ cap (join w x) (n + κ x) rest = true := ⟨hdo.1, hdo.2, hiff.2 hm⟩
          have hc2 : δ ≤ (join w x).length ∧ mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false :=
            ⟨hdo.1, hm, hdo.2⟩
          have hs : streamWalk δ cap κ e w n (x :: rest) =
              streamWalk δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest := by
            first
            | (simp only [streamWalk, if_neg hxw, if_pos hc1]; done)
            | (rw [stream_streamWalk_cons, if_neg hxw, if_pos hc1])
          have hw : walkD δ cap c e w (x :: rest) = walkD δ cap c e (join w x) rest := by
            first
            | (simp only [walkD, if_pos hc2]; done)
            | (rw [stream_walkD_cons, if_pos hc2])
          have hinv' : StreamInv δ cap κ c e (join w x) (runSum κ (join w x) (n + κ x) rest) rest :=
            { count_w := hkey
              count_rest := fun y hy => hinv.count_rest y (stream_mem_tail_aux _ hy)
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
                · rcases stream_mem_cons_aux hy with hyx | hy'
                  · rw [hyx] at hyl
                    exact Or.inl (ancOrSelf_trans hAx hyl)
                  · exact Or.inr (Or.inl ⟨y, hy', hyl⟩)
                · exact Or.inr (Or.inr h) }
          rw [hs, hw]
          exact ih e (join w x) _ hinv'
        · -- both refuse: the sum exceeds `cap`
          exact hrefuse (fun h => hm (hiff.1 h.2.2)) (fun h => hm h.2.1)
      · -- both refuse: depth or overlap
        exact hrefuse (fun h => hdo ⟨h.1, h.2.1⟩) (fun h => hdo ⟨h.1, h.2.2⟩)

/-! ### The raising, one subtree late -/

/-- With one emitted subtree, the raising is `e|_δ` (Dfn-Walk). -/
theorem raiseD_alone {δ : ℕ} {E : Set Label} {e : Label} (h : ∀ e' ∈ E, e' = e) :
    raiseD δ E e = truncate δ e := by
  classical
  have halone : ∀ k, Alone E e (truncate k e) := by
    intro k e' he' hne
    exact absurd (h e' he') hne
  have hex : ∃ k, δ ≤ k ∧ Alone E e (truncate k e) := ⟨δ, Nat.le_refl δ, halone δ⟩
  have hfind : Nat.find hex = δ :=
    Nat.le_antisymm (Nat.find_min' hex ⟨Nat.le_refl δ, halone δ⟩) (Nat.find_spec hex).1
  have hr : raiseD δ E e = truncate (Nat.find hex) e := by
    unfold raiseD
    first
    | exact dif_pos hex
    | (rw [dif_pos hex]; done)
    | (simp only [dif_pos hex]; done)
  rw [hr, hfind]

/-- **The neighbour-join raising is `raiseD`** (Lem-CountWalk (d), index-free): in a non-nested family `E`, if `p` is
the left neighbour of `e` and `n` its right neighbour (every other member lies at or left of `p`, or at or right of
`n`), then `raiseNb δ p e n = raiseD δ E e`, for every depth limit `δ`. -/
theorem raiseNb_eq_raiseD (δ : ℕ) {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (p nx : Option Label)
    (hp : ∀ q, p = some q → q ∈ E ∧ IsStrictLeftOf q e)
    (hn : ∀ m, nx = some m → m ∈ E ∧ IsStrictLeftOf e m)
    (hcls : ∀ e' ∈ E, e' ≠ e → (∃ q, p = some q ∧ (e' = q ∨ IsStrictLeftOf e' q)) ∨
      (∃ m, nx = some m ∧ (e' = m ∨ IsStrictLeftOf m e'))) :
    raiseNb δ p e nx = raiseD δ E e := by
  cases p with
  | none =>
    cases nx with
    | none =>
      have hall : ∀ e' ∈ E, e' = e := by
        intro e' he'
        by_cases hne : e' = e
        · exact hne
        · exfalso
          rcases hcls e' he' hne with ⟨q, hq, -⟩ | ⟨m, hm, -⟩
          · cases hq
          · cases hm
      show truncate δ e = raiseD δ E e
      rw [raiseD_alone hall]
    | some m =>
      obtain ⟨hmE, hem⟩ := hn m rfl
      have hnem : m ≠ e := fun h => by
        rw [h] at hem
        exact leftRight_irrefl e hem
      have hl := (ProveDog.DecisionTheory.L1MDE.Raise.left_right_join hem).1
      have hlt := ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_left (strictLeft_not_nested hem).1
      have hr : raiseD δ E e = truncate (max δ ((join e m).length + 1)) e := by
        apply ProveDog.DecisionTheory.L1MDE.Raise.raiseD_eq_of_max hE he
        · intro e' he' hne'
          rcases hcls e' he' hne' with ⟨q, hq, -⟩ | ⟨m', hm', h⟩
          · cases hq
          · have hmm : m' = m := (Option.some.inj hm').symm
            rw [hmm] at h
            rcases h with h | h
            · exact Nat.le_of_eq (congrArg (fun z => (join e z).length) h)
            · exact ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between' hem h
        · exact ⟨m, hmE, hnem, rfl⟩
      rw [hr]
      show ProveDog.DecisionTheory.L1MDE.Raise.clamp δ (left (join e m)) e =
        truncate (max δ ((join e m).length + 1)) e
      rw [hl, ProveDog.DecisionTheory.L1MDE.Raise.clamp_truncate (δ := δ) (K := (join e m).length + 1) (t := e)
        (by omega)]
  | some q =>
    obtain ⟨hqE, hqe⟩ := hp q rfl
    have hneq : q ≠ e := fun h => by
      rw [h] at hqe
      exact leftRight_irrefl e hqe
    have hr' := (ProveDog.DecisionTheory.L1MDE.Raise.left_right_join hqe).2
    have hlt' := ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_right (strictLeft_not_nested hqe).2
    have hqa : (join e q).length = (join q e).length :=
      congrArg List.length (ProveDog.DecisionTheory.L1MDE.Raise.join_swap e q)
    have hbL : ∀ e', (e' = q ∨ IsStrictLeftOf e' q) → (join e e').length ≤ (join q e).length := by
      intro e' h
      rcases h with h | h
      · exact Nat.le_of_eq ((congrArg (fun z => (join e z).length) h).trans hqa)
      · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (ProveDog.DecisionTheory.L1MDE.Raise.join_swap e e')))
          (ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between h hqe)
    cases nx with
    | none =>
      have hr : raiseD δ E e = truncate (max δ ((join q e).length + 1)) e := by
        apply ProveDog.DecisionTheory.L1MDE.Raise.raiseD_eq_of_max hE he
        · intro e' he' hne'
          rcases hcls e' he' hne' with ⟨q', hq', h⟩ | ⟨m, hm, -⟩
          · have hqq : q' = q := (Option.some.inj hq').symm
            rw [hqq] at h
            exact hbL e' h
          · cases hm
        · exact ⟨q, hqE, hneq, hqa⟩
      rw [hr]
      show ProveDog.DecisionTheory.L1MDE.Raise.clamp δ (right (join q e)) e =
        truncate (max δ ((join q e).length + 1)) e
      rw [hr', ProveDog.DecisionTheory.L1MDE.Raise.clamp_truncate (δ := δ) (K := (join q e).length + 1) (t := e)
        (by omega)]
    | some m =>
      obtain ⟨hmE, hem⟩ := hn m rfl
      have hnem : m ≠ e := fun h => by
        rw [h] at hem
        exact leftRight_irrefl e hem
      have hl := (ProveDog.DecisionTheory.L1MDE.Raise.left_right_join hem).1
      have hlt := ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_left (strictLeft_not_nested hem).1
      have hr : raiseD δ E e = truncate (max δ (max (join q e).length (join e m).length + 1)) e := by
        apply ProveDog.DecisionTheory.L1MDE.Raise.raiseD_eq_of_max hE he
        · intro e' he' hne'
          rcases hcls e' he' hne' with ⟨q', hq', h⟩ | ⟨m', hm', h⟩
          · have hqq : q' = q := (Option.some.inj hq').symm
            rw [hqq] at h
            have h1 := hbL e' h
            omega
          · have hmm : m' = m := (Option.some.inj hm').symm
            rw [hmm] at h
            rcases h with h | h
            · have h1 : (join e e').length = (join e m).length := congrArg (fun z => (join e z).length) h
              omega
            · have h1 := ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between' hem h
              omega
        · rcases Nat.lt_or_ge (join e m).length (join q e).length with h | h
          · exact ⟨q, hqE, hneq, by omega⟩
          · exact ⟨m, hmE, hnem, by omega⟩
      rw [hr]
      show ProveDog.DecisionTheory.L1MDE.Raise.clamp δ
          (ProveDog.DecisionTheory.L1MDE.Raise.deeper (right (join q e)) (left (join e m))) e =
        truncate (max δ (max (join q e).length (join e m).length + 1)) e
      rw [hr', hl, ProveDog.DecisionTheory.L1MDE.Raise.deeper_truncate (K := (join q e).length + 1)
          (L := (join e m).length + 1) (t := e) (by omega) (by omega),
        ProveDog.DecisionTheory.L1MDE.Raise.clamp_truncate (δ := δ)
          (K := max ((join q e).length + 1) ((join e m).length + 1)) (t := e) (by omega)]
      all_goals
        first
        | (congr 1
           omega
           done)
        | (rw [show max ((join q e).length + 1) ((join e m).length + 1) =
              max (join q e).length (join e m).length + 1 by omega])

/-- **The delayed raising is the raising**, along a strictly left-right sorted stream: from any position (left
neighbour `p`, current `e`, the rest `post`), `delayRaise` returns `raiseD δ E` of each subtree in order. -/
theorem delayRaise_eq (δ : ℕ) {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e') :
    ∀ (post : List Label) (p : Option Label) (e : Label), e ∈ E → (∀ y ∈ post, y ∈ E) →
      (e :: post).Pairwise IsStrictLeftOf → (∀ q, p = some q → q ∈ E ∧ IsStrictLeftOf q e) →
      (∀ e' ∈ E, e' = e ∨ e' ∈ post ∨ ∃ q, p = some q ∧ (e' = q ∨ IsStrictLeftOf e' q)) →
      delayRaise δ p e post = (e :: post).map (raiseD δ E)
  | [], p, e, he, _, _, hp, hcls => by
    have h := raiseNb_eq_raiseD δ hE he p none hp (fun m hm => by cases hm) (fun e' he' hne => by
      rcases hcls e' he' with h | h | h
      · exact absurd h hne
      · cases h
      · exact Or.inl h)
    first
    | (simp only [delayRaise, List.map_cons, List.map_nil, h]; done)
    | (show [raiseNb δ p e none] = [raiseD δ E e]
       rw [h])
  | m :: post, p, e, he, hpost, hsort, hp, hcls => by
    have hs := stream_pairwise_cons_aux hsort
    have hem : IsStrictLeftOf e m := hs.1 m (stream_mem_head_aux _ _)
    have hmE : m ∈ E := hpost m (stream_mem_head_aux _ _)
    have hs' := stream_pairwise_cons_aux hs.2
    have h := raiseNb_eq_raiseD δ hE he p (some m) hp
      (fun m' hm' => by
        have hmm : m' = m := (Option.some.inj hm').symm
        rw [hmm]
        exact ⟨hmE, hem⟩)
      (fun e' he' hne => by
        rcases hcls e' he' with h | h | h
        · exact absurd h hne
        · rcases stream_mem_cons_aux h with h | h
          · exact Or.inr ⟨m, rfl, Or.inl h⟩
          · exact Or.inr ⟨m, rfl, Or.inr (hs'.1 e' h)⟩
        · exact Or.inl h)
    have ih := delayRaise_eq δ hE post (some e) m hmE (fun y hy => hpost y (stream_mem_tail_aux _ hy)) hs.2
      (fun q hq => by
        have hqe : q = e := (Option.some.inj hq).symm
        rw [hqe]
        exact ⟨he, hem⟩)
      (fun e' he' => by
        rcases hcls e' he' with h | h | ⟨q, hq, h⟩
        · exact Or.inr (Or.inr ⟨e, rfl, Or.inl h⟩)
        · rcases stream_mem_cons_aux h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have hqe := (hp q hq).2
          refine Or.inr (Or.inr ⟨e, rfl, Or.inr ?_⟩)
          rcases h with h | h
          · rw [h]
            exact hqe
          · exact leftRight_trans h hqe)
    first
    | (simp only [delayRaise, List.map_cons, h, ih]; done)
    | (show raiseNb δ p e (some m) :: delayRaise δ (some e) m post = raiseD δ E e :: (m :: post).map (raiseD δ E)
       rw [h, ih])

/-- **The delayed raising of a sorted emitted stream is `raiseD` over the emitted set.** -/
theorem raiseStream_eq (δ : ℕ) : ∀ (L : List Label), L.Pairwise IsStrictLeftOf →
    raiseStream δ L = L.map (raiseD δ {x | x ∈ L})
  | [], _ => by
    first
    | (simp only [raiseStream, List.map_nil]; done)
    | rfl
  | e :: post, hL => by
    have hE : ∀ a ∈ {x | x ∈ e :: post}, ∀ b ∈ {x | x ∈ e :: post}, a ≠ b → ¬ AncOrSelf a b := by
      intro a ha b hb hne
      rcases pairwise_or_of_mem (e :: post) hL a b ha hb hne with h | h
      · exact (strictLeft_not_nested h).1
      · exact (strictLeft_not_nested h).2
    have hgoal : delayRaise δ none e post = (e :: post).map (raiseD δ {x | x ∈ e :: post}) :=
      delayRaise_eq δ hE post none e (show e ∈ e :: post from stream_mem_head_aux _ _)
        (fun y hy => show y ∈ e :: post from stream_mem_tail_aux _ hy) hL (fun q hq => by cases hq)
        (fun e' he' => by
          have he'' : e' ∈ e :: post := he'
          rcases stream_mem_cons_aux he'' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
    first
    | (simp only [raiseStream]
       exact hgoal)
    | exact hgoal

/-- **Lem-Merge (iii), the emission and the raising.** Let the atoms `x0 :: rest` arrive in strictly left-right order,
each record carrying its count (`κ y = #(y)`), and let the atoms cover the stored labels (so Dfn-Walk's `#_W` is `#`
on every node the walk reads). Then the streaming walk emits exactly what `W(δ)` emits on the materialised list
(`walkD`), and its output, raised one subtree late from the neighbours' joins, is `W(δ)`'s raised output. -/
theorem lem_merge_iii (δ cap : ℕ) {κ : Label → ℕ} {c : CountMap} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    streamWalk δ cap κ none x0 (κ x0) rest = walkD δ cap c none x0 rest ∧
      streamOutput δ cap κ x0 rest = (walkD δ cap c none x0 rest).map (raiseD δ (emittedD δ cap c x0 rest)) := by
  have hpw := stream_pairwise_cons_aux hsort
  have hinv : StreamInv δ cap κ c none x0 (κ x0) rest :=
    { count_w := hκ x0 (stream_mem_head_aux _ _)
      count_rest := fun y hy => hκ y (stream_mem_tail_aux _ hy)
      w_ok := Or.inr hpw.1
      rest_right := fun y hy => Or.inr (hpw.1 y hy)
      rest_sorted := hpw.2
      last := fun e0 he0 => by cases he0
      cover := fun l hl => by
        obtain ⟨y, hy, hyl⟩ := hcov l hl
        rcases stream_mem_cons_aux hy with h | h
        · rw [h] at hyl
          exact Or.inl hyl
        · exact Or.inr (Or.inl ⟨y, h, hyl⟩) }
  obtain ⟨h1, h2⟩ := stream_eq_walkD δ cap κ c rest none x0 (κ x0) hinv
  have h2' : (walkD δ cap c none x0 rest).Pairwise IsStrictLeftOf := h2
  refine ⟨h1, ?_⟩
  first
  | (unfold streamOutput emittedD
     rw [h1]
     exact raiseStream_eq δ _ h2')
  | (show raiseStream δ (streamWalk δ cap κ none x0 (κ x0) rest) =
       (walkD δ cap c none x0 rest).map (raiseD δ {o | o ∈ walkD δ cap c none x0 rest})
     rw [h1]
     exact raiseStream_eq δ _ h2')

/-! ### The buffer -/

/-- The records held never exceed `max(cap, 1)`, from any state whose count is at least `1` and whose read-ahead is
within bounds, when every count is at least `1`. -/
theorem streamBuf_le (δ cap : ℕ) (κ : Label → ℕ) : ∀ (rest : List Label) (e : Option Label) (w : Label) (n a : ℕ),
    (∀ y ∈ rest, 1 ≤ κ y) → 1 ≤ n → a + 1 ≤ max cap 1 → streamBuf δ cap κ e w n a rest ≤ max cap 1
  | [], e, w, n, a, _, _, _ => by
    first
    | (simp only [streamBuf] <;> omega)
    | exact Nat.zero_le _
  | x :: rest, e, w, n, a, hκ, hn, ha => by
    have hx1 := hκ x (stream_mem_head_aux _ _)
    have hκ' : ∀ y ∈ rest, 1 ≤ κ y := fun y hy => hκ y (stream_mem_tail_aux _ hy)
    have hr := lookReads_le κ cap (join w x) (n + κ x) rest hκ'
    by_cases hxw : AncOrSelf w x
    · have ih := streamBuf_le δ cap κ rest e w n (a - 1) hκ' hn (by omega)
      first
      | (simp only [streamBuf, if_pos hxw] <;> omega)
      | (rw [stream_streamBuf_cons, if_pos hxw] <;> omega)
    · by_cases hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false
      · by_cases hend : lookEnds κ cap (join w x) (n + κ x) rest = true
        · have hs1 := le_runSum κ (join w x) (n + κ x) rest
          have ih := streamBuf_le δ cap κ rest e (join w x) (runSum κ (join w x) (n + κ x) rest)
            (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) hκ' (by omega) (by omega)
          first
          | (simp only [streamBuf, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
          | (rw [stream_streamBuf_cons, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
        · have ih := streamBuf_le δ cap κ rest (some w) x (κ x)
            (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) hκ' hx1 (by omega)
          first
          | (simp only [streamBuf, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
          | (rw [stream_streamBuf_cons, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
      · have ih := streamBuf_le δ cap κ rest (some w) x (κ x) (a - 1) hκ' hx1 (by omega)
        first
        | (simp only [streamBuf, if_neg hxw, if_neg hdo] <;> omega)
        | (rw [stream_streamBuf_cons, if_neg hxw, if_neg hdo] <;> omega)

/-- **Lem-Merge (iii), the buffer.** With every count at least `1`, the streaming walk never holds more than
`max(cap, 1) <= cap + 1` records, whatever the number of atoms. -/
theorem lem_merge_iii_buffer (δ cap : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamBuf δ cap κ none x0 (κ x0) 0 rest ≤ max cap 1 ∧ streamBuf δ cap κ none x0 (κ x0) 0 rest ≤ cap + 1 := by
  have h := streamBuf_le δ cap κ rest none x0 (κ x0) 0 (fun y hy => hκ y (stream_mem_tail_aux _ hy))
    (hκ x0 (stream_mem_head_aux _ _)) (by omega)
  exact ⟨h, by omega⟩

/-! ### The additions: Prop-OpCost (iv) -/

/-- If `w` is not at or above `y`, then `joinSlack w y = y.length - (join w y).length`. -/
theorem joinSlack_of_not {w y : Label} (h : ¬ AncOrSelf w y) : joinSlack w y = y.length - (join w y).length := by
  first
  | (simp only [joinSlack, if_neg h] <;> omega)
  | (show y.length - (join w y).length - (if AncOrSelf w y then 1 else 0) = y.length - (join w y).length
     rw [if_neg h] <;> omega)

/-- If `w` is at or above `y`, then `joinSlack w y = y.length - w.length - 1`. -/
theorem joinSlack_of_anc {w y : Label} (h : AncOrSelf w y) : joinSlack w y = y.length - w.length - 1 := by
  first
  | (simp only [joinSlack, if_pos h, join_eq_of_ancOrSelf h] <;> omega)
  | (show y.length - (join w y).length - (if AncOrSelf w y then 1 else 0) = y.length - w.length - 1
     rw [if_pos h, join_eq_of_ancOrSelf h])

/-- If `w ≺ x`, then `1 ≤ joinSlack w x`. -/
theorem slack_pos {w x : Label} (hwx : IsStrictLeftOf w x) : 1 ≤ joinSlack w x := by
  have hlt := ProveDog.DecisionTheory.L1MDE.Raise.join_length_lt_right (strictLeft_not_nested hwx).2
  rw [joinSlack_of_not (strictLeft_not_nested hwx).1]
  omega

/-- For `w ≺ x ≺ y`, `w` is not at or above `y`. -/
theorem not_anc_of_right {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y) :
    ¬ AncOrSelf w y :=
  fun h => leftRight_asymm hxy (ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hwx h (ancOrSelf_refl x))

/-- For `w ≺ x ≺ y` with `y` below `A = w ∧ x`: `w ∧ y = A`. -/
theorem join_eq_of_between {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y)
    (hAy : AncOrSelf (join w x) y) : join w y = join w x := by
  have h1 : AncOrSelf (join w x) (join w y) := join_greatest (join_ancOrSelf_left w x) hAy
  have hjx : AncOrSelf (join w y) x :=
    ancOrSelf_between hwx hxy (join_ancOrSelf_left w y) (join_ancOrSelf_right w y)
  have h2 : AncOrSelf (join w y) (join w x) := join_greatest (join_ancOrSelf_left w y) hjx
  exact eq_of_ancOrSelf_of_length_le h2 h1.1

/-- For `w ≺ x ≺ y` with `y` below `A = w ∧ x`: `x ∧ y` lies strictly below `A` (`x` lies in `A`'s right subtree, and
in the left subtree of `x ∧ y`). -/
theorem join_length_lt_of_between {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y)
    (hAy : AncOrSelf (join w x) y) : (join w x).length < (join x y).length := by
  have hA : AncOrSelf (join w x) (join x y) := join_greatest (join_ancOrSelf_right w x) hAy
  rcases Nat.lt_or_ge (join w x).length (join x y).length with hlt | hle
  · exact hlt
  · exfalso
    have he : join w x = join x y := eq_of_ancOrSelf_of_length_le hA hle
    have hr := (ProveDog.DecisionTheory.L1MDE.Raise.left_right_join hwx).2
    have hl := (ProveDog.DecisionTheory.L1MDE.Raise.left_right_join hxy).1
    rw [← he] at hl
    have hlr : right (join w x) = left (join w x) := hr.trans hl.symm
    have h1 : (true :: join w x : Label) = false :: join w x := hlr
    first
    | exact absurd (List.cons.inj h1).1 (by decide)
    | cases h1

/-- For `y` not below `A = w ∧ x`: `A ∧ y = w ∧ y`. -/
theorem join_join_of_not {w x y : Label} (hAy : ¬ AncOrSelf (join w x) y) : join (join w x) y = join w y := by
  have h1 : AncOrSelf (join (join w x) y) (join w y) :=
    join_greatest (ancOrSelf_trans (join_ancOrSelf_left (join w x) y) (join_ancOrSelf_left w x))
      (join_ancOrSelf_right (join w x) y)
  have h2 : AncOrSelf (join w y) (join w x) := by
    rcases ancOrSelf_comparable (join_ancOrSelf_left w y) (join_ancOrSelf_left w x) with h | h
    · exact h
    · exact absurd (ancOrSelf_trans h (join_ancOrSelf_right w y)) hAy
  have h3 : AncOrSelf (join w y) (join (join w x) y) := join_greatest h2 (join_ancOrSelf_right w y)
  exact eq_of_ancOrSelf_of_length_le h1 h3.1

/-- A node containing `x` and a record `y` right of `x` is strictly shallower than `y`. -/
theorem length_lt_of_below {x y A : Label} (hxy : IsStrictLeftOf x y) (hAx : AncOrSelf A x)
    (hAy : AncOrSelf A y) : A.length < y.length := by
  rcases Nat.lt_or_ge A.length y.length with hlt | hle
  · exact hlt
  · exfalso
    have he : A = y := eq_of_ancOrSelf_of_length_le hAy hle
    rw [he] at hAx
    exact (strictLeft_not_nested hxy).2 hAx

/-- **A refusal at `x` pays for its look-ahead**: moving the current subtree from `w` to `x` lowers the slack of each
record the look-ahead adds by at least one and of no record raises it. -/
theorem slack_refuse (κ : Label → ℕ) (cap : ℕ) {w x : Label} (hwx : IsStrictLeftOf w x) :
    ∀ (ys : List Label) (s : ℕ), (∀ y ∈ ys, IsStrictLeftOf x y) →
      (ys.map (joinSlack x)).sum + lookAdds κ cap (join w x) s ys ≤ (ys.map (joinSlack w)).sum
  | [], s, _ => by
    first
    | (simp only [List.map_nil, List.sum_nil, lookAdds] <;> omega)
    | exact Nat.le_refl _
  | y :: ys, s, hxy => by
    have hxy1 := hxy y (stream_mem_head_aux _ _)
    have hxy' : ∀ z ∈ ys, IsStrictLeftOf x z := fun z hz => hxy z (stream_mem_tail_aux _ hz)
    have hw := joinSlack_of_not (not_anc_of_right hwx hxy1)
    have hx := joinSlack_of_not (strictLeft_not_nested hxy1).1
    have hle := ProveDog.DecisionTheory.L1MDE.Raise.join_length_le_of_between hwx hxy1
    have hjy := (join_ancOrSelf_right x y).1
    have ih1 := slack_refuse κ cap hwx ys (s + κ y) hxy'
    have ih0 := slack_refuse κ cap hwx ys s hxy'
    by_cases hs : s ≤ cap
    · by_cases hA : AncOrSelf (join w x) y
      · have hjl : (join w y).length = (join w x).length := by rw [join_eq_of_between hwx hxy1 hA]
        have hlt := join_length_lt_of_between hwx hxy1 hA
        first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_pos hs, if_pos hA] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons, if_pos hs,
             if_pos hA] <;> omega)
      · first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_pos hs, if_neg hA] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons, if_pos hs,
             if_neg hA] <;> omega)
    · first
      | (simp only [List.map_cons, List.sum_cons, lookAdds, if_neg hs] <;> omega)
      | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons,
           if_neg hs] <;> omega)

/-- **An extension to `A = w ∧ x` pays for its look-ahead**: each record below `A` the look-ahead adds loses exactly
one unit of slack (it now lies below the current subtree), and no other record's slack changes. -/
theorem slack_extend (κ : Label → ℕ) (cap : ℕ) {w x : Label} (hwx : IsStrictLeftOf w x) :
    ∀ (ys : List Label) (s : ℕ), (∀ y ∈ ys, IsStrictLeftOf x y) →
      (ys.map (joinSlack (join w x))).sum + lookAdds κ cap (join w x) s ys ≤ (ys.map (joinSlack w)).sum
  | [], s, _ => by
    first
    | (simp only [List.map_nil, List.sum_nil, lookAdds] <;> omega)
    | exact Nat.le_refl _
  | y :: ys, s, hxy => by
    have hxy1 := hxy y (stream_mem_head_aux _ _)
    have hxy' : ∀ z ∈ ys, IsStrictLeftOf x z := fun z hz => hxy z (stream_mem_tail_aux _ hz)
    have hw := joinSlack_of_not (not_anc_of_right hwx hxy1)
    have ih1 := slack_extend κ cap hwx ys (s + κ y) hxy'
    have ih0 := slack_extend κ cap hwx ys s hxy'
    by_cases hA : AncOrSelf (join w x) y
    · have hA' := joinSlack_of_anc hA
      have hjl : (join w y).length = (join w x).length := by rw [join_eq_of_between hwx hxy1 hA]
      have hlt := length_lt_of_below hxy1 (join_ancOrSelf_right w x) hA
      by_cases hs : s ≤ cap
      · first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_pos hs, if_pos hA] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons, if_pos hs,
             if_pos hA] <;> omega)
      · first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_neg hs] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons,
             if_neg hs] <;> omega)
    · have hA' := joinSlack_of_not hA
      have hjj : (join (join w x) y).length = (join w y).length := by rw [join_join_of_not hA]
      by_cases hs : s ≤ cap
      · first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_pos hs, if_neg hA] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons, if_pos hs,
             if_neg hA] <;> omega)
      · first
        | (simp only [List.map_cons, List.sum_cons, lookAdds, if_neg hs] <;> omega)
        | (rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, stream_lookAdds_cons,
             if_neg hs] <;> omega)

/-- The potential starts at most `|rest| D`: a slack is at most the record's depth. -/
theorem sum_slack_le (w : Label) {D : ℕ} : ∀ (ys : List Label), (∀ y ∈ ys, y.length ≤ D) →
    (ys.map (joinSlack w)).sum ≤ ys.length * D
  | [], _ => by
    first
    | (simp; done)
    | exact Nat.zero_le _
  | y :: ys, h => by
    have h1 : joinSlack w y ≤ y.length := by
      first
      | (unfold joinSlack
         exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      | exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
      | (show y.length - (join w y).length - (if AncOrSelf w y then 1 else 0) ≤ y.length
         omega)
    have h2 := h y (stream_mem_head_aux _ _)
    have ih := sum_slack_le w ys (fun z hz => h z (stream_mem_tail_aux _ hz))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The additions are paid by the potential**: from a state whose remaining records lie below or right of the
current subtree, in strictly left-right order, the streaming walk makes at most `Σ_y joinSlack t y` additions (any
counts). -/
theorem streamAdds_le_slack (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y) → rest.Pairwise IsStrictLeftOf →
        streamAdds δ cap κ e w n rest ≤ (rest.map (joinSlack w)).sum
  | [], e, w, n, _, _ => by
    first
    | (simp only [streamAdds, List.map_nil, List.sum_nil] <;> omega)
    | exact Nat.zero_le _
  | x :: rest, e, w, n, hright, hsort => by
    have hrest := stream_pairwise_cons_aux hsort
    have hright' : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y :=
      fun y hy => hright y (stream_mem_tail_aux _ hy)
    have hsum : ((x :: rest).map (joinSlack w)).sum = joinSlack w x + (rest.map (joinSlack w)).sum := by
      first
      | (simp only [List.map_cons, List.sum_cons]; done)
      | rfl
    rw [hsum]
    by_cases hxw : AncOrSelf w x
    · have ih := streamAdds_le_slack δ cap κ rest e w n hright' hrest.2
      first
      | (simp only [streamAdds, if_pos hxw] <;> omega)
      | (rw [stream_streamAdds_cons, if_pos hxw] <;> omega)
    · have hwx : IsStrictLeftOf w x := by
        rcases hright x (stream_mem_head_aux _ _) with h | h
        · exact absurd h hxw
        · exact h
      have hx1 := slack_pos hwx
      have hR := slack_refuse κ cap hwx rest (n + κ x) hrest.1
      have hE := slack_extend κ cap hwx rest (n + κ x) hrest.1
      have ihR := streamAdds_le_slack δ cap κ rest (some w) x (κ x) (fun y hy => Or.inr (hrest.1 y hy)) hrest.2
      have hrightA : ∀ y ∈ rest, AncOrSelf (join w x) y ∨ IsStrictLeftOf (join w x) y := by
        intro y hy
        by_cases hAy : AncOrSelf (join w x) y
        · exact Or.inl hAy
        · exact Or.inr (strictLeft_of_ext_right (join_ancOrSelf_right w x) (hrest.1 y hy) hAy)
      have ihE := streamAdds_le_slack δ cap κ rest e (join w x) (runSum κ (join w x) (n + κ x) rest) hrightA
        hrest.2
      by_cases hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false
      · by_cases hend : lookEnds κ cap (join w x) (n + κ x) rest = true
        · first
          | (simp only [streamAdds, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
          | (rw [stream_streamAdds_cons, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
        · first
          | (simp only [streamAdds, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
          | (rw [stream_streamAdds_cons, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
      · first
        | (simp only [streamAdds, if_neg hxw, if_neg hdo] <;> omega)
        | (rw [stream_streamAdds_cons, if_neg hxw, if_neg hdo] <;> omega)

/-- **The additions, by depth** (Prop-OpCost (iv)): over `ν = |rest| + 1` atoms in strictly left-right order, each of
depth at most `D`, the streaming walk makes at most `(ν - 1) D` additions, whatever the counts. -/
theorem streamAdds_le_depth (δ cap D : ℕ) (κ : Label → ℕ) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ rest, y.length ≤ D) :
    streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * D := by
  have hpw := stream_pairwise_cons_aux hsort
  exact Nat.le_trans
    (streamAdds_le_slack δ cap κ rest none x0 (κ x0) (fun y hy => Or.inr (hpw.1 y hy)) hpw.2)
    (sum_slack_le x0 rest hD)

/-- **The additions, by the count limit** (Prop-OpCost (iv)): with every count at least `1`, each look-ahead makes at
most `cap + 1` additions, so the walk makes at most `|rest| (cap + 1)`. -/
theorem streamAdds_le_cap (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (∀ y ∈ rest, 1 ≤ κ y) → streamAdds δ cap κ e w n rest ≤ rest.length * (cap + 1)
  | [], e, w, n, _ => by
    first
    | (simp only [streamAdds] <;> omega)
    | exact Nat.zero_le _
  | x :: rest, e, w, n, hκ => by
    have hx1 := hκ x (stream_mem_head_aux _ _)
    have hκ' : ∀ y ∈ rest, 1 ≤ κ y := fun y hy => hκ y (stream_mem_tail_aux _ hy)
    have hla := lookAdds_le κ cap (join w x) (n + κ x) rest hκ'
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases hxw : AncOrSelf w x
    · have ih := streamAdds_le_cap δ cap κ rest e w n hκ'
      first
      | (simp only [streamAdds, if_pos hxw] <;> omega)
      | (rw [stream_streamAdds_cons, if_pos hxw] <;> omega)
    · by_cases hdo : δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false
      · by_cases hend : lookEnds κ cap (join w x) (n + κ x) rest = true
        · have ih := streamAdds_le_cap δ cap κ rest e (join w x) (runSum κ (join w x) (n + κ x) rest) hκ'
          first
          | (simp only [streamAdds, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
          | (rw [stream_streamAdds_cons, if_neg hxw, if_pos hdo, if_pos hend] <;> omega)
        · have ih := streamAdds_le_cap δ cap κ rest (some w) x (κ x) hκ'
          first
          | (simp only [streamAdds, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
          | (rw [stream_streamAdds_cons, if_neg hxw, if_pos hdo, if_neg hend] <;> omega)
      · have ih := streamAdds_le_cap δ cap κ rest (some w) x (κ x) hκ'
        first
        | (simp only [streamAdds, if_neg hxw, if_neg hdo] <;> omega)
        | (rw [stream_streamAdds_cons, if_neg hxw, if_neg hdo] <;> omega)

/-- **Prop-OpCost (iv), the additions.** On `ν` atoms in strictly left-right order, of depth at most `D`, with counts
at least `1`, the streaming walk of Lem-Merge (iii) makes at most `(ν - 1) D` and at most `(ν - 1)(cap + 1)`
additions, hence at most `ν min(D, cap + 1)`. -/
theorem prop_opCost_iv (δ cap D : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ x0 :: rest, y.length ≤ D)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * D ∧
      streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * (cap + 1) ∧
      streamAdds δ cap κ none x0 (κ x0) rest ≤ (x0 :: rest).length * min D (cap + 1) := by
  have h1 := streamAdds_le_depth δ cap D κ x0 rest hsort (fun y hy => hD y (stream_mem_tail_aux _ hy))
  have h2 := streamAdds_le_cap δ cap κ rest none x0 (κ x0) (fun y hy => hκ y (stream_mem_tail_aux _ hy))
  have h3 : streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * min D (cap + 1) := by
    rcases Nat.lt_or_ge D (cap + 1) with h | h
    · have hmin : min D (cap + 1) = D := by omega
      rw [hmin]
      exact h1
    · have hmin : min D (cap + 1) = cap + 1 := by omega
      rw [hmin]
      exact h2
  have hlen : rest.length ≤ (x0 :: rest).length := by
    first
    | (rw [List.length_cons] <;> omega)
    | (have e1 : (x0 :: rest).length = rest.length + 1 := rfl
       omega)
  have h4 : rest.length * min D (cap + 1) ≤ (x0 :: rest).length * min D (cap + 1) := by
    first
    | exact Nat.mul_le_mul_right _ hlen
    | exact Nat.mul_le_mul hlen (Nat.le_refl _)
  exact ⟨h1, h2, Nat.le_trans h3 h4⟩

/-- **Lem-Merge (iii) and Prop-OpCost (iv) on a partition.** A partition's stored labels (its count map at depth `D`),
listed in left-right order, each record carrying its count: the streaming walk emits and raises exactly what `W(δ)`
emits and raises, never holds more than `cap + 1` records, and makes at most `ν min(D, cap + 1)` additions. -/
theorem lem_merge_iii_partition {D : ℕ} (δ cap : ℕ) {c : CountMap} (hc : AtDepth D c) (x0 : Label)
    (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ c.support ↔ l ∈ x0 :: rest) :
    streamWalk δ cap c none x0 (c x0) rest = walkD δ cap c none x0 rest ∧
      streamOutput δ cap c x0 rest = (walkD δ cap c none x0 rest).map (raiseD δ (emittedD δ cap c x0 rest)) ∧
      streamBuf δ cap c none x0 (c x0) 0 rest ≤ cap + 1 ∧
      streamAdds δ cap c none x0 (c x0) rest ≤ (x0 :: rest).length * min D (cap + 1) := by
  have hκ : ∀ y ∈ x0 :: rest, c y = mass c y := fun y hy =>
    (ProveDog.RegularPaving.ThresholdPaving.mass_eq_apply_of_depth hc (hc y ((hlist y).2 hy))).symm
  have hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l :=
    fun l hl => ⟨l, (hlist l).1 hl, ancOrSelf_refl l⟩
  have hpos : ∀ y ∈ x0 :: rest, 1 ≤ c y := by
    intro y hy
    have h := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ((hlist y).2 hy))
    omega
  have hD : ∀ y ∈ x0 :: rest, y.length ≤ D := fun y hy => Nat.le_of_eq (hc y ((hlist y).2 hy))
  obtain ⟨h1, h2⟩ := lem_merge_iii δ cap x0 rest hsort hκ hcov
  exact ⟨h1, h2, (lem_merge_iii_buffer δ cap x0 rest hpos).2, (prop_opCost_iv δ cap D x0 rest hsort hD hpos).2.2⟩

end ProveDog.DecisionTheory.L1MDE.Stream

#print axioms ProveDog.DecisionTheory.L1MDE.Stream.listSum_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.listSum_eq_single
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.listSum_finsupp_sum
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.mass_eq_sum_cover
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.runSum_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.le_runSum
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lookEnds_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lookReads_le
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lookAdds_le
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lookReads_le_lookAdds
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lookReads_zero_counts
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.mem_runOf
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.runOf_pairwise
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.mem_runOf_of_below
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.runSum_eq_mass
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.pairwise_emit
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.stream_eq_walkD
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.raiseD_alone
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.raiseNb_eq_raiseD
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.delayRaise_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.raiseStream_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lem_merge_iii
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.streamBuf_le
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lem_merge_iii_buffer
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.joinSlack_of_not
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.joinSlack_of_anc
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.slack_pos
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.not_anc_of_right
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.join_eq_of_between
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.join_length_lt_of_between
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.join_join_of_not
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.length_lt_of_below
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.slack_refuse
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.slack_extend
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.sum_slack_le
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.streamAdds_le_slack
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.streamAdds_le_depth
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.streamAdds_le_cap
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.prop_opCost_iv
#print axioms ProveDog.DecisionTheory.L1MDE.Stream.lem_merge_iii_partition
