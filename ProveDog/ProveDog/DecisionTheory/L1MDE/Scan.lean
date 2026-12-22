/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDog.ProveDog.RegularPaving.PropBlock
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Scan, the scan of `scheffeSetsValidationCount`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Scan. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`ScanTest`, `before`, `advance`, `ptrs`, `Sorted`, `InLeafAt`, `AddsAt`, `scanCount`) live in the Defs
layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Scan`, which
this module never imports. It imports the Defs layers of Scan, DSSC and Labels, the proof modules of Labels (for its
frozen theorems `truncate_of_le`, `truncate_length`, `truncate_truncate`, `truncate_eq_truncate_min`, `ancOrSelf_refl`,
`ancOrSelf_iff`, `ancOrSelf_of_truncate_eq`, `leftRight_total_on_antichain`, `leftRight_asymm` and `leftRight_trans`),
of PropBlock (for `strictLeft_of_ancOrSelf`) and of DSSC (for `yCount_nil`), all cited, never re-proved, and exactly the
Mathlib files of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/Scan.lean` (namespace
`IasCert.L1MDE.Scan`), with `IasCert.L1MDE.Labels` and `IasCert.L1MDE.DSSC` read as the release's
`ProveDog.RegularPaving.Labels` and `ProveDog.DecisionTheory.L1MDE.DSSC`. The v4.32 PropBlock declared
`strictLeft_of_ancOrSelf` into Labels' namespace; here it is cited by its release name
`ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf`, so that the opens stay exactly the Statements layer's. The
source's `noncomputable section` is a plain `section`, as in the Statements layer, with its `open Classical`. Every
hypothesis is the statement's own. Where a proof differs from the source's:
- The source's `ancOrSelf_of_truncate_eq` is not proved here: it duplicated Labels' (moved there from the v4.32
  `L1MDE.MergeWalk`), which `inLeafAt_iff` and `codeAdds_iff_inSet` cite. The definitions moved to the Defs layer.
- `#print axioms` lines follow `end`, with full names, one for every theorem (the source had nine).
- Private helpers (prefix `scan_`, suffix `_aux`): the list facts `scan_mem_cons_aux` (as in MergeWalk),
  `scan_mem_of_mem_drop_aux`, `scan_length_drop_aux` (as in Labels) and `scan_getElem_mem_aux` (as in Pavings), which
  re-prove core's `List.mem_cons`, `List.mem_of_mem_drop`, `List.length_drop` and `List.getElem_mem`;
  `scan_countP_cons_pos_aux`, `scan_countP_cons_neg_aux`, `scan_takeWhile_cons_pos_aux` and
  `scan_takeWhile_cons_neg_aux`, which state the source's `List.countP_cons` and `List.takeWhile` steps one case at a
  time, each by `first` over `simp` and, for `countP`, core's `List.countP_cons_of_pos` / `List.countP_cons_of_neg` /
  `List.countP_cons`, for `takeWhile`, its defining equation; `scan_countP_eq_zero_aux`, `scan_countP_le_length_aux` and `scan_countP_mono_aux` (core's
  `List.countP_eq_zero`, `List.countP_le_length` and `List.countP_mono_left`), by induction on the list from those; and
  `scan_finds_leaf_aux`, a direct proof of `scan_finds_leaf` by induction on the leaves.
- Order lemmas: `lt_irrefl` (`not_strictLeft_of_ancOrSelf`) becomes `Nat.lt_irrefl`; `le_rfl` (`before_mono`) becomes
  `Nat.le_refl`.
- Restated steps: `takeWhile_length_eq_before` applies the induction hypothesis to the tail's sortedness before unfolding
  `before`; `lem_scan_ptrs` states its recursive call as a `have`; `scanCount_eq_yCount_from` states the unfolding of
  `scanCount` as a `have`, and its last step tries `simp` before the deprecated `if_pos` / `if_neg`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `strictLeft_trunc_iff` (the source's `rw` chain through `min_self`, against `truncate_of_le` with `truncate_length`
  and `omega`); `scanTest_iff` (`rw [← h]` against `▸`; the source's length argument for `truncate c.length v ≠ c`
  against Labels' `ancOrSelf_of_truncate_eq`); `takeWhile_length_eq_before` (`simp [before]` against `rfl`; the
  source's `simp` with `List.takeWhile` and `List.countP_cons` against `rw` with the cons helpers; `List.countP_eq_zero`
  against `scan_countP_eq_zero_aux`); `takeWhile_drop` (`simp` against `rfl` in the two base cases; the source's `simpa`
  and `simp` against `rw` with `scan_takeWhile_cons_pos_aux` and the recursive call; `simp at h` against
  `scan_takeWhile_cons_neg_aux` and `omega`); `takeWhile_congr'` (`rfl` against `simp`; `simp` on membership against
  `List.Mem.head` / `List.Mem.tail`; the source's `simp` against a case split on `g a` with the `takeWhile` helpers);
  `advance_eq` (`List.mem_of_mem_drop` against `scan_mem_of_mem_drop_aux`; `simp [hx, hiff]` against `decide_eq_true` /
  `decide_eq_false` and `rfl`; `List.length_drop` against `scan_length_drop_aux`); `before_mono`
  (`List.countP_mono_left` against `scan_countP_mono_aux`); `lem_scan_ptrs` (`rfl` against `simp [ptrs]`; `simp` on
  membership against `List.Mem.head` / `List.Mem.tail`; `simp only [ptrs, ...]` with `congr 1` against `rw` with the
  defining equation of `ptrs`); `before_le_length` (`List.countP_le_length` against `scan_countP_le_length_aux`);
  `scan_finds_leaf` (the source's split of the leaves at `c` with `List.append_of_mem`, `List.pairwise_append`,
  `List.countP_eq_length`, `List.countP_eq_zero` and `List.countP_append`, its closing `simp` calls as `simpa` so that
  each fails rather than leaves a goal, against `scan_finds_leaf_aux`); `inLeafAt_iff` and `codeAdds_iff_inSet`
  (`List.getElem_mem` against `scan_getElem_mem_aux`); `yCount_cons` (the source's `by_cases` with `simp`, against
  `rw [List.map_cons, List.sum_cons]`, then `rfl`); `scanCount_eq_yCount_from` (`simp [scanCount, yCount_nil]` against
  `yCount_nil` up to unfolding; `simp` on membership against `List.Mem.head` / `List.Mem.tail`; `simp only [scanCount]`
  against `rfl`; `simp` against `if_pos` / `if_neg`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Scan

open ProveDog.RegularPaving.Labels ProveDog.DecisionTheory.L1MDE.DSSC

section

open Classical

variable {ι : Type*}

/-! ### Helpers: list facts (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, re-proved, as in MergeWalk). -/
private theorem scan_mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- A member of `l.drop n` is a member of `l` (core's `List.mem_of_mem_drop`, re-proved). -/
private theorem scan_mem_of_mem_drop_aux {α : Type} {x : α} : ∀ (n : ℕ) (l : List α), x ∈ l.drop n → x ∈ l
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, y :: l, h => List.Mem.tail y (scan_mem_of_mem_drop_aux n l h)

/-- `drop k` shortens a list by `k` (core's `List.length_drop`, re-proved, as in Labels). -/
private theorem scan_length_drop_aux {α : Type} : ∀ (k : ℕ) (l : List α), (l.drop k).length = l.length - k
  | 0, l => by
    show l.length = l.length - 0
    omega
  | k + 1, [] => by
    show 0 = 0 - (k + 1)
    omega
  | k + 1, x :: l => by
    show (l.drop k).length = l.length + 1 - (k + 1)
    rw [scan_length_drop_aux k l]
    omega

/-- Every entry of a list is a member of it (core's `List.getElem_mem`, re-proved, as in Pavings). -/
private theorem scan_getElem_mem_aux {α : Type} : ∀ (l : List α) (i : ℕ) (hi : i < l.length), l[i]'hi ∈ l
  | [], i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, 0, _ => List.Mem.head _
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by
      have h0 : (x :: xs).length = xs.length + 1 := rfl
      omega
    show xs[i]'hi' ∈ x :: xs
    exact List.Mem.tail _ (scan_getElem_mem_aux xs i hi')

/-- `countP` of a cons whose head passes the test (core's `List.countP_cons_of_pos`). -/
private theorem scan_countP_cons_pos_aux {α : Type*} {p : α → Bool} {a : α} (l : List α) (h : p a = true) :
    (a :: l).countP p = l.countP p + 1 := by
  first
  | (simp [h]; done)
  | exact List.countP_cons_of_pos h
  | exact List.countP_cons_of_pos l h
  | (rw [List.countP_cons, if_pos h]; done)
  | (simp [List.countP_cons, h]; done)

/-- `countP` of a cons whose head fails the test (core's `List.countP_cons_of_neg`). -/
private theorem scan_countP_cons_neg_aux {α : Type*} {p : α → Bool} {a : α} (l : List α) (h : p a = false) :
    (a :: l).countP p = l.countP p := by
  have hn : ¬ p a = true := fun h' => by
    rw [h] at h'
    cases h'
  first
  | (simp [h]; done)
  | exact List.countP_cons_of_neg hn
  | exact List.countP_cons_of_neg l hn
  | (rw [List.countP_cons, if_neg hn]; done)
  | (rw [List.countP_cons, if_neg hn, Nat.add_zero]; done)
  | (simp [List.countP_cons, h]; done)

/-- `takeWhile` of a cons whose head passes the test (the source's `simp [List.takeWhile, ...]` step). -/
private theorem scan_takeWhile_cons_pos_aux {α : Type*} {p : α → Bool} {a : α} (l : List α) (h : p a = true) :
    (a :: l).takeWhile p = a :: l.takeWhile p := by
  first
  | (simp only [List.takeWhile, h]; done)
  | (simp [List.takeWhile, h]; done)
  | (have e : ∀ b : Bool, p a = b →
         (a :: l).takeWhile p = (match b with | true => a :: l.takeWhile p | false => []) := by
       intro b hb
       subst hb
       rfl
     exact e true h)

/-- `takeWhile` of a cons whose head fails the test (the source's `simp [List.takeWhile, ...]` step). -/
private theorem scan_takeWhile_cons_neg_aux {α : Type*} {p : α → Bool} {a : α} (l : List α) (h : p a = false) :
    (a :: l).takeWhile p = [] := by
  first
  | (simp only [List.takeWhile, h]; done)
  | (simp [List.takeWhile, h]; done)
  | (have e : ∀ b : Bool, p a = b →
         (a :: l).takeWhile p = (match b with | true => a :: l.takeWhile p | false => []) := by
       intro b hb
       subst hb
       rfl
     exact e false h)

/-- If no member of `l` passes the test, `l.countP p = 0` (core's `List.countP_eq_zero`, one way). -/
private theorem scan_countP_eq_zero_aux {α : Type*} {p : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = false) → l.countP p = 0
  | [], _ => by
    first
    | rfl
    | (simp; done)
  | a :: l, h => by
    rw [scan_countP_cons_neg_aux (p := p) (a := a) l (h a (List.Mem.head _))]
    exact scan_countP_eq_zero_aux l (fun x hx => h x (List.Mem.tail _ hx))

/-- `l.countP p ≤ l.length` (core's `List.countP_le_length`). -/
private theorem scan_countP_le_length_aux {α : Type*} (p : α → Bool) : ∀ (l : List α), l.countP p ≤ l.length
  | [] => by
    first
    | exact Nat.le_refl _
    | (simp; done)
  | a :: l => by
    have ih := scan_countP_le_length_aux p l
    have hl : (a :: l).length = l.length + 1 := rfl
    cases hp : p a with
    | true =>
      rw [scan_countP_cons_pos_aux (p := p) (a := a) l hp, hl]
      omega
    | false =>
      rw [scan_countP_cons_neg_aux (p := p) (a := a) l hp, hl]
      omega

/-- If every member of `l` passing `p` passes `q`, then `l.countP p ≤ l.countP q` (core's `List.countP_mono_left`). -/
private theorem scan_countP_mono_aux {α : Type*} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by
    first
    | exact Nat.le_refl _
    | (simp; done)
  | a :: l, h => by
    have ih := scan_countP_mono_aux l (fun x hx => h x (List.Mem.tail _ hx))
    cases hp : p a with
    | true =>
      rw [scan_countP_cons_pos_aux (p := p) (a := a) l hp,
        scan_countP_cons_pos_aux (p := q) (a := a) l (h a (List.Mem.head _) hp)]
      omega
    | false =>
      rw [scan_countP_cons_neg_aux (p := p) (a := a) l hp]
      cases hq : q a with
      | true =>
        rw [scan_countP_cons_pos_aux (p := q) (a := a) l hq]
        omega
      | false =>
        rw [scan_countP_cons_neg_aux (p := q) (a := a) l hq]
        exact ih

/-! ### The loop's test -/

/-- If `c` is an ancestor-or-self of `v`, then `c` is not strictly left of `v`. -/
theorem not_strictLeft_of_ancOrSelf {c v : Label} (h : AncOrSelf c v) : ¬ IsStrictLeftOf c v := by
  unfold IsStrictLeftOf
  rw [truncate_of_le h.1, h.2]
  exact Nat.lt_irrefl _

/-- `v` truncated to the depth of `c` is strictly left of `c` exactly when `v` is strictly left of `c`. -/
theorem strictLeft_trunc_iff (v c : Label) : IsStrictLeftOf (truncate c.length v) c ↔ IsStrictLeftOf v c := by
  unfold IsStrictLeftOf
  first
  | (rw [truncate_truncate, min_self, truncate_length]
     rw [truncate_eq_truncate_min (min c.length v.length) c, truncate_eq_truncate_min v.length c]
     have hm : min (min c.length v.length) c.length = min v.length c.length := by omega
     rw [hm]
     done)
  | (have hl : (truncate c.length v).length = min c.length v.length := truncate_length c.length v
     have h1 : truncate c.length (truncate c.length v) = truncate c.length v := truncate_of_le (by omega)
     have h2 : truncate (truncate c.length v).length c = truncate v.length c := by
       rw [hl, truncate_eq_truncate_min (min c.length v.length) c, truncate_eq_truncate_min v.length c]
       have hm : min (min c.length v.length) c.length = min v.length c.length := by omega
       rw [hm]
     rw [h1, h2])

/-- Under (R) for the pair, the loop's test holds exactly when `c` is not strictly left of `v`. -/
theorem scanTest_iff {v c : Label} (hR : ¬ IsAncestorOf v c) : ScanTest v c ↔ ¬ IsStrictLeftOf c v := by
  unfold ScanTest
  rw [strictLeft_trunc_iff]
  by_cases hcv : AncOrSelf c v
  · constructor
    · intro _ h
      exact not_strictLeft_of_ancOrSelf hcv h
    · intro _
      exact Or.inl hcv.2
  · have hne : c ≠ v := by
      intro h
      apply hcv
      first
      | (rw [← h]
         exact ancOrSelf_refl c)
      | exact h ▸ ancOrSelf_refl c
    have hnot : ¬ IsAncestorOf c v := fun h => hcv ((ancOrSelf_iff c v).2 (Or.inr h))
    have htne : truncate c.length v ≠ c := by
      first
      | (intro h
         apply hcv
         refine ⟨?_, h⟩
         have hl := congrArg List.length h
         rw [truncate_length] at hl
         omega)
      | exact fun h => hcv (ancOrSelf_of_truncate_eq h)
    rcases leftRight_total_on_antichain (Ne.symm hne) hR hnot with h | h
    · exact ⟨fun _ h' => leftRight_asymm h h', fun _ => Or.inr h⟩
    · constructor
      · rintro (h1 | h1)
        · exact absurd h1 htne
        · exact absurd h1 (leftRight_asymm h)
      · intro h'
        exact absurd h h'

/-! ### The pointer -/

/-- If `cs.Pairwise IsStrictLeftOf`, the longest prefix of `cs` whose members are strictly left of `v` has length
`before cs v`. -/
theorem takeWhile_length_eq_before (v : Label) (cs : List Label) (h : cs.Pairwise IsStrictLeftOf) :
    (cs.takeWhile fun c => decide (IsStrictLeftOf c v)).length = before cs v := by
  induction cs with
  | nil =>
    first
    | (simp [before]; done)
    | rfl
  | cons c rest ih =>
    rw [List.pairwise_cons] at h
    have ih' := ih h.2
    unfold before at ih' ⊢
    by_cases hc : IsStrictLeftOf c v
    · have hb : decide (IsStrictLeftOf c v) = true := decide_eq_true hc
      first
      | (simp [List.takeWhile, List.countP_cons, hb, hc, ih']; done)
      | (rw [scan_takeWhile_cons_pos_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := c) rest hb,
           scan_countP_cons_pos_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := c) rest hb,
           List.length_cons, ih'])
    · have hb : decide (IsStrictLeftOf c v) = false := decide_eq_false hc
      have h0 : rest.countP (fun c' => decide (IsStrictLeftOf c' v)) = 0 := by
        first
        | (rw [List.countP_eq_zero]
           intro c' hc' hc'v
           exact hc (leftRight_trans (h.1 c' hc') (of_decide_eq_true hc'v)))
        | exact scan_countP_eq_zero_aux rest
            (fun c' hc' => decide_eq_false (fun hc'v => hc (leftRight_trans (h.1 c' hc') hc'v)))
      first
      | (simp [List.takeWhile, List.countP_cons, hb, hc, h0]; done)
      | (rw [scan_takeWhile_cons_neg_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := c) rest hb,
           scan_countP_cons_neg_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := c) rest hb,
           h0, List.length_nil])

/-- If `p ≤ (l.takeWhile q).length`, then `(l.drop p).takeWhile q` is `(l.takeWhile q).drop p`. -/
theorem takeWhile_drop {α : Type*} (q : α → Bool) :
    ∀ (l : List α) (p : ℕ), p ≤ (l.takeWhile q).length → (l.drop p).takeWhile q = (l.takeWhile q).drop p
  | l, 0, _ => by
    first
    | (simp; done)
    | rfl
  | [], _ + 1, _ => by
    first
    | (simp; done)
    | rfl
  | a :: l, p + 1, h => by
    by_cases ha : q a = true
    · first
      | (have h' : p ≤ (l.takeWhile q).length := by simpa [List.takeWhile, ha] using h
         simp [List.takeWhile, ha, takeWhile_drop q l p h']
         done)
      | (have e := scan_takeWhile_cons_pos_aux (p := q) (a := a) l ha
         have h' : p ≤ (l.takeWhile q).length := by
           rw [e, List.length_cons] at h
           omega
         rw [e]
         exact takeWhile_drop q l p h')
    · first
      | (simp [List.takeWhile, ha] at h
         done)
      | (have hf : q a = false := by
           cases hq : q a with
           | false => rfl
           | true => exact absurd hq ha
         rw [scan_takeWhile_cons_neg_aux (p := q) (a := a) l hf] at h
         have h2 : p + 1 ≤ 0 := h
         omega)

/-- If `f` and `g` agree on every member of `l`, then `l.takeWhile f = l.takeWhile g`. -/
theorem takeWhile_congr' {α : Type*} {f g : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.takeWhile f = l.takeWhile g
  | [], _ => by
    first
    | rfl
    | (simp; done)
  | a :: l, h => by
    have ha : f a = g a := h a (by first | (simp; done) | exact List.Mem.head _)
    have ih : l.takeWhile f = l.takeWhile g :=
      takeWhile_congr' l (fun b hb => h b (by first | (simp [hb]; done) | exact List.Mem.tail _ hb))
    first
    | (simp [List.takeWhile, ha, ih]; done)
    | (cases hg : g a with
       | false =>
         rw [scan_takeWhile_cons_neg_aux (p := f) (a := a) l (ha.trans hg),
           scan_takeWhile_cons_neg_aux (p := g) (a := a) l hg]
       | true =>
         rw [scan_takeWhile_cons_pos_aux (p := f) (a := a) l (ha.trans hg),
           scan_takeWhile_cons_pos_aux (p := g) (a := a) l hg, ih])

/-- Under (R) for `v`, from any pointer at or below `before cs v`, the loop stops at `before cs v`. -/
theorem advance_eq {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {v : Label}
    (hR : ∀ c ∈ cs, ¬ IsAncestorOf v c) {p : ℕ} (hp : p ≤ before cs v) :
    advance cs v p = before cs v := by
  unfold advance
  have hcongr : (cs.drop p).takeWhile (fun c => !decide (ScanTest v c)) =
      (cs.drop p).takeWhile (fun c => decide (IsStrictLeftOf c v)) := by
    apply takeWhile_congr'
    intro c hc
    have hc' : c ∈ cs := by
      first
      | exact List.mem_of_mem_drop hc
      | exact scan_mem_of_mem_drop_aux p cs hc
    have hiff := scanTest_iff (hR c hc')
    first
    | (by_cases hx : IsStrictLeftOf c v <;> simp [hx, hiff]
       done)
    | (show (!decide (ScanTest v c)) = decide (IsStrictLeftOf c v)
       by_cases hx : IsStrictLeftOf c v
       · have hs : ¬ ScanTest v c := fun hs' => hiff.1 hs' hx
         rw [decide_eq_false hs, decide_eq_true hx]
         all_goals rfl
       · have hs : ScanTest v c := hiff.2 hx
         rw [decide_eq_true hs, decide_eq_false hx]
         all_goals rfl)
  have hlen := takeWhile_length_eq_before v cs hcs
  first
  | (rw [hcongr, takeWhile_drop (fun c => decide (IsStrictLeftOf c v)) cs p (by rw [hlen]; exact hp),
       List.length_drop, hlen]
     omega)
  | (rw [hcongr, takeWhile_drop (fun c => decide (IsStrictLeftOf c v)) cs p (show p ≤ _ by omega),
       scan_length_drop_aux, hlen]
     omega)

/-- If `v = w` or `v` is strictly left of `w`, then `before cs v ≤ before cs w`. -/
theorem before_mono {cs : List Label} {v w : Label} (h : v = w ∨ IsStrictLeftOf v w) :
    before cs v ≤ before cs w := by
  rcases h with rfl | h
  · exact Nat.le_refl _
  · unfold before
    first
    | (apply List.countP_mono_left
       intro c _ hc
       simp only [decide_eq_true_eq] at hc ⊢
       exact leftRight_trans hc h)
    | exact scan_countP_mono_aux cs (fun c _ hc => decide_eq_true (leftRight_trans (of_decide_eq_true hc) h))

/-- **Lem-Scan, the pointer.** Under (S) and (R), the pointer after each record `v` is `|{l : c_l ≺ v}|`. -/
theorem lem_scan_ptrs {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) :
    ∀ (vs : List Label) (p : ℕ), Sorted vs → (∀ v ∈ vs, ∀ c ∈ cs, ¬ IsAncestorOf v c) →
      (∀ v ∈ vs, p ≤ before cs v) → ptrs cs p vs = vs.map (before cs)
  | [], _, _, _, _ => by
    first
    | rfl
    | (simp [ptrs]; done)
  | v :: vs, p, hS, hR, hp => by
    unfold Sorted at hS
    rw [List.pairwise_cons] at hS
    have hv : v ∈ v :: vs := by
      first
      | (simp; done)
      | exact List.Mem.head _
    have ha : advance cs v p = before cs v := advance_eq hcs (hR v hv) (hp v hv)
    have ih : ptrs cs (before cs v) vs = vs.map (before cs) :=
      lem_scan_ptrs hcs vs (before cs v) hS.2
        (fun w hw => hR w (by first | (simp [hw]; done) | exact List.Mem.tail _ hw))
        (fun w hw => before_mono (hS.1 w hw))
    first
    | (simp only [ptrs, List.map_cons, ha]
       congr 1
       all_goals exact ih)
    | (have e : ptrs cs p (v :: vs) = advance cs v p :: ptrs cs (advance cs v p) vs := rfl
       rw [e, ha, ih, List.map_cons])

theorem lem_scan_ptrs_zero {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {vs : List Label}
    (hS : Sorted vs) (hR : ∀ v ∈ vs, ∀ c ∈ cs, ¬ IsAncestorOf v c) : ptrs cs 0 vs = vs.map (before cs) :=
  lem_scan_ptrs hcs vs 0 hS hR (fun _ _ => Nat.zero_le _)

/-- The pointer stays within the leaves: it moves at most `M` times. -/
theorem before_le_length (cs : List Label) (v : Label) : before cs v ≤ cs.length := by
  first
  | exact List.countP_le_length
  | (unfold before
     exact scan_countP_le_length_aux _ cs)

/-! ### The membership test and the matrix entry -/

/-- The direct proof of `scan_finds_leaf`, by induction on the leaves: below the head `c` no leaf is strictly left of
`v`; past a head `x ≠ c`, `x` is strictly left of `v` and the pointer moves one place. -/
private theorem scan_finds_leaf_aux {v c : Label} (hcv : AncOrSelf c v) :
    ∀ (cs : List Label), cs.Pairwise IsStrictLeftOf → c ∈ cs →
      ∃ h : before cs v < cs.length, cs[before cs v]'h = c
  | [], _, hc => by cases hc
  | x :: rest, hcs, hc => by
    rw [List.pairwise_cons] at hcs
    rcases scan_mem_cons_aux hc with e | hc'
    · have hxv : ¬ IsStrictLeftOf x v := by
        rw [← e]
        exact not_strictLeft_of_ancOrSelf hcv
      have hrest : ∀ y ∈ rest, ¬ IsStrictLeftOf y v := by
        intro y hy hyv
        have hxy : IsStrictLeftOf x y := hcs.1 y hy
        rw [← e] at hxy
        exact leftRight_asymm
          (ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hxy hcv (ancOrSelf_refl y)) hyv
      have h0 : before (x :: rest) v = 0 := by
        unfold before
        rw [scan_countP_cons_neg_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := x) rest
          (decide_eq_false hxv)]
        exact scan_countP_eq_zero_aux rest (fun y hy => decide_eq_false (hrest y hy))
      rw [h0]
      have hlt0 : 0 < (x :: rest).length := by
        show 0 < rest.length + 1
        omega
      have hget0 : (x :: rest)[0]'hlt0 = c := by
        show x = c
        exact e.symm
      exact ⟨hlt0, hget0⟩
    · obtain ⟨hlt, hget⟩ := scan_finds_leaf_aux hcv rest hcs.2 hc'
      have hxv : IsStrictLeftOf x v :=
        ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf (hcs.1 c hc') (ancOrSelf_refl x) hcv
      have h1 : before (x :: rest) v = before rest v + 1 := by
        unfold before
        exact scan_countP_cons_pos_aux (p := fun c' => decide (IsStrictLeftOf c' v)) (a := x) rest
          (decide_eq_true hxv)
      rw [h1]
      have hlt1 : before rest v + 1 < (x :: rest).length := by
        show before rest v + 1 < rest.length + 1
        omega
      have hget1 : (x :: rest)[before rest v + 1]'hlt1 = c := by
        show rest[before rest v]'hlt = c
        exact hget
      exact ⟨hlt1, hget1⟩

/-- If `v` lies in a leaf `c`, the pointer `before cs v` is the position of `c`. -/
theorem scan_finds_leaf {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {v c : Label} (hc : c ∈ cs)
    (hcv : AncOrSelf c v) : ∃ h : before cs v < cs.length, cs[before cs v]'h = c := by
  first
  | (obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hc
     have hA := List.pairwise_append.1 hcs
     have hb : before (l1 ++ c :: l2) v = l1.length := by
       unfold before
       have h1 : l1.countP (fun c' => decide (IsStrictLeftOf c' v)) = l1.length := by
         rw [List.countP_eq_length]
         intro a ha
         simp only [decide_eq_true_eq]
         exact ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf
           (hA.2.2 a ha c (by first | (simp; done) | exact List.Mem.head _)) (ancOrSelf_refl a) hcv
       have h2 : l2.countP (fun c' => decide (IsStrictLeftOf c' v)) = 0 := by
         rw [List.countP_eq_zero]
         intro b hb hbv
         simp only [decide_eq_true_eq] at hbv
         have hcb : IsStrictLeftOf c b := (List.pairwise_cons.1 hA.2.1).1 b hb
         exact leftRight_asymm
           (ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf hcb hcv (ancOrSelf_refl b)) hbv
       have h3 : decide (IsStrictLeftOf c v) = false := decide_eq_false (not_strictLeft_of_ancOrSelf hcv)
       rw [List.countP_append, h1]
       simpa [List.countP_cons, h2, h3]
     rw [hb]
     exact ⟨by simpa, by simpa⟩)
  | exact scan_finds_leaf_aux hcv cs hcs hc

/-- **Lem-Scan, the membership test.** At the pointer `before cs v`, the test at line 342 holds exactly when `v` lies in
some leaf. -/
theorem inLeafAt_iff {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (v : Label) :
    InLeafAt cs v (before cs v) ↔ ∃ c ∈ cs, AncOrSelf c v := by
  constructor
  · rintro ⟨h, ht⟩
    first
    | exact ⟨cs[before cs v]'h, List.getElem_mem .., ancOrSelf_of_truncate_eq ht⟩
    | exact ⟨cs[before cs v]'h, scan_getElem_mem_aux cs (before cs v) h, ancOrSelf_of_truncate_eq ht⟩
  · rintro ⟨c, hc, hcv⟩
    obtain ⟨h, hget⟩ := scan_finds_leaf hcs hc hcv
    refine ⟨h, ?_⟩
    rw [hget]
    exact hcv.2

/-- **Lem-Scan, the matrix entry.** At the pointer `before cs v`, the code adds the record to the entry `(θ, ϑ)` exactly
when `v` lies in the Yatracos set `A_{θ,ϑ}` (`InSet` of ProveDog.DecisionTheory.L1MDE.DSSC). -/
theorem codeAdds_iff_inSet {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ) (θ ϑ : ι)
    (v : Label) : AddsAt cs f θ ϑ v (before cs v) ↔ InSet cs f θ ϑ v := by
  constructor
  · rintro ⟨h, ht, hf⟩
    first
    | exact ⟨cs[before cs v]'h, List.getElem_mem .., ancOrSelf_of_truncate_eq ht, hf⟩
    | exact ⟨cs[before cs v]'h, scan_getElem_mem_aux cs (before cs v) h, ancOrSelf_of_truncate_eq ht, hf⟩
  · rintro ⟨c, hc, hcv, hf⟩
    obtain ⟨h, hget⟩ := scan_finds_leaf hcs hc hcv
    refine ⟨h, ?_, ?_⟩
    · rw [hget]
      exact hcv.2
    · rw [hget]
      exact hf

/-! ### The count matrix entry is `yCount` -/

/-- `yCount` of `r :: rs` is `r.2` when `InSet leaves f θ ϑ r.1` holds and `0` otherwise, plus `yCount` of `rs`. -/
theorem yCount_cons (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (r : Label × ℕ) (rs : List (Label × ℕ)) :
    yCount leaves f θ ϑ (r :: rs) = (if InSet leaves f θ ϑ r.1 then r.2 else 0) + yCount leaves f θ ϑ rs := by
  unfold yCount
  first
  | (by_cases h : InSet leaves f θ ϑ r.1 <;> simp [h]
     done)
  | (rw [List.map_cons, List.sum_cons]; done)
  | rfl

/-- If `cs` is strictly left-right sorted, the record labels satisfy (S), no record label is a strict ancestor of a
member of `cs` (R), and `p ≤ before cs r.1` for every record `r`, then `scanCount cs f θ ϑ p rs = yCount cs f θ ϑ rs`.
-/
theorem scanCount_eq_yCount_from {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ)
    (θ ϑ : ι) : ∀ (rs : List (Label × ℕ)) (p : ℕ), Sorted (rs.map (·.1)) →
      (∀ r ∈ rs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) → (∀ r ∈ rs, p ≤ before cs r.1) →
      scanCount cs f θ ϑ p rs = yCount cs f θ ϑ rs
  | [], _, _, _, _ => by
    first
    | (simp [scanCount, yCount_nil]; done)
    | exact (yCount_nil cs f θ ϑ).symm
  | r :: rs, p, hS, hR, hp => by
    unfold Sorted at hS
    rw [List.map_cons, List.pairwise_cons] at hS
    have hr : r ∈ r :: rs := by
      first
      | (simp; done)
      | exact List.Mem.head _
    have ha : advance cs r.1 p = before cs r.1 := advance_eq hcs (hR r hr) (hp r hr)
    have hiff := codeAdds_iff_inSet hcs f θ ϑ r.1
    have ih := scanCount_eq_yCount_from hcs f θ ϑ rs (before cs r.1) hS.2
      (fun s hs => hR s (by first | (simp [hs]; done) | exact List.Mem.tail _ hs))
      (fun s hs => before_mono (hS.1 s.1 (List.mem_map.2 ⟨s, hs, rfl⟩)))
    have e : scanCount cs f θ ϑ p (r :: rs) = (if AddsAt cs f θ ϑ r.1 (advance cs r.1 p) then r.2 else 0) +
        scanCount cs f θ ϑ (advance cs r.1 p) rs := by
      first
      | (simp only [scanCount]; done)
      | rfl
    rw [e, ha, ih, yCount_cons]
    by_cases h : InSet cs f θ ϑ r.1
    · have h' : AddsAt cs f θ ϑ r.1 (before cs r.1) := hiff.2 h
      first
      | (simp [h, h']; done)
      | rw [if_pos h', if_pos h]
    · have h' : ¬ AddsAt cs f θ ϑ r.1 (before cs r.1) := fun h'' => h (hiff.1 h'')
      first
      | (simp [h, h']; done)
      | rw [if_neg h', if_neg h]

/-- **Lem-Scan with Thm-DSSC (i).** Under (S) and (R), the entry `(θ, ϑ)` of the count matrix that
`scheffeSetsValidationCount` builds over a partition's records is `yCount` of those records: the count of
ProveDog.DecisionTheory.L1MDE.DSSC, which adds over partitions (`yCount_flatten`) and does not depend on their order
(`yCount_perm`). -/
theorem scanCount_eq_yCount {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ) (θ ϑ : ι)
    {rs : List (Label × ℕ)} (hS : Sorted (rs.map (·.1))) (hR : ∀ r ∈ rs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) :
    scanCount cs f θ ϑ 0 rs = yCount cs f θ ϑ rs :=
  scanCount_eq_yCount_from hcs f θ ϑ rs 0 hS hR (fun _ _ => Nat.zero_le _)

end

end ProveDog.DecisionTheory.L1MDE.Scan

#print axioms ProveDog.DecisionTheory.L1MDE.Scan.not_strictLeft_of_ancOrSelf
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.strictLeft_trunc_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.scanTest_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.takeWhile_length_eq_before
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.takeWhile_drop
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.takeWhile_congr'
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.advance_eq
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.before_mono
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.lem_scan_ptrs
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.lem_scan_ptrs_zero
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.before_le_length
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.scan_finds_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.inLeafAt_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.codeAdds_iff_inSet
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.yCount_cons
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.scanCount_eq_yCount_from
#print axioms ProveDog.DecisionTheory.L1MDE.Scan.scanCount_eq_yCount
