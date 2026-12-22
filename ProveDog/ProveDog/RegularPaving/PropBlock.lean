/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Labels

/-!
# Prop-Block (iv), left-right order below the deepest common ancestor: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.PropBlock. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no
definition, so it has no Defs layer of its own. Each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.PropBlock`, which this
module never imports. It imports the Defs layer the Statements layer imports (Labels') and the proof module of Labels
(for its frozen theorems `strictLeft_iff_block`, `block_subset_of_ancOrSelf`, `lo_lt_hi`, `strictLeft_same_depth`,
`leftRight_asymm`, `suffix_iff_truncate`, `join_suffix_left`, `join_suffix_right`, `suffix_join`,
`ancOrSelf_iff_suffix`, `join_ancOrSelf_left`, `join_ancOrSelf_right`, `join_greatest` and
`eq_of_ancOrSelf_of_length_le`, cited, never re-proved). It imports no Mathlib file directly (its Mathlib comes with
Labels' proof module) and no tactic file: every tactic used is Lean core's.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/PropBlock.lean`,
which declared into Labels' namespace (`IasCert.L1MDE.Labels`); here the namespace is
`ProveDog.RegularPaving.PropBlock`, which opens `ProveDog.RegularPaving.Labels` (the release's `IasCert.L1MDE.Labels`).
The statements are unchanged, and every hypothesis is the statement's own. Where a proof differs from the source's:
- The source's `ancOrSelf_iff_suffix` is not proved here: it duplicated Labels' (moved there from the v4.32
  `L1MDE.MergeWalk`, the same statement up to binder names), which the proofs below cite.
- One private helper, `propblock_turn_aux` (a nonempty turn list `a :: t` has a last turn `b`, so
  `(b :: w) <:+ (a :: t) ++ w`), proved by recursion on `t` with `congrArg`, carries the direct proof of
  `exists_turn_below_join` (below).
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `left_strictLeft_right` (`rw` with `simp only [enc, bit]` and `omega`, against `(strictLeft_same_depth _).2` with a
  `show` of the unfolded `enc` and `omega`: the `simp only` may close the goal itself and leave `omega` none);
  `exists_turn_below_join` (the case split on `x.reverse` with `List.reverse_eq_nil_iff`, `List.reverse_cons`, `simpa`
  and `simp`, against a case split on `x` with `propblock_turn_aux`); `turns_differ` (`subst` with
  `List.IsSuffix.length_le` and `simp at hl`, against `rw [← hbc] at hc`, the length half of `AncOrSelf` and `omega`);
  `turn_unique` (`tb.symm.trans tc` against the same after `rw [List.length_cons]`; `List.cons.inj` against `cases e`);
  `strictLeft_iff_left_join`'s step `join v u = join u v` (`List.IsSuffix.eq_of_length` with `le_antisymm` and
  `List.IsSuffix.length_le`, against Labels' `join_greatest`, `join_ancOrSelf_left`, `join_ancOrSelf_right` and
  `eq_of_ancOrSelf_of_length_le`).
- `strictLeft_of_ancOrSelf` and the rest of `strictLeft_iff_left_join` are the source's, unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.PropBlock

open ProveDog.RegularPaving.Labels

/-! ### Helper (private to this proof module) -/

/-- A nonempty turn list `a :: t` (deepest turn first) has a last turn `b`, the turn right after `w`:
`b :: w` is a list suffix of `(a :: t) ++ w`. -/
private theorem propblock_turn_aux (w : Label) :
    ∀ (a : Bool) (t : Label), ∃ b : Bool, (b :: w) <:+ (a :: t) ++ w
  | a, [] => ⟨a, [], rfl⟩
  | a, c :: t => by
    obtain ⟨b, y, hy⟩ := propblock_turn_aux w c t
    exact ⟨b, a :: y, congrArg (List.cons a) hy⟩

/-! ### Left-right order below the deepest common ancestor -/

/-- Left-right order passes to descendants: if `A ≺ B`, every node at or below `A` is left of every node at or
below `B`. -/
theorem strictLeft_of_ancOrSelf {A B u v : Label} (hAB : IsStrictLeftOf A B) (hu : AncOrSelf A u)
    (hv : AncOrSelf B v) : IsStrictLeftOf u v := by
  obtain ⟨D, hD⟩ : ∃ D, D = A.length + B.length + u.length + v.length := ⟨_, rfl⟩
  have hA : A.length ≤ D := by omega
  have hB : B.length ≤ D := by omega
  have huD : u.length ≤ D := by omega
  have hvD : v.length ≤ D := by omega
  rw [strictLeft_iff_block hA hB] at hAB
  rw [strictLeft_iff_block huD hvD]
  have bu := block_subset_of_ancOrSelf huD hu
  have bv := block_subset_of_ancOrSelf hvD hv
  have lu := lo_lt_hi D u
  have lv := lo_lt_hi D v
  omega

/-- The left child of a node is left of its right child. -/
theorem left_strictLeft_right (w : Label) : IsStrictLeftOf (false :: w) (true :: w) := by
  first
  | (rw [strictLeft_same_depth (a := false :: w) (b := true :: w) rfl]
     simp only [enc, bit]
     omega)
  | (have hl : (false :: w).length = (true :: w).length := rfl
     refine (strictLeft_same_depth hl).2 ?_
     have h0 : Labels.bit false = 0 := rfl
     have h1 : Labels.bit true = 1 := rfl
     show 2 * enc w + Labels.bit false < 2 * enc w + Labels.bit true
     omega)

/-- Below the deepest common ancestor `w` of two disjoint nodes, each lies under one child of `w`: a node is at or
below `b :: w` for the turn `b` it takes right after `w`. -/
theorem exists_turn_below_join {u v : Label} (h : ¬ AncOrSelf u v) :
    ∃ b : Bool, (b :: join u v) <:+ u := by
  obtain ⟨x, hx⟩ := join_suffix_left u v
  have hv := join_suffix_right u v
  generalize join u v = w at hx hv ⊢
  subst hx
  first
  | (cases hr : x.reverse with
     | nil =>
       exfalso
       have hx0 : x = [] := List.reverse_eq_nil_iff.mp hr
       subst hx0
       apply h
       rw [ancOrSelf_iff_suffix]
       simpa using hv
     | cons b r =>
       have hxr : x = r.reverse ++ [b] := by
         rw [← List.reverse_reverse x, hr, List.reverse_cons]
       refine ⟨b, r.reverse, ?_⟩
       rw [hxr]
       simp)
  | (cases x with
     | nil =>
       exfalso
       exact h ((ancOrSelf_iff_suffix w v).2 hv)
     | cons a t => exact propblock_turn_aux w a t)

/-- Two disjoint nodes turn different ways right after their deepest common ancestor. -/
theorem turns_differ {u v : Label} {b c : Bool} (hb : (b :: join u v) <:+ u) (hc : (c :: join u v) <:+ v)
    (hbc : b = c) : False := by
  first
  | (subst hbc
     have hj := suffix_join hb hc
     have hl := hj.length_le
     simp at hl
     done)
  | (rw [← hbc] at hc
     have hA : AncOrSelf (b :: join u v) (join u v) := (ancOrSelf_iff_suffix _ _).2 (suffix_join hb hc)
     have hl : (b :: join u v).length ≤ (join u v).length := hA.1
     have e : (b :: join u v).length = (join u v).length + 1 := rfl
     omega)

/-- A node has one ancestor at each depth: two turns right after `w` that both lie above `u` are the same turn. -/
theorem turn_unique {u w : Label} {b c : Bool} (hb : (b :: w) <:+ u) (hc : (c :: w) <:+ u) : b = c := by
  have tb := (suffix_iff_truncate _ _).1 hb
  have tc := (suffix_iff_truncate _ _).1 hc
  have e : (b :: w : Label) = c :: w := by
    first
    | exact tb.symm.trans tc
    | (rw [List.length_cons] at tb tc
       exact tb.symm.trans tc)
  first
  | exact (List.cons.inj e).1
  | (cases e
     rfl)

/-- **Prop-Block (iv).** For disjoint nodes `u, v` (neither at or below the other), `u` is left of `v` exactly when
`u` lies in the left subtree of their deepest common ancestor `join u v`. -/
theorem strictLeft_iff_left_join {u v : Label} (huv : ¬ AncOrSelf u v) (hvu : ¬ AncOrSelf v u) :
    IsStrictLeftOf u v ↔ AncOrSelf (false :: join u v) u := by
  obtain ⟨b, hb⟩ := exists_turn_below_join huv
  obtain ⟨c, hc'⟩ := exists_turn_below_join hvu
  -- `join v u = join u v`: each is a common ancestor-or-self of both, hence of the other, of equal length
  have hjj : join v u = join u v := by
    first
    | (have h1 : join v u <:+ join u v := suffix_join (join_suffix_right v u) (join_suffix_left v u)
       have h2 : join u v <:+ join v u := suffix_join (join_suffix_right u v) (join_suffix_left u v)
       exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le))
    | (have h1 : AncOrSelf (join v u) (join u v) :=
         join_greatest (join_ancOrSelf_right v u) (join_ancOrSelf_left v u)
       obtain ⟨hl, _⟩ := join_greatest (join_ancOrSelf_right u v) (join_ancOrSelf_left u v)
       exact eq_of_ancOrSelf_of_length_le h1 hl)
  rw [hjj] at hc'
  have hne : b ≠ c := fun h => turns_differ hb hc' h
  rw [ancOrSelf_iff_suffix]
  constructor
  · intro hlt
    cases b with
    | false => exact hb
    | true =>
      exfalso
      have hc0 : c = false := by
        cases c with
        | false => rfl
        | true => exact absurd rfl hne
      subst hc0
      have hvu' : IsStrictLeftOf v u :=
        strictLeft_of_ancOrSelf (left_strictLeft_right (join u v))
          ((ancOrSelf_iff_suffix _ _).2 hc') ((ancOrSelf_iff_suffix _ _).2 hb)
      exact leftRight_asymm hlt hvu'
  · intro hleft
    have hb0 : b = false := turn_unique hb hleft
    subst hb0
    have hc1 : c = true := by
      cases c with
      | true => rfl
      | false => exact absurd rfl hne
    subst hc1
    exact strictLeft_of_ancOrSelf (left_strictLeft_right (join u v))
      ((ancOrSelf_iff_suffix _ _).2 hleft) ((ancOrSelf_iff_suffix _ _).2 hc')

end ProveDog.RegularPaving.PropBlock

#print axioms ProveDog.RegularPaving.PropBlock.strictLeft_of_ancOrSelf
#print axioms ProveDog.RegularPaving.PropBlock.left_strictLeft_right
#print axioms ProveDog.RegularPaving.PropBlock.exists_turn_below_join
#print axioms ProveDog.RegularPaving.PropBlock.turns_differ
#print axioms ProveDog.RegularPaving.PropBlock.turn_unique
#print axioms ProveDog.RegularPaving.PropBlock.strictLeft_iff_left_join
