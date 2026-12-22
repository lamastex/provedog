/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.SparseUnion
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The union of pavings, the sparse common refinement and its locality: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Union. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`Refines`, `Antichain`, `RunInternal`, `restrictTo`, `UpVal`, `OpVal`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Union`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Union`, which this module
never imports. It imports the Defs layers of Union, SparseUnion, ThresholdPaving and Labels, the proof modules of
SparseUnion, ThresholdPaving and Labels (for their frozen theorems `length_lt_of_below`, `parent_ancOrSelf`,
`ancOrSelf_parent_of_below`, `disj_or_nested`, `cl_sub`, `truncate_length_cons`, `ancOrSelf_child`, `exists_leafOf`,
`mem_leavesOf`, `card_leavesOf`, `ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `ancOrSelf_comparable`,
`eq_of_ancOrSelf_of_length_le` and `truncate_length`, cited, never re-proved), and the Mathlib files the Statements
layer imports. It imports no DecisionTheory module: the names the v4.32 source took from `L1MDE.MergeWalk`
(`ancOrSelf_trans`, `ancOrSelf_comparable`, `ancOrSelf_truncate`, the decidability of `AncOrSelf`) are Labels' now.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/Union.lean`
(namespace `ProveDog.L1MDE.Union`). The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.MergeWalk` and `IasCert.L1MDE.SparseUnion` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.SparseUnion`. The source's definitions `Refines`, `Antichain`, `RunInternal`, `restrictTo`,
`UpVal` and `OpVal` are the Defs layer's and are not repeated here. There is no private helper. Every hypothesis is
the statement's own. Where a proof differs from the source's:
- Tactics outside the imports are replaced: `by_contra` (`refines_iff`) by `by_cases` on the membership with
  `exfalso` in the negative case; `by_contra` with `push_neg` (`sparseUnion_ii_noGap`, `cl_merge`) by `by_cases` on the
  existential, the negative case giving the `IsMax` clause by hand (`fun n hn hb => hex ⟨n, hn, hb⟩`).
- Order lemmas: `lt_of_le_of_lt (Nat.zero_le _) _` (`gaps_eq_leaves`) becomes `omega` on `length_lt_of_below`;
  `le_trans` (`cl_below_unique`) becomes `Nat.le_trans`.
- Where the source left a `by omega` argument to be typed by unification, the argument is given its type:
  `show w.length ≤ a.length by omega` (`below_of_common`), `show (truncate δ c).length ≤ w'.length by omega` and its
  converse (`cl_below_unique`).
- A `rw [...]` followed by a closing `exact` (`below_of_common`) closes with `all_goals exact`, so a rewrite that
  already closes its goal does not fail.
- `below_parent` states the source's inline length argument of `parent_ancOrSelf` as a `have` (`hpos`) before the
  `refine`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `ne_nil_of_below` (`simp at h1` against `absurd` with `Nat.not_lt_zero`), `below_parent` (`absurd rfl hg` against
  `(hg rfl).elim`; `rw [List.length_cons]` with `omega`, twice, against a `show` / `have` of the unfolded length),
  `exists_below_deep` (the source's anonymous constructor against ThresholdPaving's `ancOrSelf_child false x`;
  `rw [List.length_cons]` with `omega` against a `show`), `exists_below_not_mem` (`Finset.le_sup (f := List.length)`
  against `Finset.le_sup` at a stated type), `ancClosed_empty` (`simp at hu` against `absurd` with
  `Finset.notMem_empty`), `refines_order` (`Finset.Subset.antisymm` against `Finset.ext`, its two inclusions first
  named `s₁`, `s₂`; `Finset.empty_subset` against a direct subset proof),
  `card_leaves_union_le` (`Finset.card_union_le` against `Finset.card_union_add_card_inter`), `mem_restrictTo`
  (`unfold` with `Finset.mem_filter` against a `show` of the filter), `union_monoid`'s last clause (`simp` first, the
  source's deprecated `rw [if_neg ...]` second, a `split` third).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Union

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.RegularPaving.SparseUnion

/-! ### Labels -/

/-- A label strictly below another is not the root. -/
theorem ne_nil_of_below {a g : Label} (h : Below a g) : g ≠ [] := by
  intro h0
  have h1 := length_lt_of_below h
  rw [h0] at h1
  first
  | (simp at h1; done)
  | exact absurd h1 (Nat.not_lt_zero _)

/-- A label other than the root lies strictly below its parent. -/
theorem below_parent {g : Label} (hg : g ≠ []) : Below (parent g) g := by
  cases g with
  | nil =>
    first
    | exact absurd rfl hg
    | exact (hg rfl).elim
  | cons x p =>
    have hpos : 0 < (x :: p).length := by
      first
      | (rw [List.length_cons]; omega)
      | (show 0 < p.length + 1; omega)
    refine ⟨parent_ancOrSelf hpos, fun h => ?_⟩
    change p = x :: p at h
    have e := congrArg List.length h
    first
    | (rw [List.length_cons] at e; omega)
    | (have e' : p.length = p.length + 1 := e
       omega)

/-- Below any label there are labels of every depth. -/
theorem exists_below_deep (g : Label) : ∀ m : ℕ, ∃ x, AncOrSelf g x ∧ m ≤ x.length
  | 0 => ⟨g, ancOrSelf_refl g, Nat.zero_le _⟩
  | m + 1 => by
      obtain ⟨x, hgx, hm⟩ := exists_below_deep g m
      have hx : AncOrSelf x (false :: x) := by
        first
        | exact ⟨by rw [List.length_cons]; omega, truncate_length_cons false x⟩
        | exact ancOrSelf_child false x
      refine ⟨false :: x, ancOrSelf_trans hgx hx, ?_⟩
      first
      | (rw [List.length_cons]; omega)
      | (show m + 1 ≤ x.length + 1; omega)

/-- Below any label there is a label outside a given finite set. -/
theorem exists_below_not_mem (I : Finset Label) (g : Label) : ∃ x, AncOrSelf g x ∧ x ∉ I := by
  obtain ⟨x, hgx, hm⟩ := exists_below_deep g (I.sup List.length + 1)
  refine ⟨x, hgx, fun hx => ?_⟩
  first
  | (have h := Finset.le_sup (f := List.length) hx
     omega)
  | (have h : x.length ≤ I.sup List.length := Finset.le_sup hx
     omega)

/-! ### Pavings: leaves and refinement -/

/-- The union of two ancestor-closed sets of internal nodes is ancestor-closed. -/
theorem ancClosed_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    AncClosed (· ∈ I₁ ∪ I₂) := by
  intro k u hu
  change u ∈ I₁ ∪ I₂ at hu
  show truncate k u ∈ I₁ ∪ I₂
  rcases Finset.mem_union.1 hu with h | h
  · exact Finset.mem_union.2 (Or.inl (h₁ k u h))
  · exact Finset.mem_union.2 (Or.inr (h₂ k u h))

/-- The root paving `s₀` has no internal node. -/
theorem ancClosed_empty : AncClosed (· ∈ (∅ : Finset Label)) := fun _ u hu => by
  first
  | (simp at hu; done)
  | exact absurd hu (Finset.notMem_empty u)

/-- Lem-Internal (vi): no node at or below a leaf is internal. -/
theorem not_mem_of_below_leaf {I : Finset Label} (hI : AncClosed (· ∈ I)) {l v : Label} (hl : l ∈ leavesOf I)
    (hlv : AncOrSelf l v) : v ∉ I := by
  intro hv
  have h := hI l.length v hv
  change truncate l.length v ∈ I at h
  rw [hlv.2] at h
  exact ((mem_leavesOf hI).1 hl).1 h

/-- Lem-Internal (i): a strict ancestor of a leaf is internal. -/
theorem mem_of_below_leaf {I : Finset Label} (hI : AncClosed (· ∈ I)) {u n : Label} (hn : n ∈ leavesOf I)
    (hb : Below u n) : u ∈ I := by
  have hup : AncOrSelf u (parent n) := ancOrSelf_parent_of_below hb
  rcases ((mem_leavesOf hI).1 hn).2 with h0 | hp
  · exact absurd h0 (ne_nil_of_below hb)
  · have h := hI u.length (parent n) hp
    change truncate u.length (parent n) ∈ I at h
    rwa [hup.2] at h

/-- The leaves of the union: split in neither paving, and the root or a child of a node split in one of them. -/
theorem mem_leavesOf_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) {l : Label} :
    l ∈ leavesOf (I₁ ∪ I₂) ↔ l ∉ I₁ ∧ l ∉ I₂ ∧ (l = [] ∨ parent l ∈ I₁ ∨ parent l ∈ I₂) := by
  rw [mem_leavesOf (ancClosed_union h₁ h₂)]
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨fun h => hn (Finset.mem_union.2 (Or.inl h)), fun h => hn (Finset.mem_union.2 (Or.inr h)), ?_⟩
    rcases hp with h0 | hp
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_union.1 hp)
  · rintro ⟨hn1, hn2, hp⟩
    refine ⟨fun h => (Finset.mem_union.1 h).elim hn1 hn2, ?_⟩
    rcases hp with h0 | hp
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_union.2 hp)

/-- Lem-Internal (v), in the form used: below an internal node `a`, and nested with any given label `g` at or below `a`,
there is a leaf strictly below `a`. -/
theorem exists_leaf_below {I : Finset Label} (hI : AncClosed (· ∈ I)) {a g : Label} (ha : a ∈ I)
    (hag : AncOrSelf a g) : ∃ l ∈ leavesOf I, Below a l ∧ (AncOrSelf g l ∨ AncOrSelf l g) := by
  obtain ⟨x, hgx, hxI⟩ := exists_below_not_mem I g
  obtain ⟨k, -, hk⟩ := exists_leafOf hI hxI
  have hlx : AncOrSelf (truncate k x) x := ancOrSelf_truncate k x
  have hlI : truncate k x ∉ I := hk.1
  refine ⟨truncate k x, (mem_leavesOf hI).2 hk, ?_, ancOrSelf_comparable hgx hlx⟩
  rcases ancOrSelf_comparable (ancOrSelf_trans hag hgx) hlx with h | h
  · refine ⟨h, fun he => hlI ?_⟩
    rw [← he]
    exact ha
  · exact absurd ha (not_mem_of_below_leaf hI ((mem_leavesOf hI).2 hk) h)

/-- A paving refines another exactly when its internal-node set contains the other's (the step "a paving refines
`s⁽ⁱ⁾` exactly when its internal-node set contains `I(s⁽ⁱ⁾)`" of Prop-Union's proof; Lem-Internal (vi)). -/
theorem refines_iff {I J : Finset Label} (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J)) :
    Refines J I ↔ I ⊆ J := by
  constructor
  · intro hR u hu
    by_cases huJ : u ∈ J
    · exact huJ
    · exfalso
      obtain ⟨k, -, hk⟩ := exists_leafOf hJ huJ
      obtain ⟨m, hm, hml⟩ := hR (truncate k u) ((mem_leavesOf hJ).2 hk)
      exact not_mem_of_below_leaf hI hm (ancOrSelf_trans hml (ancOrSelf_truncate k u)) hu
  · intro hIJ l hl
    have hlI : l ∉ I := fun h => ((mem_leavesOf hJ).1 hl).1 (hIJ h)
    obtain ⟨k, -, hk⟩ := exists_leafOf hI hlI
    exact ⟨truncate k l, (mem_leavesOf hI).2 hk, ancOrSelf_truncate k l⟩

/-! ### Prop-Union -/

/-- **Prop-Union.** For pavings with internal-node sets `I₁`, `I₂` of one fixed scheme, `I₁ ∪ I₂` is the internal-node
set of a paving `s`; `s` refines both, and every paving refining both refines `s`: `s` is the coarsest common
refinement. Every leaf of `s` is (as a cell) the intersection of a leaf of the first paving with a leaf of the second,
and every nonempty such intersection is a leaf of `s`. -/
theorem prop_union {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    AncClosed (· ∈ I₁ ∪ I₂) ∧ Refines (I₁ ∪ I₂) I₁ ∧ Refines (I₁ ∪ I₂) I₂ ∧
      (∀ J : Finset Label, AncClosed (· ∈ J) → Refines J I₁ → Refines J I₂ → Refines J (I₁ ∪ I₂)) ∧
      (∀ l ∈ leavesOf (I₁ ∪ I₂), ∃ l₁ ∈ leavesOf I₁, ∃ l₂ ∈ leavesOf I₂,
        ∀ x, AncOrSelf l x ↔ AncOrSelf l₁ x ∧ AncOrSelf l₂ x) ∧
      (∀ l₁ ∈ leavesOf I₁, ∀ l₂ ∈ leavesOf I₂, (∃ x, AncOrSelf l₁ x ∧ AncOrSelf l₂ x) →
        ∃ l ∈ leavesOf (I₁ ∪ I₂), ∀ x, AncOrSelf l x ↔ AncOrSelf l₁ x ∧ AncOrSelf l₂ x) := by
  have hU := ancClosed_union h₁ h₂
  refine ⟨hU, (refines_iff h₁ hU).2 (fun x hx => Finset.mem_union.2 (Or.inl hx)),
    (refines_iff h₂ hU).2 (fun x hx => Finset.mem_union.2 (Or.inr hx)), fun J hJ hJ₁ hJ₂ => ?_, ?_, ?_⟩
  · have s₁ := (refines_iff h₁ hJ).1 hJ₁
    have s₂ := (refines_iff h₂ hJ).1 hJ₂
    exact (refines_iff hU hJ).2 (fun x hx => (Finset.mem_union.1 hx).elim (fun h => s₁ h) (fun h => s₂ h))
  · -- a leaf of the union is a leaf of the paving that splits its parent, and lies in a leaf of the other
    intro l hl
    obtain ⟨hn1, hn2, hp⟩ := (mem_leavesOf_union h₁ h₂).1 hl
    rcases hp with h0 | hp1 | hp2
    · exact ⟨l, (mem_leavesOf h₁).2 ⟨hn1, Or.inl h0⟩, l, (mem_leavesOf h₂).2 ⟨hn2, Or.inl h0⟩,
        fun x => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
    · obtain ⟨k, -, hk⟩ := exists_leafOf h₂ hn2
      exact ⟨l, (mem_leavesOf h₁).2 ⟨hn1, Or.inr hp1⟩, truncate k l, (mem_leavesOf h₂).2 hk,
        fun x => ⟨fun h => ⟨h, ancOrSelf_trans (ancOrSelf_truncate k l) h⟩, fun h => h.1⟩⟩
    · obtain ⟨k, -, hk⟩ := exists_leafOf h₁ hn1
      exact ⟨truncate k l, (mem_leavesOf h₁).2 hk, l, (mem_leavesOf h₂).2 ⟨hn2, Or.inr hp2⟩,
        fun x => ⟨fun h => ⟨ancOrSelf_trans (ancOrSelf_truncate k l) h, h⟩, fun h => h.2⟩⟩
  · -- two leaves that meet are nested; the smaller is split in neither paving, and its parent is split in its own
    rintro l₁ hl₁ l₂ hl₂ ⟨x, hx₁, hx₂⟩
    have hL₁ := (mem_leavesOf h₁).1 hl₁
    have hL₂ := (mem_leavesOf h₂).1 hl₂
    rcases ancOrSelf_comparable hx₁ hx₂ with h | h
    · refine ⟨l₂, (mem_leavesOf_union h₁ h₂).2 ⟨not_mem_of_below_leaf h₁ hl₁ h, hL₂.1, ?_⟩,
        fun y => ⟨fun hy => ⟨ancOrSelf_trans h hy, hy⟩, fun hy => hy.2⟩⟩
      rcases hL₂.2 with h0 | hp
      · exact Or.inl h0
      · exact Or.inr (Or.inr hp)
    · refine ⟨l₁, (mem_leavesOf_union h₁ h₂).2 ⟨hL₁.1, not_mem_of_below_leaf h₂ hl₂ h, ?_⟩,
        fun y => ⟨fun hy => ⟨hy, ancOrSelf_trans h hy⟩, fun hy => hy.1⟩⟩
      rcases hL₁.2 with h0 | hp
      · exact Or.inl h0
      · exact Or.inr (Or.inl hp)

/-- **Prop-Union, the monoid.** Union of pavings is union of internal-node sets: associative, commutative and
idempotent, with identity `∅`, the internal-node set of the root paving `s₀`, whose one leaf is the root. -/
theorem union_monoid :
    (∀ I₁ I₂ I₃ : Finset Label, I₁ ∪ I₂ ∪ I₃ = I₁ ∪ (I₂ ∪ I₃)) ∧ (∀ I₁ I₂ : Finset Label, I₁ ∪ I₂ = I₂ ∪ I₁) ∧
      (∀ I : Finset Label, I ∪ I = I) ∧ (∀ I : Finset Label, ∅ ∪ I = I) ∧
      AncClosed (· ∈ (∅ : Finset Label)) ∧ leavesOf (∅ : Finset Label) = {[]} := by
  refine ⟨fun I₁ I₂ I₃ => ?_, fun I₁ I₂ => ?_, fun I => ?_, fun I => ?_, ancClosed_empty, ?_⟩
  · ext v
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union.2 (Or.inl h)
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl h)))
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inr h)))
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl h)))
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr h)))
        · exact Finset.mem_union.2 (Or.inr h)
  · ext v
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union.2 (Or.inr h)
      · exact Finset.mem_union.2 (Or.inl h)
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union.2 (Or.inr h)
      · exact Finset.mem_union.2 (Or.inl h)
  · ext v
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact h
      · exact h
    · intro h
      exact Finset.mem_union.2 (Or.inl h)
  · ext v
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact absurd h (Finset.notMem_empty v)
      · exact h
    · intro h
      exact Finset.mem_union.2 (Or.inr h)
  · unfold leavesOf
    first
    | (simp; done)
    | rw [if_neg (Finset.notMem_empty ([] : Label))]
    | (split
       · rename_i h
         exact absurd h (Finset.notMem_empty _)
       · rfl)

/-- **Prop-Union, the join-semilattice.** Refinement is reflexive and transitive, antisymmetric on pavings, and has the
root paving `s₀` as least element. With `prop_union` (union is the least common refinement), the pavings of a fixed
root form a join-semilattice under union with least element `s₀`. -/
theorem refines_order :
    (∀ I : Finset Label, Refines I I) ∧ (∀ I J K : Finset Label, Refines K J → Refines J I → Refines K I) ∧
      (∀ I J : Finset Label, AncClosed (· ∈ I) → AncClosed (· ∈ J) → Refines J I → Refines I J → I = J) ∧
      (∀ J : Finset Label, AncClosed (· ∈ J) → Refines J ∅) := by
  refine ⟨fun I l hl => ⟨l, hl, ancOrSelf_refl l⟩, fun I J K hKJ hJI l hl => ?_, fun I J hI hJ hJI hIJ => ?_,
    fun J hJ => ?_⟩
  · obtain ⟨m, hm, hml⟩ := hKJ l hl
    obtain ⟨m', hm', hm'm⟩ := hJI m hm
    exact ⟨m', hm', ancOrSelf_trans hm'm hml⟩
  · have s₁ := (refines_iff hI hJ).1 hJI
    have s₂ := (refines_iff hJ hI).1 hIJ
    first
    | exact Finset.Subset.antisymm s₁ s₂
    | exact Finset.ext fun x => ⟨fun hx => s₁ hx, fun hx => s₂ hx⟩
  · first
    | exact (refines_iff ancClosed_empty hJ).2 (Finset.empty_subset J)
    | exact (refines_iff ancClosed_empty hJ).2 (fun x hx => absurd hx (Finset.notMem_empty x))

/-- The remark after Prop-Union: `|L(s1 ∪ s2)| ≤ |L(s1)| + |L(s2)| - 1`, since a paving has one more leaf than internal
nodes. -/
theorem card_leaves_union_le {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) :
    (leavesOf (I₁ ∪ I₂)).card + 1 ≤ (leavesOf I₁).card + (leavesOf I₂).card := by
  rw [card_leavesOf (ancClosed_union h₁ h₂), card_leavesOf h₁, card_leavesOf h₂]
  first
  | (have h := Finset.card_union_le I₁ I₂
     omega)
  | (have h := Finset.card_union_add_card_inter I₁ I₂
     omega)

/-! ### Prop-SparseUnion (ii) -/

/-- **Prop-SparseUnion (ii), no gaps.** For the leaf sets `A`, `B` of two pavings, no element of `A ∪ B` has a gap: an
element with a strict descendant in `A ∪ B` is internal in the other paving, whose leaves below it fill it. -/
theorem sparseUnion_ii_noGap {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂))
    (a g : Label) : ¬ IsGap (leavesOf I₁ ∪ leavesOf I₂) a g := by
  intro hg
  have hR : ∃ n ∈ leavesOf I₁ ∪ leavesOf I₂, Below a n := by
    by_cases hex : ∃ n ∈ leavesOf I₁ ∪ leavesOf I₂, Below a n
    · exact hex
    · exfalso
      exact hg.2.1 ⟨hg.1, fun n hn hb => hex ⟨n, hn, hb⟩⟩
  obtain ⟨n, hn, han⟩ := hR
  have key : ∀ {I J : Finset Label}, AncClosed (· ∈ I) → AncClosed (· ∈ J) → a ∈ leavesOf I →
      (n ∈ leavesOf I ∨ n ∈ leavesOf J) → ∃ l ∈ leavesOf J, Below a l ∧ (AncOrSelf g l ∨ AncOrSelf l g) := by
    intro I J hI hJ ha hn'
    have haJ : a ∈ J := by
      rcases hn' with h | h
      · exact absurd (mem_of_below_leaf hI h han) ((mem_leavesOf hI).1 ha).1
      · exact mem_of_below_leaf hJ h han
    exact exists_leaf_below hJ haJ hg.2.2.1.1
  rcases Finset.mem_union.1 hg.1 with ha | ha
  · obtain ⟨l, hl, hb, hgl⟩ := key h₁ h₂ ha (Finset.mem_union.1 hn)
    have hd := hg.2.2.2.1 l (Finset.mem_union.2 (Or.inr hl)) hb
    rcases hgl with h | h
    · exact hd.1 h
    · exact hd.2 h
  · obtain ⟨l, hl, hb, hgl⟩ := key h₂ h₁ ha (Finset.mem_union.1 hn).symm
    have hd := hg.2.2.2.1 l (Finset.mem_union.2 (Or.inl hl)) hb
    rcases hgl with h | h
    · exact hd.1 h
    · exact hd.2 h

/-- **Prop-SparseUnion (ii).** If `A` and `B` are the leaf sets of pavings (internal-node sets `I₁`, `I₂`), `cl(A ∪ B)`
is the leaf set of their union. -/
theorem sparseUnion_ii {I₁ I₂ : Finset Label} (h₁ : AncClosed (· ∈ I₁)) (h₂ : AncClosed (· ∈ I₂)) (c : Label) :
    InCl (leavesOf I₁ ∪ leavesOf I₂) c ↔ c ∈ leavesOf (I₁ ∪ I₂) := by
  rw [mem_leavesOf_union h₁ h₂]
  constructor
  · rintro (hm | ⟨a, hg⟩)
    · -- a maximal element is a leaf of one paving, and is not internal in the other (no leaf lies strictly below it)
      rcases Finset.mem_union.1 hm.1 with hc | hc
      · have hL := (mem_leavesOf h₁).1 hc
        refine ⟨hL.1, fun hc2 => ?_, ?_⟩
        · obtain ⟨l, hl, hb, -⟩ := exists_leaf_below h₂ hc2 (ancOrSelf_refl c)
          exact hm.2 l (Finset.mem_union.2 (Or.inr hl)) hb
        · rcases hL.2 with h0 | hp
          · exact Or.inl h0
          · exact Or.inr (Or.inl hp)
      · have hL := (mem_leavesOf h₂).1 hc
        refine ⟨fun hc1 => ?_, hL.1, ?_⟩
        · obtain ⟨l, hl, hb, -⟩ := exists_leaf_below h₁ hc1 (ancOrSelf_refl c)
          exact hm.2 l (Finset.mem_union.2 (Or.inl hl)) hb
        · rcases hL.2 with h0 | hp
          · exact Or.inl h0
          · exact Or.inr (Or.inr hp)
    · exact absurd hg (sparseUnion_ii_noGap h₁ h₂ a c)
  · rintro ⟨hc1, hc2, hp⟩
    refine Or.inl ⟨?_, fun n hn hb => ?_⟩
    · rcases hp with h0 | hp | hp
      · exact Finset.mem_union.2 (Or.inl ((mem_leavesOf h₁).2 ⟨hc1, Or.inl h0⟩))
      · exact Finset.mem_union.2 (Or.inl ((mem_leavesOf h₁).2 ⟨hc1, Or.inr hp⟩))
      · exact Finset.mem_union.2 (Or.inr ((mem_leavesOf h₂).2 ⟨hc2, Or.inr hp⟩))
    · rcases Finset.mem_union.1 hn with h | h
      · exact hc1 (mem_of_below_leaf h₁ h hb)
      · exact hc2 (mem_of_below_leaf h₂ h hb)

/-! ### Prop-SparseUnion (iii), at the level of sets (the list merge itself is not modelled) -/

/-- A strict descendant of an element of the antichain `A` lies in the other list. -/
theorem below_mem_other {A B : Finset Label} (hA : Antichain A) {a n : Label} (ha : a ∈ A) (hn : n ∈ A ∨ n ∈ B)
    (han : Below a n) : n ∈ B := by
  rcases hn with h | h
  · exact absurd (hA a ha n h han.1) han.2
  · exact h

/-- **Prop-SparseUnion (iii), the run.** For antichains `A`, `B`, the elements of `A ∪ B` strictly below an element `a`
are pairwise not nested: they all lie in the list `a` is not in. -/
theorem run_antichain {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) {a n n' : Label} (ha : a ∈ A ∪ B)
    (hn : n ∈ A ∪ B) (hn' : n' ∈ A ∪ B) (han : Below a n) (han' : Below a n') (hnn' : AncOrSelf n n') : n = n' := by
  rcases Finset.mem_union.1 ha with haA | haB
  · exact hB n (below_mem_other hA haA (Finset.mem_union.1 hn) han) n'
      (below_mem_other hA haA (Finset.mem_union.1 hn') han') hnn'
  · exact hA n (below_mem_other hB haB (Finset.mem_union.1 hn).symm han) n'
      (below_mem_other hB haB (Finset.mem_union.1 hn').symm han') hnn'

/-- **Prop-SparseUnion (iii), the run is emitted as it is.** For antichains `A`, `B`, an element of `A ∪ B` strictly
below another has no element of `A ∪ B` strictly below it ("none of them has an element of `A` below it, since `A` is an
antichain containing `a`"). -/
theorem run_max {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) {a n : Label} (ha : a ∈ A ∪ B)
    (hn : n ∈ A ∪ B) (han : Below a n) : ∀ m ∈ A ∪ B, ¬ Below n m := by
  intro m hm hnm
  have ham : Below a m := ⟨ancOrSelf_trans han.1 hnm.1, fun h => by
    have h1 := length_lt_of_below han
    have h2 := length_lt_of_below hnm
    rw [h] at h1
    omega⟩
  exact hnm.2 (run_antichain hA hB ha hn hm han ham hnm.1)

/-- **Prop-SparseUnion (iii), `Gaps` as a set.** Let `a ∈ N` have a strict descendant in `N`, and let the elements of
`N` strictly below `a` (the run) be pairwise not nested. The leaves at or below `a` of the paving whose internal nodes
are the strict ancestors of the run are exactly the run and the gaps of `a`: "the leaves other than the `b_k` are
exactly the maximal nodes below `a` disjoint from `b_1, ..., b_r`, that is, `gaps(a)`". -/
theorem gaps_eq_leaves {N : Finset Label} {a : Label} (ha : a ∈ N) (hR : ∃ n ∈ N, Below a n)
    (hR' : ∀ n ∈ N, ∀ n' ∈ N, Below a n → Below a n' → AncOrSelf n n' → n = n') (g : Label) :
    (AncOrSelf a g ∧ LeafOf (RunInternal N a) g) ↔ ((g ∈ N ∧ Below a g) ∨ IsGap N a g) := by
  obtain ⟨n0, hn0, han0⟩ := hR
  constructor
  · rintro ⟨hag, hgI, hgp⟩
    -- `a` is internal (it has the strict descendant `n0`), so the leaf `g` lies strictly below it
    have hga : a ≠ g := fun h => hgI ⟨n0, hn0, han0, by rw [← h]; exact han0⟩
    have hbg : Below a g := ⟨hag, hga⟩
    by_cases hgN : g ∈ N
    · exact Or.inl ⟨hgN, hbg⟩
    · have hg0 : g ≠ [] := ne_nil_of_below hbg
      obtain ⟨n', hn', han', hpn'⟩ : RunInternal N a (parent g) := by
        rcases hgp with h0 | hp
        · exact absurd h0 hg0
        · exact hp
      refine Or.inr ⟨ha, fun hmax => hmax.2 n0 hn0 han0, hbg, fun n hn hbn => ⟨fun hgn => ?_, fun hng => ?_⟩,
        Or.inr ⟨n', hn', han', fun hd => hd.1 hpn'.1⟩⟩
      · -- `g` at or above `n`: equal (then `g ∈ N`) or strictly above (then `g` is internal)
        by_cases he : g = n
        · exact hgN (by rw [he]; exact hn)
        · exact hgI ⟨n, hn, hbn, hgn, he⟩
      · -- `n` strictly above `g`, so above the parent of `g`, hence above `n'`: then `n = n'`, too shallow
        have hne : n ≠ g := fun h => hgN (by rw [← h]; exact hn)
        have hnp : AncOrSelf n (parent g) := ancOrSelf_parent_of_below ⟨hng, hne⟩
        have hnn' : n = n' := hR' n hn n' hn' hbn han' (ancOrSelf_trans hnp hpn'.1)
        have h1 := length_lt_of_below hpn'
        have h2 := hnp.1
        rw [hnn'] at h2
        omega
  · rintro (⟨hgN, hbg⟩ | hg)
    · refine ⟨hbg.1, fun hI => ?_, Or.inr ⟨g, hgN, hbg, below_parent (ne_nil_of_below hbg)⟩⟩
      obtain ⟨n, hn, han, hgn⟩ := hI
      exact hgn.2 (hR' g hgN n hn hbg han hgn.1)
    · have hgpos : 0 < g.length := by
        have hlt := length_lt_of_below hg.2.2.1
        omega
      refine ⟨hg.2.2.1.1, fun hI => ?_, Or.inr ?_⟩
      · obtain ⟨n, hn, han, hgn⟩ := hI
        exact (hg.2.2.2.1 n hn han).1 hgn.1
      · rcases hg.2.2.2.2 with hp | ⟨n, hn, han, hd⟩
        · exact ⟨n0, hn0, han0, by rw [hp]; exact han0⟩
        · refine ⟨n, hn, han, ?_⟩
          rcases disj_or_nested (parent g) n with hd' | hpn | hnp
          · exact absurd hd' hd
          · refine ⟨hpn, fun he => (hg.2.2.2.1 n hn han).2 ?_⟩
            rw [← he]
            exact parent_ancOrSelf hgpos
          · exact absurd (ancOrSelf_trans hnp (parent_ancOrSelf hgpos)) (hg.2.2.2.1 n hn han).2

/-- **Prop-SparseUnion (iii), at the level of sets.** For antichains `A`, `B`, `cl(A ∪ B)` is exactly the set of the
elements of `A ∪ B` nested with no other element (a head disjoint from the other head, or equal
to it, emitted as it is), and, for each `a ∈ A ∪ B` with a strict descendant in `A ∪ B`, the leaves at or below `a` of
the paving whose internal nodes are the strict ancestors of the run below `a` (`Gaps(a, run)`: the run and the gaps). -/
theorem cl_merge {A B : Finset Label} (hA : Antichain A) (hB : Antichain B) (c : Label) :
    InCl (A ∪ B) c ↔ (c ∈ A ∪ B ∧ ∀ x ∈ A ∪ B, ¬ Below x c ∧ ¬ Below c x) ∨
      ∃ a ∈ A ∪ B, (∃ n ∈ A ∪ B, Below a n) ∧ AncOrSelf a c ∧ LeafOf (RunInternal (A ∪ B) a) c := by
  have hR' : ∀ a ∈ A ∪ B, ∀ n ∈ A ∪ B, ∀ n' ∈ A ∪ B, Below a n → Below a n' → AncOrSelf n n' → n = n' :=
    fun a ha n hn n' hn' han han' hnn' => run_antichain hA hB ha hn hn' han han' hnn'
  constructor
  · rintro (hm | ⟨a, hg⟩)
    · by_cases hx : ∃ x ∈ A ∪ B, Below x c
      · obtain ⟨x, hx, hxc⟩ := hx
        exact Or.inr ⟨x, hx, ⟨c, hm.1, hxc⟩, (gaps_eq_leaves hx ⟨c, hm.1, hxc⟩ (hR' x hx) c).2 (Or.inl ⟨hm.1, hxc⟩)⟩
      · exact Or.inl ⟨hm.1, fun x hx' => ⟨fun h => hx ⟨x, hx', h⟩, hm.2 x hx'⟩⟩
    · have hR : ∃ n ∈ A ∪ B, Below a n := by
        by_cases hex : ∃ n ∈ A ∪ B, Below a n
        · exact hex
        · exfalso
          exact hg.2.1 ⟨hg.1, fun n hn hb => hex ⟨n, hn, hb⟩⟩
      exact Or.inr ⟨a, hg.1, hR, (gaps_eq_leaves hg.1 hR (hR' a hg.1) c).2 (Or.inr hg)⟩
  · rintro (⟨hc, hnest⟩ | ⟨a, ha, hR, hleaf⟩)
    · exact Or.inl ⟨hc, fun x hx => (hnest x hx).2⟩
    · rcases (gaps_eq_leaves ha hR (hR' a ha) c).1 hleaf with ⟨hcN, hac⟩ | hg
      · exact Or.inl ⟨hcN, run_max hA hB ha hcN hac⟩
      · exact Or.inr ⟨a, hg⟩

/-! ### Lem-LocalRefine -/

/-- `n ∈ N_w` exactly when `n ∈ N` lies at or below `w`. -/
theorem mem_restrictTo {w : Label} {N : Finset Label} {n : Label} :
    n ∈ restrictTo w N ↔ n ∈ N ∧ AncOrSelf w n := by
  first
  | (unfold restrictTo
     exact Finset.mem_filter)
  | (show n ∈ N.filter (fun x => AncOrSelf w x) ↔ n ∈ N ∧ AncOrSelf w n
     exact Finset.mem_filter)

/-- Restricting a union below `w` is the union of the restrictions. -/
theorem restrictTo_union (w : Label) (S T : Finset Label) :
    restrictTo w (S ∪ T) = restrictTo w S ∪ restrictTo w T := by
  ext x
  constructor
  · intro h
    obtain ⟨hx, hw⟩ := mem_restrictTo.1 h
    rcases Finset.mem_union.1 hx with hs | ht
    · exact Finset.mem_union.2 (Or.inl (mem_restrictTo.2 ⟨hs, hw⟩))
    · exact Finset.mem_union.2 (Or.inr (mem_restrictTo.2 ⟨ht, hw⟩))
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨hs, hw⟩ := mem_restrictTo.1 h
      exact mem_restrictTo.2 ⟨Finset.mem_union.2 (Or.inl hs), hw⟩
    · obtain ⟨ht, hw⟩ := mem_restrictTo.1 h
      exact mem_restrictTo.2 ⟨Finset.mem_union.2 (Or.inr ht), hw⟩

/-- The key step of Lem-LocalRefine: a node of depth at least `δ` nested with a node below the depth-`δ` node `w` lies
below `w`. -/
theorem below_of_common {δ : ℕ} {w a u : Label} (hw : w.length = δ) (ha : δ ≤ a.length) (hwu : AncOrSelf w u)
    (hau : AncOrSelf a u) : AncOrSelf w a := by
  rcases ancOrSelf_comparable hwu hau with h | h
  · exact h
  · have e := eq_of_ancOrSelf_of_length_le h (show w.length ≤ a.length by omega)
    rw [e]
    all_goals exact ancOrSelf_refl w

/-- **Lem-LocalRefine, first claim.** If every element of `N` has depth at least `δ`, every cell of `cl(N)` lies below
exactly one node of depth `δ`. -/
theorem cl_below_unique {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) {c : Label} (hc : InCl N c) :
    ∃ w, (w.length = δ ∧ AncOrSelf w c) ∧ ∀ w', w'.length = δ → AncOrSelf w' c → w' = w := by
  obtain ⟨a, ha, hac⟩ := cl_sub hc
  have hδc : δ ≤ c.length := Nat.le_trans (hN a ha) hac.1
  have hlen : (truncate δ c).length = δ := by
    rw [truncate_length]
    omega
  have hwc : AncOrSelf (truncate δ c) c := ancOrSelf_truncate δ c
  refine ⟨truncate δ c, ⟨hlen, hwc⟩, fun w' hw' hw'c => ?_⟩
  rcases ancOrSelf_comparable hw'c hwc with h | h
  · exact eq_of_ancOrSelf_of_length_le h (show (truncate δ c).length ≤ w'.length by omega)
  · exact (eq_of_ancOrSelf_of_length_le h (show w'.length ≤ (truncate δ c).length by omega)).symm

/-- **Lem-LocalRefine, second claim.** If every element of `N` has depth at least `δ` and `w` has depth `δ`, the cells
of `cl(N)` below `w` are exactly the cells of `cl(N_w)`. -/
theorem cl_local {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) {w : Label} (hw : w.length = δ)
    (c : Label) : (InCl N c ∧ AncOrSelf w c) ↔ InCl (restrictTo w N) c := by
  have hsub : ∀ {n : Label}, n ∈ restrictTo w N → n ∈ N := fun hn => (mem_restrictTo.1 hn).1
  -- the strict descendants in `N` of an element of `N_w` lie in `N_w`
  have hdesc : ∀ {a n : Label}, a ∈ restrictTo w N → n ∈ N → Below a n → n ∈ restrictTo w N :=
    fun ha hn hb => mem_restrictTo.2 ⟨hn, ancOrSelf_trans (mem_restrictTo.1 ha).2 hb.1⟩
  constructor
  · rintro ⟨hc, hwc⟩
    rcases hc with hm | ⟨a, hg⟩
    · exact Or.inl ⟨mem_restrictTo.2 ⟨hm.1, hwc⟩, fun n hn => hm.2 n (hsub hn)⟩
    · -- a gap below `w` comes from an element nested with `w` of depth at least `δ`, so below `w`
      have haw : a ∈ restrictTo w N := mem_restrictTo.2 ⟨hg.1, below_of_common hw (hN a hg.1) hwc hg.2.2.1.1⟩
      refine Or.inr ⟨a, haw, fun hmax => hg.2.1 ⟨hg.1, fun n hn hb => hmax.2 n (hdesc haw hn hb) hb⟩, hg.2.2.1,
        fun n hn hb => hg.2.2.2.1 n (hsub hn) hb, ?_⟩
      rcases hg.2.2.2.2 with hp | ⟨n, hn, hb, hd⟩
      · exact Or.inl hp
      · exact Or.inr ⟨n, hdesc haw hn hb, hb, hd⟩
  · intro hc
    obtain ⟨a, ha, hac⟩ := cl_sub hc
    refine ⟨?_, ancOrSelf_trans (mem_restrictTo.1 ha).2 hac⟩
    rcases hc with hm | ⟨a', hg⟩
    · exact Or.inl ⟨hsub hm.1, fun n hn hb => hm.2 n (hdesc hm.1 hn hb) hb⟩
    · refine Or.inr ⟨a', hsub hg.1, fun hmax => hg.2.1 ⟨hg.1, fun n hn hb => hmax.2 n (hsub hn) hb⟩, hg.2.2.1,
        fun n hn hb => hg.2.2.2.1 n (hdesc hg.1 hn hb) hb, ?_⟩
      rcases hg.2.2.2.2 with hp | ⟨n, hn, hb, hd⟩
      · exact Or.inl hp
      · exact Or.inr ⟨n, hsub hn, hb, hd⟩

/-- **Lem-LocalRefine.** Let every element of the finite set `N` have depth at least `δ`. Every cell of `cl(N)` lies
below exactly one node of depth `δ`; the cells of `cl(N)` are those of the `cl(N_w)`, `|w| = δ`; and a cell lies in
`cl(N_w)` for at most one such `w`: `cl(N)` is the disjoint union of the `cl(N_w)`. -/
theorem lem_localRefine {δ : ℕ} {N : Finset Label} (hN : ∀ n ∈ N, δ ≤ n.length) (c : Label) :
    (InCl N c → ∃ w, (w.length = δ ∧ AncOrSelf w c) ∧ ∀ w', w'.length = δ → AncOrSelf w' c → w' = w) ∧
      (InCl N c ↔ ∃ w, w.length = δ ∧ InCl (restrictTo w N) c) ∧
      (∀ w w', w.length = δ → w'.length = δ → InCl (restrictTo w N) c → InCl (restrictTo w' N) c → w = w') := by
  refine ⟨cl_below_unique hN, ⟨fun hc => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨w, ⟨hw, hwc⟩, -⟩ := cl_below_unique hN hc
    exact ⟨w, hw, (cl_local hN hw c).1 ⟨hc, hwc⟩⟩
  · obtain ⟨w, hw, hcw⟩ := h
    exact ((cl_local hN hw c).2 hcw).1
  · intro w w' hw hw' h h'
    have e := (cl_local hN hw c).2 h
    have e' := (cl_local hN hw' c).2 h'
    obtain ⟨w₀, -, huniq⟩ := cl_below_unique hN e.1
    exact (huniq w hw e.2).trans (huniq w' hw' e'.2).symm

/-- **Lem-LocalRefine, the Spark form's law** (Prop-SparseUnion's Spark form): with supports of depth at least `δ`,
`U(A, B)` is the union of the `U(A_w, B_w)`, `|w| = δ` (disjoint by `lem_localRefine`). -/
theorem union_local {δ : ℕ} {A B : Finset Label} (hA : ∀ a ∈ A, δ ≤ a.length) (hB : ∀ b ∈ B, δ ≤ b.length)
    (c : Label) : InCl (A ∪ B) c ↔ ∃ w, w.length = δ ∧ InCl (restrictTo w A ∪ restrictTo w B) c := by
  have hAB : ∀ n ∈ A ∪ B, δ ≤ n.length := fun n hn => (Finset.mem_union.1 hn).elim (hA n) (hB n)
  have h := (lem_localRefine hAB c).2.1
  constructor
  · intro hc
    obtain ⟨w, hw, hcw⟩ := h.1 hc
    rw [restrictTo_union w A B] at hcw
    exact ⟨w, hw, hcw⟩
  · rintro ⟨w, hw, hcw⟩
    rw [← restrictTo_union w A B] at hcw
    exact h.2 ⟨w, hw, hcw⟩

/-- With a support of depth at least `δ`, `f↑` at a node below the depth-`δ` node `w` reads only the entries
below `w`. -/
theorem upVal_local {α : Type*} {δ : ℕ} {A : Finset Label} (hA : ∀ a ∈ A, δ ≤ a.length) {w u : Label}
    (hw : w.length = δ) (hwu : AncOrSelf w u) (f : Label → α) (e v : α) :
    UpVal A f e u v ↔ UpVal (restrictTo w A) f e u v := by
  constructor
  · rintro (⟨a, ha, hau, hv⟩ | ⟨hd, hv⟩)
    · exact Or.inl ⟨a, mem_restrictTo.2 ⟨ha, below_of_common hw (hA a ha) hwu hau⟩, hau, hv⟩
    · exact Or.inr ⟨fun a ha => hd a (mem_restrictTo.1 ha).1, hv⟩
  · rintro (⟨a, ha, hau, hv⟩ | ⟨hd, hv⟩)
    · exact Or.inl ⟨a, (mem_restrictTo.1 ha).1, hau, hv⟩
    · refine Or.inr ⟨fun a ha => ?_, hv⟩
      by_cases hwa : AncOrSelf w a
      · exact hd a (mem_restrictTo.2 ⟨ha, hwa⟩)
      · exact ⟨fun hua => hwa (ancOrSelf_trans hwu hua), fun hau => hwa (below_of_common hw (hA a ha) hwu hau)⟩

/-- `f↑` reads the values of `f` on its support only. -/
theorem upVal_congr {α : Type*} {S : Finset Label} {f f' : Label → α} (hf : ∀ a ∈ S, f a = f' a) (e : α) (u : Label)
    (v : α) : UpVal S f e u v ↔ UpVal S f' e u v := by
  constructor
  · rintro (⟨a, ha, hau, hv⟩ | h)
    · exact Or.inl ⟨a, ha, hau, by rw [hv, hf a ha]⟩
    · exact Or.inr h
  · rintro (⟨a, ha, hau, hv⟩ | h)
    · exact Or.inl ⟨a, ha, hau, by rw [hv, hf a ha]⟩
    · exact Or.inr h

/-- **Lem-LocalRefine, MRPOperate.** Let `(A, f₁), (B, f₂)` and `(A', f₁'), (B', f₂')` be sparse MRPs with stored leaves
of depth at least `δ`, with the same entries below the depth-`δ` node `w` (`A_w = A'_w`, `B_w = B'_w`, and the values
agree there). Then `MRPOperate(f₁, f₂, ⋆, e)` and `MRPOperate(f₁', f₂', ⋆, e)` have the same cells below `w`, with the
same values (so the same cells are dropped for the value `e`): the value at a cell below `w` depends only on the entries
of `f₁` and `f₂` below `w`. -/
theorem operate_local {α : Type*} {δ : ℕ} {A B A' B' : Finset Label} {f₁ f₂ f₁' f₂' : Label → α}
    (hA : ∀ a ∈ A, δ ≤ a.length) (hB : ∀ b ∈ B, δ ≤ b.length) (hA' : ∀ a ∈ A', δ ≤ a.length)
    (hB' : ∀ b ∈ B', δ ≤ b.length) {w : Label} (hw : w.length = δ) (hAw : restrictTo w A = restrictTo w A')
    (hBw : restrictTo w B = restrictTo w B') (hf₁ : ∀ a ∈ restrictTo w A, f₁ a = f₁' a)
    (hf₂ : ∀ b ∈ restrictTo w B, f₂ b = f₂' b) (star : α → α → α) (e : α) (u : Label) (v : α) :
    (InCl (A ∪ B) u ∧ AncOrSelf w u ∧ OpVal A B f₁ f₂ star e u v) ↔
      (InCl (A' ∪ B') u ∧ AncOrSelf w u ∧ OpVal A' B' f₁' f₂' star e u v) := by
  have hAB : ∀ n ∈ A ∪ B, δ ≤ n.length := fun n hn => (Finset.mem_union.1 hn).elim (hA n) (hB n)
  have hAB' : ∀ n ∈ A' ∪ B', δ ≤ n.length := fun n hn => (Finset.mem_union.1 hn).elim (hA' n) (hB' n)
  have hU : restrictTo w (A ∪ B) = restrictTo w (A' ∪ B') := by
    rw [restrictTo_union w A B, restrictTo_union w A' B', hAw, hBw]
  have hcell : (InCl (A ∪ B) u ∧ AncOrSelf w u) ↔ (InCl (A' ∪ B') u ∧ AncOrSelf w u) := by
    rw [cl_local hAB hw u, cl_local hAB' hw u, hU]
  have h1 : AncOrSelf w u → ∀ v₁, (UpVal A f₁ e u v₁ ↔ UpVal A' f₁' e u v₁) := by
    intro hwu v₁
    rw [upVal_local hA hw hwu f₁ e v₁, upVal_congr hf₁ e u v₁, hAw, ← upVal_local hA' hw hwu f₁' e v₁]
  have h2 : AncOrSelf w u → ∀ v₂, (UpVal B f₂ e u v₂ ↔ UpVal B' f₂' e u v₂) := by
    intro hwu v₂
    rw [upVal_local hB hw hwu f₂ e v₂, upVal_congr hf₂ e u v₂, hBw, ← upVal_local hB' hw hwu f₂' e v₂]
  constructor
  · rintro ⟨hu, hwu, v₁, v₂, hv₁, hv₂, hv⟩
    exact ⟨(hcell.1 ⟨hu, hwu⟩).1, hwu, v₁, v₂, (h1 hwu v₁).1 hv₁, (h2 hwu v₂).1 hv₂, hv⟩
  · rintro ⟨hu, hwu, v₁, v₂, hv₁, hv₂, hv⟩
    exact ⟨(hcell.2 ⟨hu, hwu⟩).1, hwu, v₁, v₂, (h1 hwu v₁).2 hv₁, (h2 hwu v₂).2 hv₂, hv⟩

end ProveDog.RegularPaving.Union

#print axioms ProveDog.RegularPaving.Union.ne_nil_of_below
#print axioms ProveDog.RegularPaving.Union.below_parent
#print axioms ProveDog.RegularPaving.Union.exists_below_deep
#print axioms ProveDog.RegularPaving.Union.exists_below_not_mem
#print axioms ProveDog.RegularPaving.Union.ancClosed_union
#print axioms ProveDog.RegularPaving.Union.ancClosed_empty
#print axioms ProveDog.RegularPaving.Union.not_mem_of_below_leaf
#print axioms ProveDog.RegularPaving.Union.mem_of_below_leaf
#print axioms ProveDog.RegularPaving.Union.mem_leavesOf_union
#print axioms ProveDog.RegularPaving.Union.exists_leaf_below
#print axioms ProveDog.RegularPaving.Union.refines_iff
#print axioms ProveDog.RegularPaving.Union.prop_union
#print axioms ProveDog.RegularPaving.Union.union_monoid
#print axioms ProveDog.RegularPaving.Union.refines_order
#print axioms ProveDog.RegularPaving.Union.card_leaves_union_le
#print axioms ProveDog.RegularPaving.Union.sparseUnion_ii_noGap
#print axioms ProveDog.RegularPaving.Union.sparseUnion_ii
#print axioms ProveDog.RegularPaving.Union.below_mem_other
#print axioms ProveDog.RegularPaving.Union.run_antichain
#print axioms ProveDog.RegularPaving.Union.run_max
#print axioms ProveDog.RegularPaving.Union.gaps_eq_leaves
#print axioms ProveDog.RegularPaving.Union.cl_merge
#print axioms ProveDog.RegularPaving.Union.mem_restrictTo
#print axioms ProveDog.RegularPaving.Union.restrictTo_union
#print axioms ProveDog.RegularPaving.Union.below_of_common
#print axioms ProveDog.RegularPaving.Union.cl_below_unique
#print axioms ProveDog.RegularPaving.Union.cl_local
#print axioms ProveDog.RegularPaving.Union.lem_localRefine
#print axioms ProveDog.RegularPaving.Union.union_local
#print axioms ProveDog.RegularPaving.Union.upVal_local
#print axioms ProveDog.RegularPaving.Union.upVal_congr
#print axioms ProveDog.RegularPaving.Union.operate_local
