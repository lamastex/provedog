/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find

/-!
# The sparse closure of a finite set of nodes: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.SparseUnion. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`Disj`, `Below`, `IsMax`, `IsGap`, `InCl`: the companion monograph's Dfn-Closure) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.SparseUnion`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.SparseUnion`,
which this module never imports. It imports the Defs layers of SparseUnion, ThresholdPaving and Labels, the proof
modules of Labels and ThresholdPaving (for their frozen theorems `truncate_of_le`, `truncate_length`,
`truncate_truncate`, `ancOrSelf_refl`, `eq_of_ancOrSelf_of_length_le`, `ancOrSelf_trans`, `ancOrSelf_truncate`,
`ancOrSelf_comparable` and `parent_truncate`, cited, never re-proved), and the narrow Mathlib files the Statements
layer imports. It needs no tactic file: every tactic used is Lean core's.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/SparseUnion.lean`
(namespace `IasCert.L1MDE.SparseUnion`). The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels` and
`IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.ThresholdPaving`. Every hypothesis is the statement's own. There is no private helper. Where a
proof differs from the source's:
- The source imported and opened `IasCert.L1MDE.MergeWalk`; this module does not import MergeWalk: the label lemmas
  the source took from it (`ancOrSelf_trans`, `ancOrSelf_truncate`, `ancOrSelf_comparable`) are Labels' frozen
  theorems in the release. ThresholdPaving is not opened: its `parent_truncate` (`parent_eq_truncate`, `cl_cover`) is
  cited by its full name.
- Order lemmas: `lt_or_eq_of_le` and `le_of_eq` (`length_lt_of_below`) become a case split on `Nat.lt_or_ge`;
  `lt_of_le_of_lt` (`ancOrSelf_parent_of_below`) becomes `omega`; `le_refl` (`parent_eq_truncate`, `cl_cover`)
  becomes `Nat.le_refl`; `le_of_lt` (`cl_cover`) becomes `Nat.le_of_lt`.
- Where the source left an implicit to unification or a `by omega` argument for a later rewrite to fix, the implicit
  is named or the argument is given its type: `parent_truncate (k := g.length) (l := g)` and `truncate_of_le (p := g)`
  (`parent_eq_truncate`), `truncate_of_le (p := l)` (`cl_cover`), `min_eq_left (show u.length ≤ g.length - 1 by omega)`
  (`ancOrSelf_parent_of_below`).
- Tactics outside the imports are replaced: `right` (`cl_in_or_disj`) and `left` / `right` (`cl_cover`) by
  `refine Or.inl ?_` / `refine Or.inr ?_`; `push_neg` (`cl_cover`, the maximality of the gap) by a `by_cases` on the
  existential it produced. The anonymous `this` hypotheses of `cl_cover` are named.
- `first` keeps the source's step first and direct proofs after it, each closing its goal on its own, in:
  `ancOrSelf_parent_of_below` and `cl_cover` (`truncate_truncate` with Mathlib's `min_eq_left`, then with core's
  `Nat.min_eq_left`, then with a `min` equation proved by `omega`).
- `#print axioms` is printed for every theorem (the source printed eight of them).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.SparseUnion

open ProveDog.RegularPaving.Labels

/-! ### Cells -/

/-- Disjointness of cells is symmetric: `Disj u v` gives `Disj v u`. -/
theorem disj_symm {u v : Label} (h : Disj u v) : Disj v u := ⟨h.2, h.1⟩

/-- Disjointness passes to sub-cells. -/
theorem disj_of_sub {u u' v : Label} (h : Disj u v) (hu : AncOrSelf u u') : Disj u' v := by
  refine ⟨fun h' => h.1 (ancOrSelf_trans hu h'), fun h' => ?_⟩
  rcases ancOrSelf_comparable hu h' with h1 | h1
  · exact h.1 h1
  · exact h.2 h1

/-- Two cells are disjoint or nested. -/
theorem disj_or_nested (u v : Label) : Disj u v ∨ AncOrSelf u v ∨ AncOrSelf v u := by
  by_cases h1 : AncOrSelf u v
  · exact Or.inr (Or.inl h1)
  by_cases h2 : AncOrSelf v u
  · exact Or.inr (Or.inr h2)
  exact Or.inl ⟨h1, h2⟩

/-- If `v` lies strictly below `u` (`Below u v`), then `u.length < v.length`. -/
theorem length_lt_of_below {u v : Label} (h : Below u v) : u.length < v.length := by
  rcases Nat.lt_or_ge u.length v.length with hlt | hge
  · exact hlt
  · exact absurd (eq_of_ancOrSelf_of_length_le h.1 hge) h.2

/-- The parent of a non-root label, as a truncation. -/
theorem parent_eq_truncate {g : Label} (hg : 0 < g.length) : parent g = truncate (g.length - 1) g := by
  have h := ProveDog.RegularPaving.ThresholdPaving.parent_truncate (k := g.length) (l := g) hg (Nat.le_refl _)
  rwa [truncate_of_le (p := g) (Nat.le_refl _)] at h

/-- A cell strictly above `g` lies above its parent. -/
theorem ancOrSelf_parent_of_below {u g : Label} (h : Below u g) : AncOrSelf u (parent g) := by
  have hl := length_lt_of_below h
  have hg : 0 < g.length := by omega
  rw [parent_eq_truncate hg]
  refine ⟨?_, ?_⟩
  · rw [truncate_length]
    omega
  · first
    | (rw [truncate_truncate, min_eq_left (show u.length ≤ g.length - 1 by omega)]
       exact h.1.2)
    | (rw [truncate_truncate, Nat.min_eq_left (show u.length ≤ g.length - 1 by omega)]
       exact h.1.2)
    | (have hmin : min u.length (g.length - 1) = u.length := by omega
       rw [truncate_truncate, hmin]
       exact h.1.2)

/-- For a non-root label `g` (`0 < g.length`), `parent g` is an ancestor-or-self of `g`. -/
theorem parent_ancOrSelf {g : Label} (hg : 0 < g.length) : AncOrSelf (parent g) g := by
  rw [parent_eq_truncate hg]
  exact ancOrSelf_truncate _ g

/-! ### Prop-SparseUnion (i) -/

/-- Two gaps of one element are disjoint (or equal). -/
theorem gaps_disj {N : Finset Label} {a g g' : Label} (hg : IsGap N a g) (hg' : IsGap N a g') (hne : g ≠ g') :
    Disj g g' := by
  -- if `g` lay strictly above `g'`, the parent of `g'` would lie in `g` and so meet no element of `N` below `a`,
  -- and would not be `a`: `g'` would not be maximal
  have key : ∀ {x y : Label}, IsGap N a x → IsGap N a y → x ≠ y → ¬ AncOrSelf x y := by
    intro x y hx hy hxy hxy'
    have hb : Below x y := ⟨hxy', hxy⟩
    have hpar : AncOrSelf x (parent y) := ancOrSelf_parent_of_below hb
    rcases hy.2.2.2.2 with hp | ⟨n, hn, hbn, hmeet⟩
    · -- the parent of `y` is `a`, which lies in `x`, strictly below `a`
      rw [hp] at hpar
      have h1 := length_lt_of_below hx.2.2.1
      have h2 := hpar.1
      omega
    · exact hmeet (disj_of_sub (hx.2.2.2.1 n hn hbn) hpar)
  exact ⟨key hg hg' hne, key hg' hg (Ne.symm hne)⟩

/-- **Prop-SparseUnion (i), antichain.** Distinct cells of `cl(N)` are disjoint. -/
theorem cl_antichain {N : Finset Label} {c c' : Label} (hc : InCl N c) (hc' : InCl N c') (hne : c ≠ c') :
    Disj c c' := by
  -- a maximal element and a gap
  have maxGap : ∀ {m a g : Label}, IsMax N m → IsGap N a g → Disj m g := by
    intro m a g hm hg
    by_cases hbm : Below a m
    · exact disj_symm (hg.2.2.2.1 m hm.1 hbm)
    · rcases disj_or_nested m a with hd | hma | ham
      · exact disj_symm (disj_of_sub (disj_symm hd) hg.2.2.1.1)
      · -- `m` contains `a`: `m = a` contradicts `a ∉ max N`; `m` strictly above `a` contradicts `m ∈ max N`
        by_cases hmeq : m = a
        · exact (hg.2.1 (by rw [← hmeq]; exact hm)).elim
        · exact (hm.2 a hg.1 ⟨hma, hmeq⟩).elim
      · by_cases hmeq : a = m
        · exact (hg.2.1 (by rw [hmeq]; exact hm)).elim
        · exact (hbm ⟨ham, hmeq⟩).elim
  rcases hc with hm | ⟨a, hg⟩ <;> rcases hc' with hm' | ⟨a', hg'⟩
  · -- two maximal elements
    refine ⟨fun h => hm.2 c' hm'.1 ⟨h, hne⟩, fun h => hm'.2 c hm.1 ⟨h, Ne.symm hne⟩⟩
  · exact maxGap hm hg'
  · exact disj_symm (maxGap hm' hg)
  · -- two gaps
    by_cases haa : a = a'
    · subst haa
      exact gaps_disj hg hg' hne
    rcases disj_or_nested a a' with hd | haa' | ha'a
    · exact disj_of_sub (disj_symm (disj_of_sub (disj_symm hd) hg'.2.2.1.1)) hg.2.2.1.1
    · -- `a` strictly above `a'`: the gap `c` of `a` is disjoint from `a' ∈ N`, which contains `c'`
      have hb : Below a a' := ⟨haa', haa⟩
      exact disj_symm (disj_of_sub (disj_symm (hg.2.2.2.1 a' hg'.1 hb)) hg'.2.2.1.1)
    · have hb : Below a' a := ⟨ha'a, Ne.symm haa⟩
      exact disj_of_sub (disj_symm (hg'.2.2.2.1 a hg.1 hb)) hg.2.2.1.1

/-- **Prop-SparseUnion (i), every cell lies in an element of `N`.** -/
theorem cl_sub {N : Finset Label} {c : Label} (hc : InCl N c) : ∃ a ∈ N, AncOrSelf a c := by
  rcases hc with hm | ⟨a, hg⟩
  · exact ⟨c, hm.1, ancOrSelf_refl c⟩
  · exact ⟨a, hg.1, hg.2.2.1.1⟩

/-- **Prop-SparseUnion (i), lies in or is disjoint from.** A cell of `cl(N)` meeting an element `a` of `N` lies in it.
-/
theorem cl_in_or_disj {N : Finset Label} {c a : Label} (hc : InCl N c) (ha : a ∈ N) :
    Disj c a ∨ AncOrSelf a c := by
  rcases disj_or_nested c a with hd | hca | hac
  · exact Or.inl hd
  · by_cases hEq : c = a
    · refine Or.inr ?_
      rw [hEq]
      exact ancOrSelf_refl a
    exfalso
    -- `c` strictly above `a ∈ N`: `c` is not maximal, so it is a gap of some `a'` above it, disjoint from `a`
    rcases hc with hm | ⟨a', hg⟩
    · exact hm.2 a ha ⟨hca, hEq⟩
    · have hba : Below a' a := ⟨ancOrSelf_trans hg.2.2.1.1 hca, fun h => by
        have h1 := length_lt_of_below hg.2.2.1
        have h2 := hca.1
        rw [h] at h1
        omega⟩
      exact (hg.2.2.2.1 a ha hba).1 hca
  · exact Or.inr hac

/-- **Prop-SparseUnion (i), cover.** A finest cell `l` (at least as deep as every element of `N`) lies in an element of
`N` exactly when it lies in a cell of `cl(N)`. -/
theorem cl_cover {N : Finset Label} {l : Label} (hdeep : ∀ n ∈ N, n.length ≤ l.length) :
    (∃ a ∈ N, AncOrSelf a l) ↔ (∃ c, InCl N c ∧ AncOrSelf c l) := by
  constructor
  · rintro ⟨a0, ha0, ha0l⟩
    classical
    -- the deepest element of `N` containing `l`
    have hne : (N.filter fun n => AncOrSelf n l).Nonempty := ⟨a0, Finset.mem_filter.2 ⟨ha0, ha0l⟩⟩
    obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image _ (fun n : Label => n.length) hne
    rw [Finset.mem_filter] at hs
    obtain ⟨hsN, hsl⟩ := hs
    have hdeepest : ∀ n ∈ N, AncOrSelf n l → n.length ≤ s.length :=
      fun n hn hnl => hsmax n (Finset.mem_filter.2 ⟨hn, hnl⟩)
    by_cases hsm : IsMax N s
    · exact ⟨s, Or.inl hsm, hsl⟩
    -- `s` is not maximal: the first cell along `l` below `s` holding no element of `N` strictly below `s` is a gap
    have hsl' : s ≠ l := by
      intro h
      apply hsm
      refine ⟨hsN, fun n hn hb => ?_⟩
      have h1 := length_lt_of_below hb
      have h2 := hdeep n hn
      rw [h] at h1
      omega
    have hlen : s.length < l.length := length_lt_of_below ⟨hsl, hsl'⟩
    have hQl : s.length < l.length ∧ l.length ≤ l.length ∧
        ∀ n ∈ N, Below s n → ¬ AncOrSelf (truncate l.length l) n := by
      refine ⟨hlen, Nat.le_refl _, fun n hn hb hln => ?_⟩
      rw [truncate_of_le (p := l) (Nat.le_refl _)] at hln
      -- `n` below `l` and no deeper than `l` is `l`, which would be a deeper element of `N` containing `l`
      have heq := eq_of_ancOrSelf_of_length_le hln (hdeep n hn)
      have h1 := hdeepest n hn (by rw [heq]; exact ancOrSelf_refl n)
      have h2 := length_lt_of_below hb
      omega
    have hex : ∃ k, s.length < k ∧ k ≤ l.length ∧ ∀ n ∈ N, Below s n → ¬ AncOrSelf (truncate k l) n :=
      ⟨l.length, hQl⟩
    have hk := Nat.find_spec hex
    have hkmin : ∀ j, j < Nat.find hex →
        ¬ (s.length < j ∧ j ≤ l.length ∧ ∀ n ∈ N, Below s n → ¬ AncOrSelf (truncate j l) n) :=
      fun j hj => Nat.find_min hex hj
    generalize Nat.find hex = k at hk hkmin
    obtain ⟨hk1, hk2, hk3⟩ := hk
    have hglen : (truncate k l).length = k := by
      rw [truncate_length]
      omega
    have hgl : AncOrSelf (truncate k l) l := ancOrSelf_truncate k l
    refine ⟨truncate k l, Or.inr ⟨s, hsN, hsm, ?_, ?_, ?_⟩, hgl⟩
    · -- strictly below `s`
      refine ⟨⟨by omega, ?_⟩, fun h => by
        have h1 := congrArg List.length h
        omega⟩
      first
      | (rw [truncate_truncate, min_eq_left (Nat.le_of_lt hk1)]
         exact hsl.2)
      | (rw [truncate_truncate, Nat.min_eq_left (Nat.le_of_lt hk1)]
         exact hsl.2)
      | (have hmin : min s.length k = s.length := by omega
         rw [truncate_truncate, hmin]
         exact hsl.2)
    · -- disjoint from every element of `N` strictly below `s`
      intro n hn hb
      refine ⟨hk3 n hn hb, fun hng => ?_⟩
      have hnl := ancOrSelf_trans hng hgl
      have h1 := hdeepest n hn hnl
      have h2 := length_lt_of_below hb
      omega
    · -- maximal: the parent is `s`, or holds an element of `N` strictly below `s`
      have hkpos : 0 < k := by omega
      have hpar : parent (truncate k l) = truncate (k - 1) l :=
        ProveDog.RegularPaving.ThresholdPaving.parent_truncate hkpos hk2
      by_cases hks : k - 1 = s.length
      · refine Or.inl ?_
        rw [hpar, hks]
        exact hsl.2
      · refine Or.inr ?_
        have hnot := hkmin (k - 1) (by omega)
        have hall : ¬ ∀ n ∈ N, Below s n → ¬ AncOrSelf (truncate (k - 1) l) n := fun h =>
          hnot ⟨by omega, by omega, h⟩
        by_cases hex2 : ∃ n ∈ N, Below s n ∧ AncOrSelf (truncate (k - 1) l) n
        · obtain ⟨n, hn, hb, hpn⟩ := hex2
          refine ⟨n, hn, hb, fun hd => ?_⟩
          rw [hpar] at hd
          exact hd.1 hpn
        · exact (hall fun n hn hb hpn => hex2 ⟨n, hn, hb, hpn⟩).elim
  · rintro ⟨c, hc, hcl⟩
    obtain ⟨a, ha, hac⟩ := cl_sub hc
    exact ⟨a, ha, ancOrSelf_trans hac hcl⟩

end ProveDog.RegularPaving.SparseUnion

#print axioms ProveDog.RegularPaving.SparseUnion.disj_symm
#print axioms ProveDog.RegularPaving.SparseUnion.disj_of_sub
#print axioms ProveDog.RegularPaving.SparseUnion.disj_or_nested
#print axioms ProveDog.RegularPaving.SparseUnion.length_lt_of_below
#print axioms ProveDog.RegularPaving.SparseUnion.parent_eq_truncate
#print axioms ProveDog.RegularPaving.SparseUnion.ancOrSelf_parent_of_below
#print axioms ProveDog.RegularPaving.SparseUnion.parent_ancOrSelf
#print axioms ProveDog.RegularPaving.SparseUnion.gaps_disj
#print axioms ProveDog.RegularPaving.SparseUnion.cl_antichain
#print axioms ProveDog.RegularPaving.SparseUnion.cl_sub
#print axioms ProveDog.RegularPaving.SparseUnion.cl_in_or_disj
#print axioms ProveDog.RegularPaving.SparseUnion.cl_cover
