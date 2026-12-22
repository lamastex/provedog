/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.SplitIfs

/-!
# The threshold paving: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.ThresholdPaving. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`Internal`, `IsLeaf`, `CondG`, `internalAt`, `internalSet`, `AncClosed`, `LeafOf`, `children`, `leavesOf`,
`InternalD`, `IsLeafD`, `leafSet`, `IsCherry`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.ThresholdPaving`,
which this module never imports. It imports the Defs layers
of ThresholdPaving, CountMap and Labels, the proof modules of CountMap and Labels (for their frozen theorems
`mass_eq_sum`, `coarsen_of_shallow`, `mass_children`, `atDepth_coarsen`, `total_coarsen`, `truncate_of_le`,
`truncate_length`, `truncate_truncate`, `truncate_eq_truncate_min`, `truncate_succ_of_lt`, `truncate_of_common`,
`enc_injective`, `enc_bounds`, `ancOrSelf_refl`, `ancOrSelf_trans` and `ancOrSelf_of_truncate_eq`, cited, never
re-proved), and narrow Mathlib.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/ThresholdPaving.lean`
(namespace `IasCert.L1MDE.ThresholdPaving`); the last three theorems (`ancOrSelf_child`, `exists_cherry_below`,
`ancClosed_erase_cherry`) are ported from `IasCert/L1MDE/Exact.lean`. The proofs are moved to Lean v4.36.0 with
`IasCert.L1MDE.Labels` and `IasCert.L1MDE.CountMap` read as the release's `ProveDog.RegularPaving.Labels` and
`ProveDog.RegularPaving.CountMap`. Every hypothesis is the statement's own. Where a proof differs from the source's:
- `truncate_of_common` is not proved here: it moved to Labels, and `leaf_unique_aux` and `leafOf_unique_aux` cite it.
- One private helper, `threshold_truncate_zero_aux` (`truncate 0 l = []`), holds the source's inline `simp [truncate]`
  step (kept first), with a direct proof from Labels' `truncate_length` second; `mass_root`, `exists_leaf`,
  `exists_leafOf` and `root_mem` use it.
- Tactics outside the imports are replaced: `by_contra` and `push_neg` (`internal_depth_lt`, `ancClosed_erase_cherry`,
  `card_leavesOf`) by case splits on `Nat.lt_or_ge` / `Nat.eq_zero_or_pos`; `set` (`shallow_leaves_mass_le`) by
  `generalize`; `norm_num` (same) by `omega`; `left` / `right` (`exists_leaf`, `exists_leafOf`) by
  `refine Or.inl ?_` / `refine Or.inr ?_`.
- Order lemmas: `lt_or_ge`, `lt_or_eq_of_le` and `le_total` (`mass_child_le`, `internal_depth_lt`, `leaf_unique_aux`,
  `leaf_unique`, `leafOf_unique_aux`, `leafOf_unique`) become `Nat.lt_or_ge` with `omega`; `le_refl`, `le_rfl`,
  `le_trans`, `lt_of_lt_of_le`, `le_of_eq` become their `Nat.` forms (`mass_append_le`, `internal_truncate`,
  `internal_parent`, `mass_eq_apply_of_depth`, `exists_leaf`, `exists_leafOf`, the two `_unique_aux`,
  `card_internalAt_mul_le`); `le_of_lt`
  (`mem_internalSet`, `mem_internalSet_iff`) becomes `show _ ≤ D by omega`; `Nat.mul_le_mul _ le_rfl`
  (`shallow_leaves_mass_le`) becomes `Nat.mul_le_mul_right`.
- Where the source left a `by omega` argument for a later rewrite to fix, the argument is given its type or the implicit
  is named: `mass_eq_zero_of_deep (u := b :: v)` (`mass_child_le`), `parent_truncate (l := l)` (`exists_leaf`,
  `exists_leafOf`), `min_eq_left (show _ ≤ _ by omega)` (the two `_unique_aux`),
  `Nat.le_div_iff_mul_le (show _ by omega)` (`card_internalSet_le`).
- `rw [...]; rfl` endings become `all_goals rfl` (`parent_truncate`, `truncate_length_cons`), so a rewrite that already
  closes its goal does not fail.
- `internal_truncate` and `internal_parent` unfold `Internal` before the term step; `shallow_leaves_mass_le` states its
  image-subset step as a `have`; `card_internalAt_mul_le` states its filter-subset step as a `have`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in: `mass_root`
  and `mass_eq_zero_of_deep` (`simp` closings, `if_pos` / `if_neg`), `mass_le_mass_truncate` (`List.take_append_drop`
  after `unfold`), `leaf_mass_le` (`not_lt`), `isLeaf_root_iff` and `isLeaf_cons_iff` (`simp` against a direct
  two-way proof), `leaf_unique_aux` and `leafOf_unique_aux` (`simp at hlt`; `min_eq_left` against `omega` on `min`),
  `leaf_cover` (`omega` on `min` against `min_eq_left`), `card_internalAt_mul_le` (`unfold total Finsupp.sum` against
  a `show` of the unfolded sum; `Nat.succ_le_of_lt`; `Finset.filter_subset _ _`), `card_internalSet_le` (`simp` against `Finset.sum_const`, `Finset.card_range`),
  `truncate_length_cons`, `mem_children` and `card_children` (`simp`, `simp_all`, `mul_comm` against `omega` and `cases`),
  `root_mem` (`simpa [truncate]`), `card_leavesOf` (`simp [h0]`), `length_parent_le`, `isLeafD_iff` and `mem_leafSet`
  (`unfold` with `simp only` against a direct two-way proof), `exists_cherry_below` (`simp at hle`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.ThresholdPaving

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step). -/
private theorem threshold_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-! ### The mass at the extreme depths -/

/-- The root holds every point. -/
theorem mass_root (c : CountMap) : mass c [] = total c := by
  rw [mass_eq_sum]
  unfold total
  apply Finsupp.sum_congr
  intro l _
  have h : truncate 0 l = [] := threshold_truncate_zero_aux l
  first
  | (simp [h]; done)
  | (show (if truncate 0 l = [] then c l else 0) = c l
     rw [if_pos h])

/-- At the finest depth, `#(u)` is the stored count. -/
theorem mass_eq_apply_of_depth (hc : AtDepth D c) {u : Label} (hu : u.length = D) : mass c u = c u := by
  unfold mass
  rw [hu, coarsen_of_shallow (fun l hl => Nat.le_of_eq (hc l hl))]

/-- Below the finest depth there are no points. -/
theorem mass_eq_zero_of_deep (hc : AtDepth D c) {u : Label} (hu : D < u.length) : mass c u = 0 := by
  rw [mass_eq_sum]
  have h : (c.sum fun l n => if truncate u.length l = u then n else 0) = c.sum fun _ _ => 0 := by
    apply Finsupp.sum_congr
    intro l hl
    have hl' : l.length = D := hc l hl
    have ht : truncate u.length l = l := truncate_of_le (by omega)
    have hne : l ≠ u := fun e => by
      rw [e] at hl'
      omega
    first
    | (simp [ht, hne]; done)
    | (show (if truncate u.length l = u then c l else 0) = 0
       rw [ht, if_neg hne])
  rw [h]
  first
  | (simp; done)
  | (unfold Finsupp.sum; simp)

/-! ### Monotonicity: `#` decreases down the tree -/

/-- A child holds at most the points of its parent. -/
theorem mass_child_le (hc : AtDepth D c) (b : Bool) (v : Label) : mass c (b :: v) ≤ mass c v := by
  rcases Nat.lt_or_ge v.length D with hv | hv
  · rw [mass_children hc hv]
    cases b <;> omega
  · rw [mass_eq_zero_of_deep (u := b :: v) hc (by show D < v.length + 1; omega)]
    exact Nat.zero_le _

/-- For a count map at depth `D`, extending a label `v` by turns `t` below it does not increase the mass:
`mass c (t ++ v) ≤ mass c v`. -/
theorem mass_append_le (hc : AtDepth D c) : ∀ t v : Label, mass c (t ++ v) ≤ mass c v
  | [], _ => Nat.le_refl _
  | x :: t, v => Nat.le_trans (mass_child_le hc x (t ++ v)) (mass_append_le hc t v)

/-- **Monotonicity.** A node holds at most the points of each of its ancestors. -/
theorem mass_le_mass_truncate (hc : AtDepth D c) (k : ℕ) (u : Label) : mass c u ≤ mass c (truncate k u) := by
  have h := mass_append_le hc (u.take (u.length - k)) (truncate k u)
  first
  | (unfold truncate at h ⊢
     rwa [List.take_append_drop] at h)
  | (have e : u.take (u.length - k) ++ truncate k u = u := by
       show u.take (u.length - k) ++ u.drop (u.length - k) = u
       rw [List.take_append_drop]
     rw [e] at h
     exact h)

/-- `S_#` is closed under taking ancestors. -/
theorem internal_truncate (hc : AtDepth D c) (k : ℕ) {u : Label} (h : Internal cap c u) :
    Internal cap c (truncate k u) := by
  unfold Internal at h ⊢
  exact Nat.lt_of_lt_of_le h (mass_le_mass_truncate hc k u)

/-- `S_#` is closed under taking the parent (Lem-Threshold, monotonicity). -/
theorem internal_parent (hc : AtDepth D c) {u : Label} (h : Internal cap c u) : Internal cap c (parent u) := by
  cases u with
  | nil => exact h
  | cons b v =>
    unfold Internal at h ⊢
    exact Nat.lt_of_lt_of_le h (mass_child_le hc b v)

/-! ### Depth -/

/-- Under (G), `S_#` contains no node of depth `D` or more. -/
theorem internal_depth_lt (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} (h : Internal cap c u) :
    u.length < D := by
  unfold Internal at h
  rcases Nat.lt_or_ge u.length D with hlt | hge
  · exact hlt
  · exfalso
    rcases Nat.lt_or_ge D u.length with hlt' | hge'
    · rw [mass_eq_zero_of_deep hc hlt'] at h
      omega
    · have heq : u.length = D := by omega
      have hg := hG u heq
      rw [mass_eq_apply_of_depth hc heq] at h
      omega

/-! ### The leaves -/

/-- Every leaf of `s*` holds at most `cap` points (Lem-Threshold, the leaves). -/
theorem leaf_mass_le {u : Label} (h : IsLeaf cap c u) : mass c u ≤ cap := by
  first
  | exact not_lt.1 h.1
  | (have h1 : ¬ cap < mass c u := h.1
     omega)

/-- The root is the leaf when it holds at most `cap` points. -/
theorem isLeaf_root_iff : IsLeaf cap c [] ↔ mass c [] ≤ cap := by
  first
  | (simp [IsLeaf, Internal]; done)
  | (constructor
     · intro h
       have h1 : ¬ cap < mass c [] := h.1
       omega
     · intro h
       refine ⟨fun h' => ?_, Or.inl rfl⟩
       have h2 : cap < mass c [] := h'
       omega)

/-- A child `b :: v` is a leaf iff `#(b :: v) <= cap < #(v)`: the companion monograph's description of the leaves. -/
theorem isLeaf_cons_iff (b : Bool) (v : Label) :
    IsLeaf cap c (b :: v) ↔ mass c (b :: v) ≤ cap ∧ cap < mass c v := by
  first
  | (simp [IsLeaf, Internal, parent]; done)
  | (constructor
     · intro h
       have h1 : ¬ cap < mass c (b :: v) := h.1
       refine ⟨by omega, ?_⟩
       rcases h.2 with h0 | hp
       · exact absurd h0 (List.cons_ne_nil b v)
       · exact hp
     · intro h
       refine ⟨fun h' => ?_, Or.inr h.2⟩
       have h2 : cap < mass c (b :: v) := h'
       have h3 := h.1
       omega)

/-- Under (G), every leaf has depth at most `D`. -/
theorem leaf_depth_le (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} (h : IsLeaf cap c u) :
    u.length ≤ D := by
  rcases h.2 with h0 | hp
  · rw [h0]
    exact Nat.zero_le _
  · have hd := internal_depth_lt hc hG hp
    cases u with
    | nil => exact Nat.zero_le _
    | cons b v =>
      change v.length < D at hd
      show v.length + 1 ≤ D
      omega

/-! ### `s*` is well defined: its leaves partition the depth-`D` cells -/

/-- The parent of the depth-`k` ancestor of `l` is its depth-`(k - 1)` ancestor. -/
theorem parent_truncate {k : ℕ} {l : Label} (hk : 0 < k) (hkl : k ≤ l.length) :
    parent (truncate k l) = truncate (k - 1) l := by
  obtain ⟨b, hb⟩ := truncate_succ_of_lt (d := k - 1) (l := l) (by omega)
  have e : k - 1 + 1 = k := by omega
  rw [e] at hb
  rw [hb]
  all_goals rfl

/-- Under (G), every depth-`D` cell lies below some leaf of `s*`: the shallowest ancestor not in `S_#`. -/
theorem exists_leaf (hc : AtDepth D c) (hG : CondG D cap c) {l : Label} (hl : l.length = D) :
    ∃ k, k ≤ D ∧ IsLeaf cap c (truncate k l) := by
  classical
  have hD : ¬ Internal cap c (truncate D l) := by
    rw [← hl, truncate_of_le (Nat.le_refl _)]
    intro h
    have := internal_depth_lt hc hG h
    omega
  have hex : ∃ k, ¬ Internal cap c (truncate k l) := ⟨D, hD⟩
  obtain ⟨k, hkD, hk, hmin⟩ : ∃ k, k ≤ D ∧ ¬ Internal cap c (truncate k l) ∧
      ∀ j < k, Internal cap c (truncate j l) :=
    ⟨Nat.find hex, Nat.find_min' hex hD, Nat.find_spec hex,
      fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  refine ⟨k, hkD, hk, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · refine Or.inl ?_
    rw [h0]
    exact threshold_truncate_zero_aux l
  · refine Or.inr ?_
    rw [parent_truncate (l := l) hpos (by omega)]
    exact hmin (k - 1) (by omega)

/-- For a count map at depth `D`, two leaves `u` and `w` of `s*` that are both ancestors-or-self of `l`
(`truncate u.length l = u`, likewise `w`), with `u` no deeper than `w`, are equal. -/
theorem leaf_unique_aux (hc : AtDepth D c) {l u w : Label} (hu : IsLeaf cap c u) (hw : IsLeaf cap c w)
    (hul : truncate u.length l = u) (hwl : truncate w.length l = w) (h : u.length ≤ w.length) : u = w := by
  have huw : truncate u.length w = u := truncate_of_common hul hwl h
  rcases Nat.lt_or_ge u.length w.length with hlt | hge
  · exfalso
    rcases hw.2 with hw0 | hwp
    · rw [hw0] at hlt
      first
      | (simp at hlt; done)
      | exact absurd hlt (Nat.not_lt_zero _)
    · apply hu.1
      have hpw : parent w = truncate (w.length - 1) w := by
        have e := parent_truncate (k := w.length) (l := w) (by omega) (Nat.le_refl _)
        rwa [truncate_of_le (p := w) (Nat.le_refl _)] at e
      have hi := internal_truncate hc u.length hwp
      first
      | rwa [hpw, truncate_truncate, min_eq_left (show u.length ≤ w.length - 1 by omega), huw] at hi
      | (have hmin : min u.length (w.length - 1) = u.length := by omega
         rwa [hpw, truncate_truncate, hmin, huw] at hi)
  · have heq : u.length = w.length := by omega
    rw [← huw, heq, truncate_of_le (p := w) (Nat.le_refl _)]

/-- No label lies below two different leaves of `s*`. -/
theorem leaf_unique (hc : AtDepth D c) {l u w : Label} (hu : IsLeaf cap c u) (hw : IsLeaf cap c w)
    (hul : truncate u.length l = u) (hwl : truncate w.length l = w) : u = w := by
  rcases Nat.lt_or_ge u.length w.length with h | h
  · exact leaf_unique_aux hc hu hw hul hwl (by omega)
  · exact (leaf_unique_aux hc hw hu hwl hul (by omega)).symm

/-- **Lem-Threshold, well-definedness.** Under (G), every depth-`D` cell lies below exactly one leaf of `s*`. -/
theorem leaf_cover (hc : AtDepth D c) (hG : CondG D cap c) {l : Label} (hl : l.length = D) :
    ∃ u, IsLeaf cap c u ∧ truncate u.length l = u ∧
      ∀ w, IsLeaf cap c w → truncate w.length l = w → w = u := by
  obtain ⟨k, hkD, hk⟩ := exists_leaf hc hG hl
  have hlen : (truncate k l).length = k := by
    rw [truncate_length]
    first
    | omega
    | exact min_eq_left (by omega)
  have hkl : truncate (truncate k l).length l = truncate k l := by
    rw [hlen]
  exact ⟨truncate k l, hk, hkl, fun w hw hwl => leaf_unique hc hw hk hwl hkl⟩

/-! ### Counting the internal nodes -/

/-- For a count map at depth `D` and `j ≤ D`, `u ∈ internalAt cap c j` exactly when `u` has depth `j` and is internal
(`Internal cap c u`). -/
theorem mem_internalAt (hc : AtDepth D c) {j : ℕ} (hj : j ≤ D) {u : Label} :
    u ∈ internalAt cap c j ↔ u.length = j ∧ Internal cap c u := by
  constructor
  · intro h
    unfold internalAt at h
    rw [Finset.mem_filter] at h
    have hlen : u.length = j := atDepth_coarsen hc hj u h.1
    refine ⟨hlen, ?_⟩
    unfold Internal mass
    rw [hlen]
    exact h.2
  · rintro ⟨hlen, hint⟩
    unfold Internal mass at hint
    rw [hlen] at hint
    unfold internalAt
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨by omega, hint⟩

/-- **The counting step.** At each depth the internal nodes are disjoint cells, each holding at least `cap + 1` of
the `total c` points. -/
theorem card_internalAt_mul_le (cap : ℕ) (c : CountMap) (j : ℕ) :
    (internalAt cap c j).card * (cap + 1) ≤ total c := by
  rw [← total_coarsen j c]
  unfold internalAt
  generalize coarsen j c = e
  first
  | unfold total Finsupp.sum
  | show _ ≤ ∑ a ∈ e.support, e a
  have h1 : (e.support.filter fun u => cap < e u).card * (cap + 1)
      ≤ ∑ u ∈ e.support.filter (fun u => cap < e u), e u := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun u hu => by
      have h := (Finset.mem_filter.1 hu).2
      first
      | exact Nat.succ_le_of_lt h
      | omega)
  have hsub : (e.support.filter fun u => cap < e u) ⊆ e.support := by
    first
    | exact Finset.filter_subset _ _
    | (intro x hx; exact (Finset.mem_filter.1 hx).1)
  exact Nat.le_trans h1 (Finset.sum_le_sum_of_subset hsub)

/-- Under (G), for a count map at depth `D`, `u ∈ internalSet cap c D` exactly when `u` is internal
(`Internal cap c u`). -/
theorem mem_internalSet (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    u ∈ internalSet cap c D ↔ Internal cap c u := by
  unfold internalSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hu⟩
    have hjD : j < D := Finset.mem_range.1 hj
    exact ((mem_internalAt hc (show j ≤ D by omega)).1 hu).2
  · intro h
    have hd := internal_depth_lt hc hG h
    exact ⟨u.length, Finset.mem_range.2 hd, (mem_internalAt hc (show u.length ≤ D by omega)).2 ⟨rfl, h⟩⟩

/-- **Lem-Threshold, the count.** `|S_#| <= D * floor(n / (cap + 1))`, with `n = total c` the sample size. -/
theorem card_internalSet_le (cap : ℕ) (c : CountMap) (D : ℕ) :
    (internalSet cap c D).card ≤ D * (total c / (cap + 1)) := by
  unfold internalSet
  calc _ ≤ ∑ j ∈ Finset.range D, (internalAt cap c j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range D, total c / (cap + 1) :=
        Finset.sum_le_sum fun j _ =>
          (Nat.le_div_iff_mul_le (show 0 < cap + 1 by omega)).2 (card_internalAt_mul_le cap c j)
    _ = D * (total c / (cap + 1)) := by
        first
        | (simp; done)
        | rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Finite binary trees as ancestor-closed sets of internal nodes -/

/-- Truncating `b :: w` to the depth of `w` gives `w`. -/
theorem truncate_length_cons (b : Bool) (w : Label) : truncate w.length (b :: w) = w := by
  first
  | (unfold truncate
     rw [List.length_cons, show w.length + 1 - w.length = 1 by omega]
     all_goals rfl)
  | (simp [truncate]; done)

/-- Every label outside an ancestor-closed `P` lies below a leaf of the tree of `P`. -/
theorem exists_leafOf {P : Label → Prop} (hP : AncClosed P) {l : Label} (hl : ¬ P l) :
    ∃ k, k ≤ l.length ∧ LeafOf P (truncate k l) := by
  classical
  have hD : ¬ P (truncate l.length l) := by
    rw [truncate_of_le (Nat.le_refl _)]
    exact hl
  have hex : ∃ k, ¬ P (truncate k l) := ⟨l.length, hD⟩
  obtain ⟨k, hkD, hk, hmin⟩ : ∃ k, k ≤ l.length ∧ ¬ P (truncate k l) ∧ ∀ j < k, P (truncate j l) :=
    ⟨Nat.find hex, Nat.find_min' hex hD, Nat.find_spec hex,
      fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  refine ⟨k, hkD, hk, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · refine Or.inl ?_
    rw [h0]
    exact threshold_truncate_zero_aux l
  · refine Or.inr ?_
    rw [parent_truncate (l := l) hpos hkD]
    exact hmin (k - 1) (by omega)

/-- For an ancestor-closed `P`, two leaves `u` and `w` of the tree of `P` that are both ancestors-or-self of `l`
(`truncate u.length l = u`, likewise `w`), with `u` no deeper than `w`, are equal. -/
theorem leafOf_unique_aux {P : Label → Prop} (hP : AncClosed P) {l u w : Label} (hu : LeafOf P u)
    (hw : LeafOf P w) (hul : truncate u.length l = u) (hwl : truncate w.length l = w)
    (h : u.length ≤ w.length) : u = w := by
  have huw : truncate u.length w = u := truncate_of_common hul hwl h
  rcases Nat.lt_or_ge u.length w.length with hlt | hge
  · exfalso
    rcases hw.2 with hw0 | hwp
    · rw [hw0] at hlt
      first
      | (simp at hlt; done)
      | exact absurd hlt (Nat.not_lt_zero _)
    · apply hu.1
      have hpw : parent w = truncate (w.length - 1) w := by
        have e := parent_truncate (k := w.length) (l := w) (by omega) (Nat.le_refl _)
        rwa [truncate_of_le (p := w) (Nat.le_refl _)] at e
      have hi := hP u.length _ hwp
      first
      | rwa [hpw, truncate_truncate, min_eq_left (show u.length ≤ w.length - 1 by omega), huw] at hi
      | (have hmin : min u.length (w.length - 1) = u.length := by omega
         rwa [hpw, truncate_truncate, hmin, huw] at hi)
  · have heq : u.length = w.length := by omega
    rw [← huw, heq, truncate_of_le (p := w) (Nat.le_refl _)]

/-- No label lies below two different leaves of an ancestor-closed tree. -/
theorem leafOf_unique {P : Label → Prop} (hP : AncClosed P) {l u w : Label} (hu : LeafOf P u)
    (hw : LeafOf P w) (hul : truncate u.length l = u) (hwl : truncate w.length l = w) : u = w := by
  rcases Nat.lt_or_ge u.length w.length with h | h
  · exact leafOf_unique_aux hP hu hw hul hwl (by omega)
  · exact (leafOf_unique_aux hP hw hu hwl hul (by omega)).symm

/-- `v ∈ children I` exactly when `v = b :: u` for some turn `b` and some `u ∈ I`. -/
theorem mem_children {I : Finset Label} {v : Label} : v ∈ children I ↔ ∃ b u, u ∈ I ∧ v = b :: u := by
  unfold children
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hv⟩
    rcases Finset.mem_insert.1 hv with h | h
    · exact ⟨false, u, hu, h⟩
    · exact ⟨true, u, hu, Finset.mem_singleton.1 h⟩
  · rintro ⟨b, u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    cases b
    · first
      | (simp; done)
      | exact Finset.mem_insert.2 (Or.inl rfl)
    · first
      | (simp; done)
      | exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))

/-- `children I` has `2 * I.card` elements. -/
theorem card_children (I : Finset Label) : (children I).card = 2 * I.card := by
  unfold children
  rw [Finset.card_biUnion]
  · have h2 : ∀ u ∈ I, ({false :: u, true :: u} : Finset Label).card = 2 := by
      intro u _
      exact Finset.card_pair (by first | (simp; done) | (intro h; cases h))
    first
    | (rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]; done)
    | (rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; omega)
  · intro x _ y _ hxy
    show Disjoint ({false :: x, true :: x} : Finset Label) {false :: y, true :: y}
    rw [Finset.disjoint_left]
    intro v hvx hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvx hvy
    rcases hvx with rfl | rfl <;> rcases hvy with h | h <;> first | (simp_all; done) | (cases h <;> exact hxy rfl)

/-- An ancestor-closed `I` that contains some label `u` contains the root `[]`. -/
theorem root_mem {I : Finset Label} (hI : AncClosed (· ∈ I)) {u : Label} (hu : u ∈ I) : [] ∈ I := by
  have h : truncate 0 u ∈ I := hI 0 u hu
  first
  | (simpa [truncate] using h)
  | (rw [threshold_truncate_zero_aux] at h; exact h)

/-- For an ancestor-closed `I`, `v ∈ leavesOf I` exactly when `v` is a leaf of the tree of `I` (`LeafOf (· ∈ I) v`). -/
theorem mem_leavesOf {I : Finset Label} (hI : AncClosed (· ∈ I)) {v : Label} :
    v ∈ leavesOf I ↔ LeafOf (· ∈ I) v := by
  unfold leavesOf LeafOf
  split_ifs with h
  · rw [Finset.mem_sdiff, mem_children]
    constructor
    · rintro ⟨⟨b, w, hw, rfl⟩, hv⟩
      exact ⟨hv, Or.inr hw⟩
    · rintro ⟨hv, h0 | hp⟩
      · first
        | exact absurd (by rw [h0]; exact h) hv
        | (subst h0; exact absurd h hv)
      · cases v with
        | nil => exact absurd h hv
        | cons b w => exact ⟨⟨b, w, hp, rfl⟩, hv⟩
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨h, Or.inl rfl⟩
    · rintro ⟨_, h0 | hp⟩
      · exact h0
      · exact absurd (root_mem hI hp) h

/-- **A binary tree with `k` internal nodes has `k + 1` leaves.** -/
theorem card_leavesOf {I : Finset Label} (hI : AncClosed (· ∈ I)) : (leavesOf I).card = I.card + 1 := by
  unfold leavesOf
  split_ifs with h
  · have hinter : children I ∩ I = I.erase [] := by
      ext v
      rw [Finset.mem_inter, Finset.mem_erase, mem_children]
      constructor
      · rintro ⟨⟨b, w, _, rfl⟩, hv⟩
        exact ⟨List.cons_ne_nil b w, hv⟩
      · rintro ⟨hne, hv⟩
        cases v with
        | nil => exact absurd rfl hne
        | cons b w =>
          refine ⟨⟨b, w, ?_, rfl⟩, hv⟩
          have hw : truncate w.length (b :: w) ∈ I := hI w.length (b :: w) hv
          simp only [truncate_length_cons] at hw
          exact hw
    have hsum := Finset.card_sdiff_add_card_inter (children I) I
    rw [hinter, Finset.card_erase_of_mem h, card_children I] at hsum
    have hpos : 0 < I.card := Finset.card_pos.2 ⟨[], h⟩
    omega
  · have h0 : I.card = 0 := by
      rcases Nat.eq_zero_or_pos I.card with h0 | hpos
      · exact h0
      · obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
        exact absurd (root_mem hI hu) h
    first
    | (simp [h0]; done)
    | (rw [h0]; rfl)

/-! ### The depth-`D` truncated threshold paving (no (G) needed) -/

/-- The parent of a label is no longer than the label: `(parent u).length ≤ u.length`. -/
theorem length_parent_le (u : Label) : (parent u).length ≤ u.length := by
  first
  | (cases u <;> simp [parent]; done)
  | (rcases u with _ | ⟨b, v⟩
     · exact Nat.le_refl _
     · show v.length ≤ v.length + 1
       omega)

/-- For a count map at depth `D`, the internal nodes `InternalD D cap c` of the depth-`D` truncated threshold paving are
closed under taking ancestors. -/
theorem ancClosed_internalD (hc : AtDepth D c) : AncClosed (InternalD D cap c) := by
  intro k u hu
  refine ⟨internal_truncate hc k hu.1, ?_⟩
  rw [truncate_length]
  have := hu.2
  omega

/-- Under (G), the truncation changes nothing: the truncated paving is `s*`. -/
theorem internalD_iff (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    InternalD D cap c u ↔ Internal cap c u :=
  ⟨And.left, fun h => ⟨h, internal_depth_lt hc hG h⟩⟩

/-- Under (G), for a count map at depth `D`, the leaves of the depth-`D` truncated threshold paving are exactly the
leaves of `s*`: `IsLeafD D cap c u ↔ IsLeaf cap c u`. -/
theorem isLeafD_iff (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    IsLeafD D cap c u ↔ IsLeaf cap c u := by
  first
  | (unfold IsLeafD LeafOf IsLeaf
     simp only [internalD_iff hc hG]
     done)
  | exact ⟨fun h => ⟨fun h' => h.1 ((internalD_iff hc hG).2 h'),
        h.2.elim Or.inl (fun hp => Or.inr ((internalD_iff hc hG).1 hp))⟩,
      fun h => ⟨fun h' => h.1 ((internalD_iff hc hG).1 h'),
        h.2.elim Or.inl (fun hp => Or.inr ((internalD_iff hc hG).2 hp))⟩⟩

/-- **Leaf cover without (G).** Every depth-`D` cell lies below exactly one leaf of the truncated paving. -/
theorem leafD_cover (hc : AtDepth D c) {l : Label} (hl : l.length = D) :
    ∃ u, IsLeafD D cap c u ∧ truncate u.length l = u ∧
      ∀ w, IsLeafD D cap c w → truncate w.length l = w → w = u := by
  have hlnot : ¬ InternalD D cap c l := fun h => by
    have := h.2
    omega
  obtain ⟨k, hk, hleaf⟩ := exists_leafOf (ancClosed_internalD hc) hlnot
  have hlen : (truncate k l).length = k := by
    rw [truncate_length]
    omega
  have hkl : truncate (truncate k l).length l = truncate k l := by
    rw [hlen]
  exact ⟨truncate k l, hleaf, hkl,
    fun w hw hwl => leafOf_unique (ancClosed_internalD hc) hw hleaf hwl hkl⟩

/-- `internalSet` is exactly the truncated `S_#`, with or without (G). -/
theorem mem_internalSet_iff (hc : AtDepth D c) {u : Label} : u ∈ internalSet cap c D ↔ InternalD D cap c u := by
  unfold internalSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hu⟩
    have hjD : j < D := Finset.mem_range.1 hj
    obtain ⟨hlen, hint⟩ := (mem_internalAt hc (show j ≤ D by omega)).1 hu
    exact ⟨hint, by omega⟩
  · rintro ⟨hint, hd⟩
    exact ⟨u.length, Finset.mem_range.2 hd, (mem_internalAt hc (show u.length ≤ D by omega)).2 ⟨rfl, hint⟩⟩

/-- For a count map at depth `D`, `internalSet cap c D` is closed under taking ancestors. -/
theorem ancClosed_internalSet (hc : AtDepth D c) : AncClosed (· ∈ internalSet cap c D) := by
  intro k u hu
  change u ∈ internalSet cap c D at hu
  show truncate k u ∈ internalSet cap c D
  rw [mem_internalSet_iff hc] at hu ⊢
  exact ancClosed_internalD hc k u hu

/-- For a count map at depth `D`, `u ∈ leafSet D cap c` exactly when `u` is a leaf of the depth-`D` truncated threshold
paving (`IsLeafD D cap c u`). -/
theorem mem_leafSet (hc : AtDepth D c) {u : Label} : u ∈ leafSet D cap c ↔ IsLeafD D cap c u := by
  unfold leafSet
  rw [mem_leavesOf (ancClosed_internalSet hc)]
  first
  | (unfold IsLeafD LeafOf
     simp only [mem_internalSet_iff hc]
     done)
  | exact ⟨fun h => ⟨fun h' => h.1 ((mem_internalSet_iff hc).2 h'),
        h.2.elim Or.inl (fun hp => Or.inr ((mem_internalSet_iff hc).1 hp))⟩,
      fun h => ⟨fun h' => h.1 ((mem_internalSet_iff hc).1 h'),
        h.2.elim Or.inl (fun hp => Or.inr ((mem_internalSet_iff hc).2 hp))⟩⟩

/-- **`|L| = 1 + |S_#|`** for the truncated paving (so for `s*` under (G)). -/
theorem card_leafSet (hc : AtDepth D c) : (leafSet D cap c).card = (internalSet cap c D).card + 1 :=
  card_leavesOf (ancClosed_internalSet hc)

/-- **The leaf bound** `|L| <= 1 + D * floor(n / (cap + 1))`, with no leaf cap and no (G). -/
theorem card_leafSet_le (hc : AtDepth D c) : (leafSet D cap c).card ≤ 1 + D * (total c / (cap + 1)) := by
  rw [card_leafSet hc]
  have := card_internalSet_le cap c D
  omega

/-- **The shallow leaves carry little mass.** The leaves of depth `< k` (`k <= D`) hold at most `2^k * cap`
points in all: at most `2^k` labels, each a leaf holding at most `cap` points. This is (M2) for the code's merge. -/
theorem shallow_leaves_mass_le (hc : AtDepth D c) {k : ℕ} (hk : k ≤ D) :
    ∑ u ∈ (leafSet D cap c).filter (fun u => u.length < k), mass c u ≤ 2 ^ k * cap := by
  generalize hs : (leafSet D cap c).filter (fun u => u.length < k) = s
  have hmass : ∀ u ∈ s, mass c u ≤ cap := by
    intro u hu
    rw [← hs, Finset.mem_filter, mem_leafSet hc] at hu
    have hnot := hu.1.1
    have hlen : u.length < k := hu.2
    rcases Nat.lt_or_ge cap (mass c u) with h | h
    · exact False.elim (hnot ⟨h, by omega⟩)
    · exact h
  have hsub : s.image enc ⊆ Finset.range (2 ^ k) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [Finset.mem_range]
    rw [← hs, Finset.mem_filter] at hu
    have hlen : u.length < k := hu.2
    have hb := (enc_bounds u).2
    have hp : 2 ^ (u.length + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard : s.card ≤ 2 ^ k := by
    rw [← Finset.card_image_of_injective s enc_injective]
    calc (s.image enc).card ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card hsub
      _ = 2 ^ k := Finset.card_range _
  calc ∑ u ∈ s, mass c u ≤ ∑ _u ∈ s, cap := Finset.sum_le_sum hmass
    _ = s.card * cap := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ k * cap := Nat.mul_le_mul_right cap hcard

/-! ### Cherries of a split set, moved from `Exact` -/

/-- Every label `x` is an ancestor-or-self of its child `b :: x`. -/
theorem ancOrSelf_child (b : Bool) (x : Label) : AncOrSelf x (b :: x) :=
  ancOrSelf_of_truncate_eq (truncate_length_cons b x)

/-- Every split node has a cherry at or below it (a deepest split node below it). -/
theorem exists_cherry_below {S : Finset Label} {v : Label} (hv : v ∈ S) : ∃ x, IsCherry S x ∧ AncOrSelf v x := by
  classical
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S.filter fun x => AncOrSelf v x) List.length
    ⟨v, Finset.mem_filter.2 ⟨hv, ancOrSelf_refl v⟩⟩
  rw [Finset.mem_filter] at hx
  have hchild : ∀ b : Bool, (b :: x) ∉ S := by
    intro b hb
    have hle := hmax (b :: x) (Finset.mem_filter.2 ⟨hb, ancOrSelf_trans hx.2 (ancOrSelf_child b x)⟩)
    first
    | (simp at hle; done)
    | (have hle' : x.length + 1 ≤ x.length := hle
       omega)
  exact ⟨x, ⟨hx.1, hchild false, hchild true⟩, hx.2⟩

/-- Merging a cherry keeps the split set ancestor-closed. -/
theorem ancClosed_erase_cherry {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label} (hu : IsCherry S u) :
    AncClosed (· ∈ S.erase u) := by
  intro j v hv
  change v ∈ S.erase u at hv
  show truncate j v ∈ S.erase u
  rw [Finset.mem_erase] at hv ⊢
  refine ⟨fun h => ?_, hI j v hv.2⟩
  -- `truncate j v = u` with `v ≠ u` would put a child of `u` in `S`
  have hlen : (truncate j v).length = u.length := by rw [h]
  have hu' : truncate u.length v = u := by
    rw [← hlen, truncate_length, ← truncate_eq_truncate_min, h]
  have hlt : u.length < v.length := by
    rcases Nat.lt_or_ge u.length v.length with hlt | hge
    · exact hlt
    · exfalso
      apply hv.1
      rw [← hu', truncate_of_le (show v.length ≤ u.length by omega)]
  obtain ⟨b, hb⟩ := truncate_succ_of_lt (d := u.length) hlt
  have hS := hI (u.length + 1) v hv.2
  change truncate (u.length + 1) v ∈ S at hS
  rw [hb, hu'] at hS
  cases b
  · exact hu.2.1 hS
  · exact hu.2.2 hS

end ProveDog.RegularPaving.ThresholdPaving

#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_root
#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_eq_apply_of_depth
#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_eq_zero_of_deep
#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_child_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_append_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.mass_le_mass_truncate
#print axioms ProveDog.RegularPaving.ThresholdPaving.internal_truncate
#print axioms ProveDog.RegularPaving.ThresholdPaving.internal_parent
#print axioms ProveDog.RegularPaving.ThresholdPaving.internal_depth_lt
#print axioms ProveDog.RegularPaving.ThresholdPaving.leaf_mass_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.isLeaf_root_iff
#print axioms ProveDog.RegularPaving.ThresholdPaving.isLeaf_cons_iff
#print axioms ProveDog.RegularPaving.ThresholdPaving.leaf_depth_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.parent_truncate
#print axioms ProveDog.RegularPaving.ThresholdPaving.exists_leaf
#print axioms ProveDog.RegularPaving.ThresholdPaving.leaf_unique_aux
#print axioms ProveDog.RegularPaving.ThresholdPaving.leaf_unique
#print axioms ProveDog.RegularPaving.ThresholdPaving.leaf_cover
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_internalAt
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_internalAt_mul_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_internalSet
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_internalSet_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.truncate_length_cons
#print axioms ProveDog.RegularPaving.ThresholdPaving.exists_leafOf
#print axioms ProveDog.RegularPaving.ThresholdPaving.leafOf_unique_aux
#print axioms ProveDog.RegularPaving.ThresholdPaving.leafOf_unique
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_children
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_children
#print axioms ProveDog.RegularPaving.ThresholdPaving.root_mem
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_leavesOf
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_leavesOf
#print axioms ProveDog.RegularPaving.ThresholdPaving.length_parent_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.ancClosed_internalD
#print axioms ProveDog.RegularPaving.ThresholdPaving.internalD_iff
#print axioms ProveDog.RegularPaving.ThresholdPaving.isLeafD_iff
#print axioms ProveDog.RegularPaving.ThresholdPaving.leafD_cover
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_internalSet_iff
#print axioms ProveDog.RegularPaving.ThresholdPaving.ancClosed_internalSet
#print axioms ProveDog.RegularPaving.ThresholdPaving.mem_leafSet
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_leafSet
#print axioms ProveDog.RegularPaving.ThresholdPaving.card_leafSet_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.shallow_leaves_mass_le
#print axioms ProveDog.RegularPaving.ThresholdPaving.ancOrSelf_child
#print axioms ProveDog.RegularPaving.ThresholdPaving.exists_cherry_below
#print axioms ProveDog.RegularPaving.ThresholdPaving.ancClosed_erase_cherry
