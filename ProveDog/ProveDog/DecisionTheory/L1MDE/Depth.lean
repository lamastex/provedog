/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Lem-Depth, the depth chosen by (G) does not change the estimate: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Depth. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`gDepth`, the (G)-depth, and `seqHist`, the sequential merged histogram) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Depth`, which
this module never imports. It imports the Statements layer's own Defs layers (Depth, Exact, DSSC, ThresholdPaving,
CountMap and Labels); the proof modules of Exact (for `lem_seb`), ThresholdPaving (for `mass_le_mass_truncate`,
`mem_internalSet_iff`, `mass_eq_apply_of_depth` and `mem_leafSet`), CountMap (for `coarsen_coarsen`, `atDepth_coarsen`
and `total_coarsen`) and Labels (for `truncate_length`, `truncate_truncate`, `enc_bounds` and `enc_injective`), cited
under their frozen Statements names, never re-proved; and exactly the Mathlib files of the Statements layer (no tactic
file: every tactic used here is Lean core's). No theorem of DSSC is cited (only its definitions `InSet` and `yCount`,
from its Defs layer), so DSSC's proof module is not imported.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/Depth.lean`
(namespace `ProveDog.L1MDE.Depth`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact` and `IasCert.L1MDE.DSSC` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.Exact` and `ProveDog.DecisionTheory.L1MDE.DSSC`. The source's two definitions are in the
Defs layer. The statements are unchanged and in the Statements layer's order. Every hypothesis is the statement's own.
The Statements layer names no deprecated alias, so none is added. Where a proof differs from the source's:
- Four private helpers. `depth_ite_pos_aux` and `depth_ite_neg_aux` stand for core's deprecated `if_pos` / `if_neg`
  (as DSSCConditions' green `if` helpers); `depth_sum_map_aux` re-proves, by induction on the list with `List.map_cons`
  and `List.sum_cons`, the source's `List.map_map` and `List.map_congr_left` step of `yCount_truncate`;
  `depth_card_image_le_aux` re-proves Mathlib's `Finset.card_image_le` by induction on the size of the source set
  (`card_support_coarsen_mono`). Each is used only behind the source's step, in a `first`.
- Tactics outside the imports are replaced: `by_contra` (`condG_iff_gDepth_le`, both directions) by case splits on
  `Nat.lt_or_ge` closed by `exfalso` and `omega`.
- Order lemmas on `ℕ`: `lt_or_eq_of_le` (`condG_iff_gDepth_le`) becomes `Nat.lt_or_ge` with `omega`; `le_rfl`
  (`condG_gDepth`) becomes `Nat.le_refl`; `le_trans` (`leaf_mass_coarsen`, `roundCounts_truncate`) becomes
  `Nat.le_trans`; `le_antisymm` (`exists_leaf_length_eq_gDepth`, first alternative) becomes `Nat.le_antisymm`.
- Where the source left a `by omega` argument for a later rewrite to fix, the implicit is named and the argument typed:
  `mass_eq_apply_of_depth (u := u) hc (show u.length = M by omega)` (`condG_iff_gDepth_le`); `le_gDepth`'s third
  argument is `(show u.length < M by omega)` there.
- Where the source let unification through `Internal` fix an implicit, the fact is typed first: `hmem`
  (`le_gDepth`, now a tactic proof), `hp1 : cap < mass c (parent u)` (`leaf_length_le_gDepth`),
  `hv1 : cap < mass c v` (`exists_leaf_length_eq_gDepth`, second alternative).
- `seqHist_coarsen` states the two-way membership as a `have` (`key`) before the set equality;
  `card_support_coarsen_mono` and `card_support_le_pow` state the source's `calc` steps as `have`s.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `mass_coarsen`, `ancOrSelf_truncate_iff` and `card_support_coarsen_mono` (`min_eq_left` against `omega` on `min`);
  `le_gDepth` (`Finset.le_sup (f := ...)` against the same after `unfold gDepth`); `gDepth_eq_zero_iff` (the source's
  `Nat.le_zero` and `List.eq_nil_of_length_eq_zero` against `condG_iff_gDepth_le` at `0` as a `have`, a case split on
  the label and `omega`); `exists_leaf_length_eq_gDepth` (the source's `Finset.eq_empty_or_nonempty`, `simp` on `∅`,
  `List.length_cons` and `Nat.le_antisymm` against a case split on `Nat.eq_zero_or_pos` of the card with
  `Finset.card_pos`, a `show` of the unfolded length and `omega`); `seqHist_coarsen` (`Set.ext` against `funext` with
  `propext`); `yCount_truncate` (the source's `List.map_map`, `congr 1`, `List.map_congr_left` and `simp` closings
  against `depth_sum_map_aux` with the `if` helpers); `card_support_coarsen_mono` (`unfold coarsen relabel` with
  `Finsupp.mapDomain_support` against `Finsupp.mapDomain_support` alone; `Finset.card_image_le` against
  `depth_card_image_le_aux`); `card_support_le_total` (the source's `unfold total Finsupp.sum`,
  `Finset.card_eq_sum_ones` and `Nat.one_le_iff_ne_zero` against the sum as `rfl`, `Finset.sum_le_sum`,
  `Finset.sum_const` and `smul_eq_mul`); `card_support_le_pow` (the source's `Finset.Ico` with `Finset.mem_Ico` and
  `Nat.card_Ico` against `Finset.card_le_card_of_injOn` into `Finset.range (2 ^ D)` along `enc u - 2 ^ D`);
  `card_occupied_le` (`le_min` against `omega` on `min`).
- `#print axioms` lines follow `end`, with full names, one for every theorem, in the Statements layer's order.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Depth

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.DSSC

/-! ### Helpers (private to this proof module) -/

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`). -/
private theorem depth_ite_pos_aux {c : Prop} {ic : Decidable c} {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`). -/
private theorem depth_ite_neg_aux {c : Prop} {ic : Decidable c} {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ic with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-- Mapping the records through `g` before summing `F` over them changes nothing when `F (g r) = F r` for every
record (the source's `List.map_map` and `List.map_congr_left` step of `yCount_truncate`, re-proved by induction on the
list). -/
private theorem depth_sum_map_aux (F : Label × ℕ → ℕ) (g : Label × ℕ → Label × ℕ) (hFg : ∀ r, F (g r) = F r) :
    ∀ recs : List (Label × ℕ), ((recs.map g).map F).sum = (recs.map F).sum
  | [] => rfl
  | r :: rs => by
    first
    | (rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hFg r,
         depth_sum_map_aux F g hFg rs]; done)
    | (simp only [List.map_cons, List.sum_cons, hFg r, depth_sum_map_aux F g hFg rs]; done)

/-- An image has at most as many elements as its source (Mathlib's `Finset.card_image_le`, re-proved by induction on
the size of the source). -/
private theorem depth_card_image_le_aux (f : Label → Label) :
    ∀ (n : ℕ) (s : Finset Label), s.card = n → (s.image f).card ≤ s.card
  | 0, s, hn => by
    rcases Nat.eq_zero_or_pos (s.image f).card with h0 | hpos
    · omega
    · exfalso
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      obtain ⟨a, ha, -⟩ := Finset.mem_image.1 hx
      have h1 : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
      omega
  | n + 1, s, hn => by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    have hfa : f a ∈ s.image f := Finset.mem_image.2 ⟨a, ha, rfl⟩
    have hsub : (s.image f).erase (f a) ⊆ (s.erase a).image f := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := Finset.mem_erase.1 hx
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 hxs
      have hba : b ≠ a := fun h => hxa (by rw [← hbx, h])
      exact Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, hbx⟩
    have h1 := Finset.card_le_card hsub
    have h3 := Finset.card_erase_of_mem hfa
    have h4 := Finset.card_erase_of_mem ha
    have h2 := depth_card_image_le_aux f n (s.erase a) (by omega)
    have h5 : 0 < (s.image f).card := Finset.card_pos.2 ⟨f a, hfa⟩
    omega

/-! ### Counts at a coarser depth -/

/-- Coarsening to depth `d` keeps the count of every node of depth at most `d`. -/
theorem mass_coarsen (d : ℕ) (c : CountMap) {u : Label} (hu : u.length ≤ d) :
    mass (coarsen d c) u = mass c u := by
  unfold mass
  first
  | (rw [coarsen_coarsen, min_eq_left hu]; done)
  | (have hmin : min u.length d = u.length := by omega
     rw [coarsen_coarsen, hmin])

/-- (G) at depth `d`, on the depth-`d` counts, is the bound `#(u) <= cap` for every node of depth `d`. -/
theorem condG_coarsen_iff {cap : ℕ} (d : ℕ) (c : CountMap) :
    CondG d cap (coarsen d c) ↔ ∀ u : Label, u.length = d → mass c u ≤ cap := by
  constructor
  · intro h u hu
    have e : mass c u = coarsen d c u := by
      unfold mass
      rw [hu]
    rw [e]
    exact h u hu
  · intro h u hu
    have e : mass c u = coarsen d c u := by
      unfold mass
      rw [hu]
    rw [← e]
    exact h u hu

/-- **(G) is monotone in the depth** (Lem-Threshold (iii)). With no assumption of (G) anywhere: (G) at `D'`, on the
depth-`D'` counts, implies (G) at every `D >= D'`, on the depth-`D` counts. A depth-`D` node holds at most the points of
its depth-`D'` ancestor (`mass_le_mass_truncate`). This is the monotonicity step 3 of the two-pass count uses when (G)
fails at `D_0`. -/
theorem condG_mono {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D' D : ℕ} (hD : D' ≤ D)
    (h : CondG D' cap (coarsen D' c)) : CondG D cap (coarsen D c) := by
  rw [condG_coarsen_iff] at h
  rw [condG_coarsen_iff]
  intro u hu
  have hlen : (truncate D' u).length = D' := by
    rw [truncate_length]
    omega
  have h1 := h (truncate D' u) hlen
  have h2 := mass_le_mass_truncate hc D' u
  omega

/-! ### The (G)-depth -/

theorem le_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {u : Label} (hint : cap < mass c u)
    (hu : u.length < M) : u.length + 1 ≤ gDepth cap c M := by
  have hmem : u ∈ internalSet cap c M := (mem_internalSet_iff hc).2 ⟨hint, hu⟩
  first
  | exact Finset.le_sup (f := fun u : Label => u.length + 1) hmem
  | (unfold gDepth
     exact Finset.le_sup (f := fun u : Label => u.length + 1) hmem)

/-- The (G)-depth is at most the finest depth. -/
theorem gDepth_le {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) : gDepth cap c M ≤ M := by
  unfold gDepth
  apply Finset.sup_le
  intro u hu
  have h := ((mem_internalSet_iff hc).1 hu).2
  show u.length + 1 ≤ M
  omega

/-- **Lem-Depth (i).** Under (G) at the finest depth `M`, (G) holds at `D <= M` exactly when `D` is at least the
(G)-depth. -/
theorem condG_iff_gDepth_le {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) {D : ℕ}
    (hDM : D ≤ M) : CondG D cap (coarsen D c) ↔ gDepth cap c M ≤ D := by
  rw [condG_coarsen_iff]
  constructor
  · intro h
    unfold gDepth
    apply Finset.sup_le
    intro u hu
    show u.length + 1 ≤ D
    have hint : cap < mass c u := ((mem_internalSet_iff hc).1 hu).1
    rcases Nat.lt_or_ge D (u.length + 1) with hlt | hge
    · exfalso
      have hlen : (truncate D u).length = D := by
        rw [truncate_length]
        omega
      have h1 := h (truncate D u) hlen
      have h2 := mass_le_mass_truncate hc D u
      omega
    · omega
  · intro h u hu
    rcases Nat.lt_or_ge D M with hlt | hge
    · rcases Nat.lt_or_ge cap (mass c u) with hgt | hle
      · exfalso
        have hle' := le_gDepth hc hgt (show u.length < M by omega)
        omega
      · omega
    · rw [mass_eq_apply_of_depth (u := u) hc (show u.length = M by omega)]
      exact hG u (show u.length = M by omega)

/-- (G) holds at the (G)-depth. -/
theorem condG_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) :
    CondG (gDepth cap c M) cap (coarsen (gDepth cap c M) c) :=
  (condG_iff_gDepth_le hc hG (gDepth_le hc)).2 (Nat.le_refl _)

/-- The (G)-depth is `0` exactly when the root holds at most `cap` points. -/
theorem gDepth_eq_zero_iff {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) :
    gDepth cap c M = 0 ↔ mass c [] ≤ cap := by
  first
  | (rw [← Nat.le_zero, ← condG_iff_gDepth_le hc hG (Nat.zero_le M), condG_coarsen_iff]
     constructor
     · intro h
       exact h [] rfl
     · intro h u hu
       rw [List.eq_nil_of_length_eq_zero hu]
       exact h)
  | (have key := condG_iff_gDepth_le hc hG (Nat.zero_le M)
     rw [condG_coarsen_iff] at key
     constructor
     · intro h
       exact key.2 (show gDepth cap c M ≤ 0 by omega) [] rfl
     · intro h
       have h0 : gDepth cap c M ≤ 0 := key.1 (fun u hu => by
         rcases u with _ | ⟨b, v⟩
         · exact h
         · exfalso
           have h1 : v.length + 1 = 0 := hu
           omega)
       omega)

/-! ### The paving does not depend on the depth past the (G)-depth -/

/-- **Lem-Depth (ii), the internal nodes.** For `gDepth <= D <= M`, the internal nodes of the threshold paving
computed from the depth-`D` counts are those computed from the depth-`M` counts. -/
theorem internalSet_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (hDM : D ≤ M) : internalSet cap (coarsen D c) D = internalSet cap c M := by
  ext u
  rw [mem_internalSet_iff (atDepth_coarsen hc hDM), mem_internalSet_iff hc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : cap < mass (coarsen D c) u := h1
    rw [mass_coarsen D c (u := u) (by omega)] at h1'
    exact ⟨h1', by omega⟩
  · rintro ⟨h1, h2⟩
    have h1' : cap < mass c u := h1
    have hle := le_gDepth hc h1' h2
    refine ⟨?_, by omega⟩
    show cap < mass (coarsen D c) u
    rw [mass_coarsen D c (u := u) (by omega)]
    exact h1'

/-- **Lem-Depth (ii).** For `gDepth <= D <= M`, the threshold paving computed at depth `D` is the one computed at
depth `M`: `s*_D = s*`. -/
theorem leafSet_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (hDM : D ≤ M) : leafSet D cap (coarsen D c) = leafSet M cap c := by
  unfold leafSet
  rw [internalSet_coarsen hc hgD hDM]

/-- Every leaf of `s*` has depth at most the (G)-depth. -/
theorem leaf_length_le_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {u : Label}
    (hu : u ∈ leafSet M cap c) : u.length ≤ gDepth cap c M := by
  rw [mem_leafSet hc] at hu
  rcases hu.2 with h0 | hp
  · rw [h0]
    exact Nat.zero_le _
  · have hp1 : cap < mass c (parent u) := hp.1
    have hle := le_gDepth hc hp1 hp.2
    cases u with
    | nil => exact Nat.zero_le _
    | cons b v =>
      show v.length + 1 ≤ gDepth cap c M
      exact hle

/-- **The deepest leaves of `s*` have depth exactly the (G)-depth** (Lem-Depth (i)-(ii)). Some leaf of `s*` has depth
`gDepth`: the root when no node of depth `< M` is over-full (`gDepth = 0`), and otherwise a child of a deepest over-full
node `v` of depth `< M` (`gDepth = |v| + 1`), which is not in `S_#` since it is deeper than `v`. With
`leaf_length_le_gDepth`, `gDepth` is the largest leaf depth. -/
theorem exists_leaf_length_eq_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) :
    ∃ u ∈ leafSet M cap c, u.length = gDepth cap c M := by
  first
  | (rcases Finset.eq_empty_or_nonempty (internalSet cap c M) with h0 | hne
     · refine ⟨[], ?_, ?_⟩
       · rw [mem_leafSet hc]
         refine ⟨fun h => ?_, Or.inl rfl⟩
         have hmem : ([] : Label) ∈ internalSet cap c M := (mem_internalSet_iff hc).2 h
         rw [h0] at hmem
         simp at hmem
       · have hg : gDepth cap c M = 0 := by
           apply Nat.le_zero.1
           unfold gDepth
           apply Finset.sup_le
           intro u hu
           rw [h0] at hu
           simp at hu
         exact hg.symm
     · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (internalSet cap c M) (fun u : Label => u.length) hne
       have hvI : InternalD M cap c v := (mem_internalSet_iff hc).1 hv
       refine ⟨false :: v, ?_, ?_⟩
       · rw [mem_leafSet hc]
         refine ⟨fun h => ?_, Or.inr hvI⟩
         have h1 : (false :: v).length ≤ v.length := hmax _ ((mem_internalSet_iff hc).2 h)
         rw [List.length_cons] at h1
         omega
       · rw [List.length_cons]
         apply Nat.le_antisymm
         · exact le_gDepth hc hvI.1 hvI.2
         · unfold gDepth
           apply Finset.sup_le
           intro u hu
           have h2 : u.length ≤ v.length := hmax u hu
           show u.length + 1 ≤ v.length + 1
           omega)
  | (rcases Nat.eq_zero_or_pos (internalSet cap c M).card with h0 | hpos
     · have hnot : ∀ x, x ∉ internalSet cap c M := fun x hx => by
         have h1 : 0 < (internalSet cap c M).card := Finset.card_pos.2 ⟨x, hx⟩
         omega
       refine ⟨[], ?_, ?_⟩
       · rw [mem_leafSet hc]
         exact ⟨fun h => hnot [] ((mem_internalSet_iff hc).2 h), Or.inl rfl⟩
       · have hle : gDepth cap c M ≤ 0 := by
           unfold gDepth
           apply Finset.sup_le
           intro u hu
           exact absurd hu (hnot u)
         have hg : gDepth cap c M = 0 := by omega
         exact hg.symm
     · obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
       obtain ⟨v, hv, hmax⟩ :=
         Finset.exists_max_image (internalSet cap c M) (fun u : Label => u.length) ⟨w, hw⟩
       have hvI : InternalD M cap c v := (mem_internalSet_iff hc).1 hv
       have hv1 : cap < mass c v := hvI.1
       refine ⟨false :: v, ?_, ?_⟩
       · rw [mem_leafSet hc]
         refine ⟨fun h => ?_, Or.inr hvI⟩
         have h1 : (false :: v).length ≤ v.length := hmax _ ((mem_internalSet_iff hc).2 h)
         have h1' : v.length + 1 ≤ v.length := h1
         omega
       · have hle := le_gDepth hc hv1 hvI.2
         have hge : gDepth cap c M ≤ v.length + 1 := by
           unfold gDepth
           apply Finset.sup_le
           intro u hu
           have h2 : u.length ≤ v.length := hmax u hu
           show u.length + 1 ≤ v.length + 1
           omega
         show v.length + 1 = gDepth cap c M
         omega)

/-! ### The counts do not depend on the depth past the (G)-depth -/

/-- **Lem-Depth (iii), the leaf of a point.** For a node `l` of depth at most `D`, a label lies below `l` exactly when
its depth-`D` label does. With `l` a leaf of `s*` (depth at most `gDepth <= D`), a point's leaf is the same whether it
is labelled at `D` or at any deeper depth. -/
theorem ancOrSelf_truncate_iff {D : ℕ} {l x : Label} (hl : l.length ≤ D) :
    AncOrSelf l (truncate D x) ↔ AncOrSelf l x := by
  unfold AncOrSelf
  first
  | rw [truncate_truncate, min_eq_left hl, truncate_length]
  | (have hmin : min l.length D = l.length := by omega
     rw [truncate_truncate, hmin, truncate_length])
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

/-- **Lem-Depth (iii), the counts.** Every leaf of `s*` holds the same number of points (training or validation)
counted at every depth `D` with `gDepth <= D <= M`: the leaf counts `kappa*` are the same (the round counts are
`roundCounts_truncate`'s, under every cell a node of `s*`). -/
theorem leaf_mass_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (v : CountMap) {u : Label} (hu : u ∈ leafSet M cap c) : mass (coarsen D v) u = mass v u :=
  mass_coarsen D v (Nat.le_trans (leaf_length_le_gDepth hc hu) hgD)

/-! ### Lem-Depth (iii): the sequential specification does not depend on the depth past the (G)-depth

The sequential run at depth `D` reads the training counts `coarsen D c` and the validation records labelled at `D`
(their depth-`M` labels truncated to `D`, which is labelling the points at `D`, `CountMap.coarsen_countOf`). The
sequential merged histogram `seqHist` is in the Defs layer. -/

/-- **Lem-Depth (iii), the merged histogram's split set.** For `gDepth <= D <= M`, a terminal run of SEBTreeMC on the
depth-`D` counts and a terminal run on the depth-`M` counts (any leaf caps above `D * floor(n' / (cap + 1))` and
`M * floor(n' / (cap + 1))`, any tie-breaking) stop at the same split set, `S_#` (Lem-SEB with Lem-Depth (ii)). -/
theorem seb_terminal_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) {D : ℕ}
    (hgD : gDepth cap c M ≤ D) (hDM : D ≤ M) {mD mM kD kM : ℕ} {SD SM : Finset Label}
    (hmD : D * (total c / (cap + 1)) < mD) (hmM : M * (total c / (cap + 1)) < mM)
    (hrD : ReachIn D cap mD (coarsen D c) kD SD) (hstopD : ¬ ∃ S', SEBStep D cap mD (coarsen D c) SD S')
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S') : SD = SM := by
  have hcD : AtDepth D (coarsen D c) := atDepth_coarsen hc hDM
  have hGD : CondG D cap (coarsen D c) := (condG_iff_gDepth_le hc hG hDM).2 hgD
  have hmD' : D * (total (coarsen D c) / (cap + 1)) < mD := by
    rw [total_coarsen]
    exact hmD
  calc SD = internalSet cap (coarsen D c) D := ((lem_seb hcD hGD hmD' hrD).2).1 hstopD
    _ = internalSet cap c M := internalSet_coarsen hc hgD hDM
    _ = SM := (((lem_seb hc hG hmM hrM).2).1 hstopM).symm

/-- **Lem-Depth (iii), the merged histogram.** For `gDepth <= D <= M`, the sequential merged histogram computed from
the depth-`D` counts, its point-holding leaves and every leaf count, is the one computed from the depth-`M` counts. -/
theorem seqHist_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) {D : ℕ}
    (hgD : gDepth cap c M ≤ D) (hDM : D ≤ M) {mD mM kD kM : ℕ} {SD SM : Finset Label}
    (hmD : D * (total c / (cap + 1)) < mD) (hmM : M * (total c / (cap + 1)) < mM)
    (hrD : ReachIn D cap mD (coarsen D c) kD SD) (hstopD : ¬ ∃ S', SEBStep D cap mD (coarsen D c) SD S')
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S') :
    seqHist (coarsen D c) SD = seqHist c SM := by
  have hS : SD = SM := seb_terminal_coarsen hc hG hgD hDM hmD hmM hrD hstopD hrM hstopM
  have hSM : SM = internalSet cap c M := ((lem_seb hc hG hmM hrM).2).1 hstopM
  have hcount : ∀ u ∈ leavesOf SM, mass (coarsen D c) u = mass c u := by
    intro u hu
    rw [hSM] at hu
    exact leaf_mass_coarsen hc hgD c hu
  rw [hS]
  have key : ∀ r : Label × ℕ, r ∈ seqHist (coarsen D c) SM ↔ r ∈ seqHist c SM := by
    intro r
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hcount r.1 h1] at h2 h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← hcount r.1 h1] at h2 h3
      exact ⟨h1, h2, h3⟩
  first
  | exact Set.ext key
  | exact funext fun r => propext (key r)

/-- **Lem-Depth (iii), a validation point's set.** When every cell has depth at most `D`, a record lies in the
Yatracos set `A_{θ,ϑ}` (below a cell where `f_θ` exceeds `f_ϑ`) exactly when its depth-`D` label does. -/
theorem inSet_truncate {ι : Type*} {cells : List Label} {D : ℕ} (hcells : ∀ x ∈ cells, x.length ≤ D)
    (f : ι → Label → ℝ) (θ ϑ : ι) (v : Label) :
    InSet cells f θ ϑ (truncate D v) ↔ InSet cells f θ ϑ v := by
  unfold InSet
  constructor
  · rintro ⟨x, hx, hxv, hf⟩
    exact ⟨x, hx, (ancOrSelf_truncate_iff (hcells x hx)).1 hxv, hf⟩
  · rintro ⟨x, hx, hxv, hf⟩
    exact ⟨x, hx, (ancOrSelf_truncate_iff (hcells x hx)).2 hxv, hf⟩

/-- **Lem-Depth (iii), the counts.** When every cell has depth at most `D`, labelling the validation records at depth
`D` (truncating their labels) leaves every count `N_{θ,ϑ}` unchanged. -/
theorem yCount_truncate {ι : Type*} {cells : List Label} {D : ℕ} (hcells : ∀ x ∈ cells, x.length ≤ D)
    (f : ι → Label → ℝ) (θ ϑ : ι) (recs : List (Label × ℕ)) :
    yCount cells f θ ϑ (recs.map fun r => (truncate D r.1, r.2)) = yCount cells f θ ϑ recs := by
  unfold yCount
  first
  | (rw [List.map_map]
     congr 1
     apply List.map_congr_left
     intro r _
     by_cases h : InSet cells f θ ϑ r.1
     · have h' : InSet cells f θ ϑ (truncate D r.1) := (inSet_truncate hcells f θ ϑ r.1).2 h
       first
       | (simp only [Function.comp_apply, if_pos h, if_pos h']; done)
       | (simp [h, h']; done)
     · have h' : ¬ InSet cells f θ ϑ (truncate D r.1) := fun h'' => h ((inSet_truncate hcells f θ ϑ r.1).1 h'')
       first
       | (simp only [Function.comp_apply, if_neg h, if_neg h']; done)
       | (simp [h, h']; done))
  | (refine depth_sum_map_aux _ _ (fun r => ?_) recs
     by_cases h : InSet cells f θ ϑ r.1
     · have h' : InSet cells f θ ϑ (truncate D r.1) := (inSet_truncate hcells f θ ϑ r.1).2 h
       exact (depth_ite_pos_aux h').trans (depth_ite_pos_aux h).symm
     · have h' : ¬ InSet cells f θ ϑ (truncate D r.1) := fun h'' => h ((inSet_truncate hcells f θ ϑ r.1).1 h'')
       exact (depth_ite_neg_aux h').trans (depth_ite_neg_aux h).symm)

/-- **Lem-Depth (iii), every round count.** For `gDepth <= D`, when every cell of every round is a node of `s*` (at or
above one of its leaves), the count oracle over the validation records labelled at depth `D` is the one over the
records labelled at the finest depth. -/
theorem roundCounts_truncate {R ι : Type*} {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ}
    (hgD : gDepth cap c M ≤ D) (cells : R → List Label) (f : R → ι → Label → ℝ) (recs : List (Label × ℕ))
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u) :
    (fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ (recs.map fun r => (truncate D r.1, r.2))) =
      fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ recs := by
  funext Θ θ ϑ
  apply yCount_truncate
  intro x hx
  obtain ⟨u, hu, hxu⟩ := hcell Θ x hx
  exact Nat.le_trans hxu.1 (Nat.le_trans (leaf_length_le_gDepth hc hu) hgD)

/-- **Lem-Depth (iii).** For `gDepth <= D <= M`, the sequential run at depth `D` (training counts `coarsen D c`,
validation records labelled at `D`, a terminal run `SD` of SEBTreeMC) and the sequential run at the finest depth `M`
(a terminal run `SM`) give every selection procedure the same inputs, the merged histogram with every leaf count and
every round count, hence the same output: the path, its arc lengths, the gap search's rounds and settling tests, the
scores and the estimate are such functions ((X7), as in `ThmExact`). The cells of every round are nodes of `s*`
(`hcell`; the states on the backtrack path from `s*`, Lem-Backtrack). -/
theorem depth_invariant {R ι β : Type*} {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c)
    {D : ℕ} (hgD : gDepth cap c M ≤ D) (hDM : D ≤ M) {mD mM kD kM : ℕ} {SD SM : Finset Label}
    (hmD : D * (total c / (cap + 1)) < mD) (hmM : M * (total c / (cap + 1)) < mM)
    (hrD : ReachIn D cap mD (coarsen D c) kD SD) (hstopD : ¬ ∃ S', SEBStep D cap mD (coarsen D c) SD S')
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (recs : List (Label × ℕ))
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    search (seqHist (coarsen D c) SD)
        (fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ (recs.map fun r => (truncate D r.1, r.2))) =
      search (seqHist c SM) (fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ recs) := by
  rw [seqHist_coarsen hc hG hgD hDM hmD hmM hrD hstopD hrM hstopM]
  exact congrArg (search (seqHist c SM)) (roundCounts_truncate hc hgD cells f recs hcell)

/-! ### Rmk-GDepth (b): the occupied cells -/

/-- The number of occupied depth-`D` cells is non-decreasing in `D`. -/
theorem card_support_coarsen_mono (c : CountMap) {D D' : ℕ} (h : D ≤ D') :
    (coarsen D c).support.card ≤ (coarsen D' c).support.card := by
  have e : coarsen D c = coarsen D (coarsen D' c) := by
    first
    | (rw [coarsen_coarsen, min_eq_left h]; done)
    | (have hmin : min D D' = D := by omega
       rw [coarsen_coarsen, hmin])
  rw [e]
  have hsub : (coarsen D (coarsen D' c)).support ⊆ (coarsen D' c).support.image (truncate D) := by
    first
    | (unfold coarsen relabel
       exact Finsupp.mapDomain_support)
    | exact Finsupp.mapDomain_support
  have himg : ((coarsen D' c).support.image (truncate D)).card ≤ (coarsen D' c).support.card := by
    first
    | exact Finset.card_image_le
    | exact depth_card_image_le_aux (truncate D) _ _ rfl
  exact Nat.le_trans (Finset.card_le_card hsub) himg

/-- Every occupied cell holds at least one point: at most `n'` occupied cells. -/
theorem card_support_le_total (c : CountMap) : c.support.card ≤ total c := by
  first
  | (unfold total Finsupp.sum
     rw [Finset.card_eq_sum_ones]
     exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hl))
  | (have hsum : total c = ∑ l ∈ c.support, c l := by
       first
       | rfl
       | (unfold total Finsupp.sum
          all_goals rfl)
     have h1 : ∑ _l ∈ c.support, (1 : ℕ) ≤ ∑ l ∈ c.support, c l :=
       Finset.sum_le_sum fun l hl => by
         have h := Finsupp.mem_support_iff.1 hl
         omega
     have h2 : ∑ _l ∈ c.support, (1 : ℕ) = c.support.card := by
       rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
     rw [hsum]
     exact Nat.le_trans (Nat.le_of_eq h2.symm) h1)

/-- At most `2^D` cells of depth `D`. -/
theorem card_support_le_pow {D : ℕ} {c : CountMap} (hc : AtDepth D c) : c.support.card ≤ 2 ^ D := by
  first
  | (rw [← Finset.card_image_of_injective c.support enc_injective]
     have hsub : c.support.image enc ⊆ Finset.Ico (2 ^ D) (2 ^ (D + 1)) := by
       intro x hx
       rw [Finset.mem_image] at hx
       obtain ⟨u, hu, rfl⟩ := hx
       rw [Finset.mem_Ico]
       have hb := enc_bounds u
       rw [hc u hu] at hb
       exact hb
     have hcard : (Finset.Ico (2 ^ D) (2 ^ (D + 1))).card = 2 ^ D := by
       rw [Nat.card_Ico, pow_succ]
       omega
     exact Nat.le_trans (Finset.card_le_card hsub) (Nat.le_of_eq hcard))
  | (have h : c.support.card ≤ (Finset.range (2 ^ D)).card := by
       apply Finset.card_le_card_of_injOn (fun u => enc u - 2 ^ D)
       · intro u hu
         have hb := enc_bounds u
         rw [hc u (Finset.mem_coe.1 hu)] at hb
         have hp : 2 ^ (D + 1) = 2 ^ D * 2 := by
           first
           | exact pow_succ 2 D
           | exact Nat.pow_succ
           | rfl
         have hlt : enc u - 2 ^ D < 2 ^ D := by omega
         exact Finset.mem_coe.2 (Finset.mem_range.2 hlt)
       · intro u hu v hv huv
         have hbu := enc_bounds u
         have hbv := enc_bounds v
         rw [hc u (Finset.mem_coe.1 hu)] at hbu
         rw [hc v (Finset.mem_coe.1 hv)] at hbv
         have hm : enc u - 2 ^ D = enc v - 2 ^ D := huv
         exact enc_injective (show enc u = enc v by omega)
     exact Nat.le_trans h (Nat.le_of_eq (Finset.card_range _)))

/-- **Rmk-GDepth (b).** The occupied depth-`D` cells number at most `min(n', 2^D)`. -/
theorem card_occupied_le {M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hDM : D ≤ M) :
    (coarsen D c).support.card ≤ min (total c) (2 ^ D) := by
  have h1 : (coarsen D c).support.card ≤ total c := by
    rw [← total_coarsen D c]
    exact card_support_le_total _
  have h2 : (coarsen D c).support.card ≤ 2 ^ D := card_support_le_pow (atDepth_coarsen hc hDM)
  first
  | exact le_min h1 h2
  | omega

end ProveDog.DecisionTheory.L1MDE.Depth

#print axioms ProveDog.DecisionTheory.L1MDE.Depth.mass_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.condG_coarsen_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.condG_mono
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.le_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.gDepth_le
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.condG_iff_gDepth_le
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.condG_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.gDepth_eq_zero_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.internalSet_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.leafSet_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.leaf_length_le_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.exists_leaf_length_eq_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.ancOrSelf_truncate_iff
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.leaf_mass_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.seb_terminal_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.seqHist_coarsen
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.inSet_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.yCount_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.roundCounts_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.depth_invariant
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.card_support_coarsen_mono
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.card_support_le_total
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.card_support_le_pow
#print axioms ProveDog.DecisionTheory.L1MDE.Depth.card_occupied_le
