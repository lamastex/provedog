/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.FindSubtree
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Defs.PartialOrder

/-!
# Lem-MergeNoG, as written: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has
no definition, so it has no Defs layer of its own. Its two theorems, `exists_sorted_listing` and `lem_mergeNoG_book`,
are stated, with the same names, the same statements and unproved bodies, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma`, which this module never imports. It imports the Defs
layers the Statements layer imports (MergeNoGDist, for `localWalk`; DSSCConditions, for `sortRecs`; MergeNoG, MergeWalk,
ThresholdPaving, CountMap and Labels), with those of FindSubtree and Scan (Scan's `Sorted` is written out in
`exists_sorted_listing`); the proof modules of MergeNoGDist (for its frozen `localWalk_props`, `driver_atoms_cover_noG`,
`driver_atoms_antichain_noG` and `lem_mergeNoG_iv_walks`), DSSCConditions (`sortRecs_perm`, `sortRecs_sorted`),
FindSubtree (`pairwise_strict_of_sorted`), MergeNoG (`ancClosed_internalOf`, `lem_mergeNoG`,
`lem_mergeNoG_empty_leaves`, `lem_mergeNoG_iii`, `lem_mergeNoG_iii_indep`, `mem_starSet`, `internalStar_iff_of_condG`,
`starSet_eq_of_condG`), MergeWalk (`exists_of_mass_pos`, `mem_support_localCounts`, `raiseD_anc`) and Labels
(`ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`), all cited, never re-proved; and exactly the Mathlib files of the
Statements layer (for `Finset.image`, `Finset.biUnion`, `List.toFinset` and `Finset.toList`; no tactic file: every
tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/MergeNoGLemma.lean` (namespace `ProveDog.DecisionTheory.L1MDE.MergeNoGLemma`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.MergeWalk`, `IasCert.L1MDE.MergeNoG` and `IasCert.L1MDE.FindSubtree` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk`, `ProveDog.DecisionTheory.L1MDE.MergeNoG` and
`ProveDog.DecisionTheory.L1MDE.FindSubtree` (MergeNoGDist and DSSCConditions keep their namespaces). DSSCConditions'
proof module is ported in parallel and is cited by its frozen Statements names. The statements are unchanged, and the
proofs are still the source's. Every hypothesis is the statement's own. Where a proof departs from the source's:
- The opens are the Statements layer's, which name definitions only, so the theorems the source also opened
  (MergeNoGDist's `localWalk_props`, `driver_atoms_cover_noG`, `driver_atoms_antichain_noG`, `lem_mergeNoG_iv_walks`;
  DSSCConditions' `sortRecs_perm`, `sortRecs_sorted`; FindSubtree's `pairwise_strict_of_sorted`) are named in full.
- Private helpers (suffix `_aux`): `noGLemma_perm_map_aux` (a permutation survives a map: the source's
  `List.Perm.map`) and `noGLemma_list_of_finset_aux` (a finite set of labels has a listing without repeats: the
  source's inline `Finset.toList`, `Finset.nodup_toList`, `Finset.mem_toList`), both `exists_sorted_listing`'s.
- Tactics outside the imports are replaced: `by_contra` (`exists_sorted_listing`, the antichain of the records) by a
  `by_cases` on the equality.
- Order lemmas: `le_trans` and `le_of_eq` (`exists_sorted_listing`, the depth bound) become `Nat.le_trans` and
  `Nat.le_of_eq`.
- `exists_sorted_listing` states as `have`s, before `pairwise_strict_of_sorted`, the source's two inline arguments: the
  sorted list's `Nodup` (`hndM`) and DSSCConditions' `sortRecs_sorted` with Scan's `Sorted` written out as its
  `Pairwise` (`hsorted`); the permutation's chain (`hperm`) is stated by a `have` from the map helper.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `exists_sorted_listing` (`hfst`: `rfl` against `simp` on the empty list, `congrArg` against `simp only
  [List.map_cons]` then `congrArg`; `hperm`: `List.Perm.of_eq` against `rw ... at` and against `▸`; `hndM`:
  `List.Perm.nodup_iff` against `List.Nodup.perm`; the empty listing: `simp at hnil` against `cases hnil`), and the
  helpers `noGLemma_perm_map_aux` (`List.Perm.map` against an induction on the permutation) and
  `noGLemma_list_of_finset_aux` (`Finset.toList` with `Finset.nodup_toList` / `Finset.mem_toList` against
  `Finset.exists_list_nodup_eq` with `List.mem_toFinset`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoGLemma

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (sortRecs)

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- A permutation survives a map (core's `List.Perm.map`, the source's step, kept first; an induction on the
permutation second). -/
private theorem noGLemma_perm_map_aux {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.map f).Perm (l₂.map f) := by
  first
  | exact h.map f
  | (induction h with
     | nil => exact List.Perm.nil
     | cons x _ ih => exact List.Perm.cons (f x) ih
     | swap x y l => exact List.Perm.swap (f x) (f y) (l.map f)
     | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2)

/-- A finite set of labels has a listing without repeats (the source's inline `Finset.toList` step). -/
private theorem noGLemma_list_of_finset_aux (S : Finset Label) :
    ∃ L : List Label, L.Nodup ∧ ∀ y, y ∈ L ↔ y ∈ S := by
  first
  | exact ⟨S.toList, Finset.nodup_toList S, fun y => Finset.mem_toList⟩
  | (obtain ⟨L, hL, hLS⟩ := Finset.exists_list_nodup_eq S
     refine ⟨L, hL, fun y => ?_⟩
     rw [← hLS]
     exact List.mem_toFinset.symm)

/-! ### The driver's sort exists -/

/-- **The driver's sort exists** (Lem-MergeNoG (iv), Lem-Merge (ii)'s "sorts them in left-right order"). Under a safe
`δ ≤ D`, with every partition's stored labels listed in left-right order and at least one stored label, the driver's
atoms (the raised local outputs) admit a listing `y0 :: ys` in strictly left-right order: the hypotheses `hsort` and
`hlist` of `lem_mergeNoG_iv_walks`. They are finitely many, an antichain, of depth at most `D`; one sort by the block
start lists them without repeats, hence strictly. -/
theorem exists_sorted_listing (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (hsafe : SafeDepth part δ c) (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p) (hne : c.support.Nonempty) :
    ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔
        y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) := by
  -- the local walks' properties (MergeNoGDist's `localWalk_props`), in the form the driver lemmas take
  have hE : ∀ p : ℕ, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
      ∀ e' ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), e ≠ e' → ¬ AncOrSelf e e' := by
    intro p e he e' he' hee
    exact (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p) (hxs p)
      (hlistp p)).1 e he e' he' hee
  have hlocD : ∀ p : ℕ, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
      0 < mass (localCounts part p c) e ∧ δ ≤ e.length := by
    intro p e he
    have h := (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p) (hxs p)
      (hlistp p)).2.1 e he
    exact ⟨h.1, h.2.1⟩
  have hcovL : ∀ p : ℕ, ∀ l ∈ (localCounts part p c).support,
      ∃ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), AncOrSelf e l := by
    intro p l hl
    obtain ⟨e, he, hel⟩ := (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p)
      (hxs p) (hlistp p)).2.2 l hl
    exact ⟨e, he, hel⟩
  -- the driver's atoms have depth at most `D` and form an antichain
  have hD : ∀ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
      y.length ≤ D := by
    rintro y ⟨p, e, he, rfl⟩
    obtain ⟨hpos, hδ⟩ := hlocD p e he
    obtain ⟨l, hl, hle⟩ := exists_of_mass_pos hpos
    rw [mem_support_localCounts] at hl
    exact Nat.le_trans (ancOrSelf_trans (raiseD_anc (hE p) he hδ) (ancOrSelf_of_truncate_eq hle)).1
      (Nat.le_of_eq (hc l hl.1))
  have hA : ∀ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
      ∀ y' ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
        y ≠ y' → ¬ AncOrSelf y y' :=
    fun y hy y' hy' hyy => ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atoms_antichain_noG
      (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hE hlocD hsafe hy hy' hyy
  -- they are finitely many: the raised local outputs of the partitions that hold a stored label
  have hfin : ∃ S : Finset Label, ∀ y, y ∈ S ↔
      y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) := by
    refine ⟨(c.support.image part).biUnion fun p =>
      ((localWalk δ cap (localCounts part p c) (xs p)).map
        (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})).toFinset,
      fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨p, -, hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact ⟨p, e, he, rfl⟩
    · obtain ⟨p, e, he, rfl⟩ := hy
      obtain ⟨l, hl, -⟩ := exists_of_mass_pos (hlocD p e he).1
      rw [mem_support_localCounts] at hl
      exact Finset.mem_biUnion.2 ⟨p, Finset.mem_image.2 ⟨l, hl.1, hl.2⟩,
        List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩)⟩
  obtain ⟨S, hS⟩ := hfin
  have hSD : ∀ y ∈ S, y.length ≤ D := fun y hy => hD y ((hS y).1 hy)
  have hSA : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ¬ AncOrSelf y y' :=
    fun y hy y' hy' hyy => hA y ((hS y).1 hy) y' ((hS y').1 hy') hyy
  -- at least one atom: the driver's atoms cover every stored label (MergeNoGDist's `driver_atoms_cover_noG`)
  have hSne : ∃ y, y ∈ S := by
    obtain ⟨l, hl⟩ := hne
    obtain ⟨y, hy, -⟩ := ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atoms_cover_noG
      (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hE hlocD hcovL l hl
    exact ⟨y, (hS y).2 hy⟩
  -- one sort (DSSCConditions' `sortRecs`, on records `(y, 0)`): no repeats, so strictly left to right
  obtain ⟨L, hLnd, hLmem⟩ : ∃ L : List Label, L.Nodup ∧ ∀ y, y ∈ L ↔ y ∈ S := noGLemma_list_of_finset_aux S
  have hfst : ∀ M : List Label, (M.map fun y => (y, (0 : ℕ))).map (fun r : Label × ℕ => r.1) = M := by
    intro M
    induction M with
    | nil =>
      first
      | rfl
      | (simp; done)
    | cons a t ih =>
      first
      | exact congrArg (List.cons a) ih
      | (simp only [List.map_cons]
         exact congrArg (List.cons a) ih)
  have hDp : ∀ r ∈ L.map (fun y => (y, (0 : ℕ))), r.1.length ≤ D := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exact hSD y ((hLmem y).1 hy)
  have hAp : ∀ a ∈ L.map (fun y => (y, (0 : ℕ))), ∀ b ∈ L.map (fun y => (y, (0 : ℕ))),
      AncOrSelf a.1 b.1 → a.1 = b.1 := by
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hb
    by_cases hyy : y = y'
    · exact hyy
    · exact absurd hab (hSA y ((hLmem y).1 hy) y' ((hLmem y').1 hy') hyy)
  have hperm : ((sortRecs D (L.map fun y => (y, (0 : ℕ)))).map (fun r : Label × ℕ => r.1)).Perm L := by
    have h1 := noGLemma_perm_map_aux (fun r : Label × ℕ => r.1)
      (ProveDog.DecisionTheory.L1MDE.DSSCConditions.sortRecs_perm D (L.map fun y => (y, (0 : ℕ))))
    first
    | exact h1.trans (List.Perm.of_eq (hfst L))
    | (rw [hfst L] at h1
       exact h1)
    | exact (hfst L) ▸ h1
  have hndM : ((sortRecs D (L.map fun y => (y, (0 : ℕ)))).map (fun r : Label × ℕ => r.1)).Nodup := by
    first
    | exact hperm.nodup_iff.2 hLnd
    | exact List.Nodup.perm hLnd hperm.symm
  have hsorted : ((sortRecs D (L.map fun y => (y, (0 : ℕ)))).map (fun r : Label × ℕ => r.1)).Pairwise
      (fun a b => a = b ∨ IsStrictLeftOf a b) :=
    ProveDog.DecisionTheory.L1MDE.DSSCConditions.sortRecs_sorted D (L.map fun y => (y, (0 : ℕ))) hDp hAp
  have hstrict :
      ((sortRecs D (L.map fun y => (y, (0 : ℕ)))).map (fun r : Label × ℕ => r.1)).Pairwise IsStrictLeftOf :=
    ProveDog.DecisionTheory.L1MDE.FindSubtree.pairwise_strict_of_sorted hndM hsorted
  obtain ⟨M, hMs, hMmem⟩ : ∃ M : List Label, M.Pairwise IsStrictLeftOf ∧ ∀ y, y ∈ M ↔ y ∈ S :=
    ⟨_, hstrict, fun y => hperm.mem_iff.trans (hLmem y)⟩
  cases M with
  | nil =>
    obtain ⟨y, hy⟩ := hSne
    have hnil := (hMmem y).2 hy
    first
    | (simp at hnil; done)
    | cases hnil
  | cons y0 ys =>
    exact ⟨y0, ys, hMs, fun y => (hMmem y).trans (hS y)⟩

/-! ### Lem-MergeNoG, as written -/

/-- **Lem-MergeNoG, as written** (the merge without (G)). Let the atoms `x0 :: rest` of Dfn-Walk, in left-right order,
each hold a point and together hold every point (an atom may hold more than `cap` points; (G) is not assumed), and let
`π` be the paving whose internal nodes are the strict ancestors of the outputs of `W(0)`.
(i) `π` is a paving; the outputs are pairwise non-nested and hold every point; they are leaves of `π`, and the other
leaves hold no point; every internal node has depth `< D` and holds more than `cap` points, so
`|L(π)| ≤ 1 + D floor(n'/(cap+1))`.
(ii) Every output holds at most `cap` points, or exactly the points of one atom below it.
(iii) If every atom holds at most `cap` points or the points of one depth-`D` cell, then `π = π*_D`, so `π` depends on
the counts alone; `π*_D`'s internal nodes are `I*`; under (G), `π*_D = s*`.
(iv) For every safe `(part, δ)` and every grouping of the labels, empty partitions included: with at least one stored
label the driver's sort exists, and the distributed execution returns `π*_D`. -/
theorem lem_mergeNoG_book (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    -- (i)
    (AncClosed (· ∈ internalOf (outFinset cap c x0 rest)) ∧
      (∀ r ∈ outFinset cap c x0 rest, ∀ r' ∈ outFinset cap c x0 rest, r ≠ r' → ¬ AncOrSelf r r') ∧
      (∀ l ∈ c.support, ∃ r ∈ outFinset cap c x0 rest, AncOrSelf r l) ∧
      (∀ r ∈ outFinset cap c x0 rest, r ∈ leavesOf (internalOf (outFinset cap c x0 rest))) ∧
      (∀ v ∈ leavesOf (internalOf (outFinset cap c x0 rest)), v ∉ outFinset cap c x0 rest → mass c v = 0) ∧
      (∀ u ∈ internalOf (outFinset cap c x0 rest), InternalD D cap c u) ∧
      (leavesOf (internalOf (outFinset cap c x0 rest))).card ≤ 1 + D * (total c / (cap + 1))) ∧
    -- (ii)
    (∀ r ∈ outFinset cap c x0 rest,
      mass c r ≤ cap ∨ ∃ x ∈ x0 :: rest, AncOrSelf r x ∧ mass c r = mass c x) ∧
    -- (iii)
    ((∀ x ∈ x0 :: rest, mass c x ≤ cap ∨ OneCell c x) →
      internalOf (outFinset cap c x0 rest) = starSet D cap c ∧
      ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf → (∀ y ∈ y0 :: ys, 0 < mass c y) →
        (∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l) → (∀ y ∈ y0 :: ys, mass c y ≤ cap ∨ OneCell c y) →
        internalOf (outFinset cap c x0 rest) = internalOf (outFinset cap c y0 ys)) ∧
    (∀ u, u ∈ starSet D cap c ↔ InternalStar D cap c u) ∧
    (CondG D cap c → starSet D cap c = internalSet cap c D ∧ ∀ u, u ∈ starSet D cap c ↔ Internal cap c u) ∧
    -- (iv)
    (∀ (part : Label → ℕ) (δ : ℕ), δ ≤ D → SafeDepth part δ c →
      ∀ xs : ℕ → List Label, (∀ p, (xs p).Pairwise IsStrictLeftOf) →
        (∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p) →
        (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
          ∀ y, y ∈ y0 :: ys ↔
            y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
        ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
          (∀ y, y ∈ y0 :: ys ↔
            y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
          internalOf (outFinset cap c y0 ys) = starSet D cap c) := by
  obtain ⟨hnn, hcov, hint, hcard, hii⟩ := lem_mergeNoG (cap := cap) hc x0 rest hsort hposA hcovA
  obtain ⟨hleaf, hempty⟩ := lem_mergeNoG_empty_leaves (cap := cap) hc x0 rest hsort hposA hcovA
  exact ⟨⟨ancClosed_internalOf _, hnn, hcov, hleaf, hempty, hint, hcard⟩, hii,
    fun hatom => ⟨lem_mergeNoG_iii hc x0 rest hsort hposA hcovA hatom,
      fun y0 ys hsort' hposA' hcovA' hatom' =>
        lem_mergeNoG_iii_indep hc x0 rest hsort hposA hcovA hatom y0 ys hsort' hposA' hcovA' hatom'⟩,
    fun _ => mem_starSet hc,
    fun hG => ⟨starSet_eq_of_condG hc hG, fun _ => (mem_starSet hc).trans (internalStar_iff_of_condG hc hG)⟩,
    fun part δ hδD hsafe xs hxs hlistp =>
      ⟨fun hne => exists_sorted_listing (cap := cap) hc hδD hsafe xs hxs hlistp hne,
        fun y0 ys hsort' hlist =>
          ProveDog.DecisionTheory.L1MDE.MergeNoGDist.lem_mergeNoG_iv_walks (cap := cap) hc hδD hsafe xs hxs
            hlistp y0 ys hsort' hlist⟩⟩

end ProveDog.DecisionTheory.L1MDE.MergeNoGLemma

#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGLemma.exists_sorted_listing
#print axioms ProveDog.DecisionTheory.L1MDE.MergeNoGLemma.lem_mergeNoG_book
