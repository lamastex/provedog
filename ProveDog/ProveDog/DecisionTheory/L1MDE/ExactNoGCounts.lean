/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact without (G), on the counts the records carry: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has
no definition, so it has no Defs layer of its own; each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts`, which
this module never imports. It imports the Defs layers the Statements layer imports: ThmExact's (`distCount`,
`seqCount`, `records`, `driverCounts`), MergeNoGDist's (`localWalk`), MergeNoG's (`outFinset`, `internalOf`,
`starSet`), MergeWalk's (`walk`, `overlapsLast`, `emitted`, `raise`, `raiseD`, `SafeDepth`, `localCounts`,
`driverAtoms`, `mergeOutput`), Exact's (`ReachIn`, `SEBStep`, `BackStep`, `BackFrom`), OneDelta's (`OnPath`),
RangeSafe's (`cutDepth`), Scan's (`Sorted`), CertifiedSearch's (`arc`), ThresholdPaving's (`CondG`, `IsLeaf`,
`IsLeafD`, `AncClosed`, `internalSet`, `leavesOf`, `leafSet`), CountMap's (`CountMap`, `AtDepth`, `mass`, `total`) and
Labels' (`Label`, `AncOrSelf`, `join`, `truncate`, `IsStrictLeftOf`, `IsAncestorOf`); the proof modules of ThmExact (for
its frozen `distCount_eq_seqCount`, `walk_congr` and `mass_driverCounts_eq`), MergeNoGDist (`localWalk_props`,
`lem_mergeNoG_iv`, `driver_atom_props_noG`, `driver_atoms_cover_noG`, `driver_atom_mass_local`), MergeNoG
(`mass_raise`, `mem_outFinset`, `lem_mergeNoG_empty_leaves`, `emitted_spec_noG`, `starSet_eq_of_condG`), MergeWalk
(`raise_props`, `mass_raiseD`), ExactTheorem (`thm_exact_book`), ThresholdPaving (`isLeafD_iff`, `mem_leafSet`) and
Labels (`ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `join_ancOrSelf_right`), all cited under their
frozen Statements names, never re-proved; and exactly the Mathlib files of the Statements layer (no tactic file: every
tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/ExactNoGCounts.lean` (namespace `ProveDog.DecisionTheory.L1MDE.ExactNoGCounts`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap` and `IasCert.L1MDE.ThresholdPaving` read as the
release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and
`ProveDog.RegularPaving.ThresholdPaving`; `IasCert.L1MDE.MergeWalk`, `IasCert.L1MDE.MergeNoG`, `IasCert.L1MDE.Scan`,
`IasCert.L1MDE.Exact`, `IasCert.L1MDE.OneDelta` and `IasCert.L1MDE.CertifiedSearch` as
`ProveDog.DecisionTheory.L1MDE.<M>`; and `ProveDog.L1MDE.ThmExact` and `ProveDog.L1MDE.RangeSafe` as
`ProveDog.DecisionTheory.L1MDE.ThmExact` and `ProveDog.DecisionTheory.L1MDE.RangeSafe` (MergeNoGDist and ExactTheorem
keep their namespaces). The statements are unchanged and in the Statements layer's order (`thm_exact_full` names
CertifiedSearch's `arc` as `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc`, as the Statements layer does); the
source's header comment is this docstring; its seven `#print axioms` lines are kept. Every hypothesis is the statement's
own. Where a proof departs from the source's:
- The opens are the Statements layer's, which name definitions only, so the theorems the source also opened are named
  in full: ExactTheorem's `thm_exact_book` (`thm_exact_full`); ThmExact's `distCount_eq_seqCount`
  (`thm_exact_noG_records`), `walk_congr` (`outFinset_congr`) and `mass_driverCounts_eq` (`driver_noG_counts`);
  MergeNoGDist's `localWalk_props` (`thm_exact_noG_records`), `lem_mergeNoG_iv`, `driver_atom_props_noG`,
  `driver_atoms_cover_noG` (`driver_noG_counts`) and `driver_atom_mass_local` (`noG_record_count`). The source's
  MergeWalk-namespace `ancOrSelf_trans`, `ancOrSelf_truncate` and `join_ancOrSelf_right` (`walk_anc_atom`,
  `outFinset_props`) are Labels' (as are `ancOrSelf_refl`), reached through the opened Labels namespace; MergeNoG's,
  MergeWalk's and ThresholdPaving's theorems are reached, as in the source, through the namespaces opened whole.
- Private helpers (prefix `exactNoG_`, as ThmExact's `thmExact_` ones): the list facts `exactNoG_mem_cons_aux`,
  `exactNoG_mem_head_aux`, `exactNoG_mem_tail_aux` and `exactNoG_mem_singleton_aux`, which stand for core's
  `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem` and `List.mem_singleton` (whose argument kinds moved
  between the Lean pins) and replace them outright (`walk_anc_atom`, `driver_noG_counts`); `exactNoG_ite_pos_aux` and
  `exactNoG_ite_neg_aux` (core's deprecated `if_pos` / `if_neg`, as ThmExact's) and the walk's cons equation
  `exactNoG_walk_cons_aux` (`rfl` against `simp only [walk]`, as ThmExact's `thmExact_walk_cons`), which serve only an
  alternative of a `first` below.
- Tactics outside the imports are replaced: `by_contra` (`outFinset_props`) by a `by_cases` on the membership, the
  negative case closed by `exfalso` and `omega`.
- Where the source left an argument for unification or a later rewrite to fix, the fact is typed first: the
  `walk_congr` instance in `outFinset_congr` (its `cap` is not fixed by `h`) is a typed `have` (`hw`), as in ThmExact's
  `mergeOutput_congr`. `outFinset_props` and the (G) step of `thm_exact_noG_records` (`hG'`) state the pointwise step
  of their set equations as a `have` (`key`) before the set equation, as ExactTheorem's `thm_exact_book` does.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `walk_anc_atom` (the nil equation, `simp only [walk]` against `rfl`; the extend and emit equations,
  `simp only [walk, if_pos hcond]` / `[walk, if_neg hcond]` against `exactNoG_walk_cons_aux` joined by `.trans` to the
  `if` helpers); `outFinset_congr` (`unfold outFinset emitted` with `rw [hw]` against a `show` of the unfolded form with
  `rw [hw]` against an equation of the emitted sets, `he`, by `show` and `rw [hw]`, then `rw [hw, he]`);
  `outFinset_props` (the set equation: `ext` against `Set.ext` against `funext` with `propext`);
  `thm_exact_noG_records` (`key`: `rw [mem_leafSet hc, isLeafD_iff hc hG]` against the two-way term through the same
  two theorems; `hleafS`: `ext` against `Set.ext` against `funext` with `propext`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ExactNoGCounts

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted)
open ProveDog.DecisionTheory.L1MDE.Exact (ReachIn SEBStep BackStep BackFrom)
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath)
open ProveDog.DecisionTheory.L1MDE.RangeSafe (cutDepth)
open ProveDog.DecisionTheory.L1MDE.ThmExact (distCount seqCount records driverCounts)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- Membership in a cons (core's `List.mem_cons`, one way, as in the release ThmExact and MergeNoG). -/
private theorem exactNoG_mem_cons_aux {α : Type*} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

/-- The head of a cons is a member (core's `List.mem_cons_self`). -/
private theorem exactNoG_mem_head_aux {α : Type*} (y : α) (l : List α) : y ∈ y :: l := List.Mem.head _

/-- A member of the tail is a member (core's `List.mem_cons_of_mem`). -/
private theorem exactNoG_mem_tail_aux {α : Type*} {x : α} (y : α) {l : List α} (h : x ∈ l) : x ∈ y :: l :=
  List.Mem.tail _ h

/-- The member of a singleton (core's `List.mem_singleton`, one way, as in the release ThmExact). -/
private theorem exactNoG_mem_singleton_aux {α : Type*} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`, as ThmExact's). -/
private theorem exactNoG_ite_pos_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`, as ThmExact's). -/
private theorem exactNoG_ite_neg_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ic with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- MergeWalk's `walk` on a cons (its second equation, as ThmExact's `thmExact_walk_cons`). -/
private theorem exactNoG_walk_cons_aux (n : ℕ) (v : CountMap) (e : Option Label) (w x : Label)
    (rest : List Label) :
    walk n v e w (x :: rest) =
      if mass v (join w x) ≤ n ∧ overlapsLast e (join w x) = false then walk n v e (join w x) rest
      else w :: walk n v (some w) x rest := by
  first
  | rfl
  | (simp only [walk]; done)

/-! ### The walk's outputs and the merge's outputs -/

/-- **Every subtree the walk emits lies at or above one of its atoms** (the current subtree or a remaining atom): the
walk `W(0)` emits only atoms and extensions `join w x`, which lie above the atoms they join (Dfn-Walk; the step of
Lem-MergeNoG (i) that puts every output above an atom, used for the records' counts). -/
theorem walk_anc_atom (rest : List Label) :
    ∀ (e : Option Label) (w : Label), ∀ o ∈ walk cap c e w rest, ∃ x ∈ w :: rest, AncOrSelf o x := by
  induction rest with
  | nil =>
    intro e w o ho
    have hw : walk cap c e w [] = [w] := by
      first
      | (simp only [walk]; done)
      | rfl
    rw [hw] at ho
    refine ⟨w, exactNoG_mem_head_aux w [], ?_⟩
    rw [exactNoG_mem_singleton_aux ho]
    exact ancOrSelf_refl w
  | cons x rest ih =>
    intro e w o ho
    by_cases hcond : mass c (join w x) ≤ cap ∧ overlapsLast e (join w x) = false
    · -- EXTEND to `join w x`: an output at or above `join w x` lies above `x`
      have hwalk : walk cap c e w (x :: rest) = walk cap c e (join w x) rest := by
        first
        | (simp only [walk, if_pos hcond]; done)
        | exact (exactNoG_walk_cons_aux cap c e w x rest).trans (exactNoG_ite_pos_aux hcond)
      rw [hwalk] at ho
      obtain ⟨x', hx', hox'⟩ := ih e (join w x) o ho
      rcases exactNoG_mem_cons_aux hx' with hxj | hxr
      · rw [hxj] at hox'
        exact ⟨x, exactNoG_mem_tail_aux _ (exactNoG_mem_head_aux _ _),
          ancOrSelf_trans hox' (join_ancOrSelf_right w x)⟩
      · exact ⟨x', exactNoG_mem_tail_aux _ (exactNoG_mem_tail_aux _ hxr), hox'⟩
    · -- EMIT `w`, start again at `x`
      have hwalk : walk cap c e w (x :: rest) = w :: walk cap c (some w) x rest := by
        first
        | (simp only [walk, if_neg hcond]; done)
        | exact (exactNoG_walk_cons_aux cap c e w x rest).trans (exactNoG_ite_neg_aux hcond)
      rw [hwalk] at ho
      rcases exactNoG_mem_cons_aux ho with how | ho'
      · refine ⟨w, exactNoG_mem_head_aux _ _, ?_⟩
        rw [how]
        exact ancOrSelf_refl w
      · obtain ⟨x', hx', hox'⟩ := ih (some w) x o ho'
        exact ⟨x', exactNoG_mem_tail_aux _ hx', hox'⟩

/-- **The merge's raised outputs read only the counts of its atoms' ancestors** (ThmExact's `walk_congr`, carried to
MergeNoG's `outFinset`): two count maps that give every ancestor-or-self of a remaining atom the same count give the
same outputs, hence the same paving `internalOf`. -/
theorem outFinset_congr {c₁ c₂ : CountMap} (x0 : Label) (rest : List Label)
    (h : ∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) :
    outFinset cap c₁ x0 rest = outFinset cap c₂ x0 rest := by
  have hw : walk cap c₁ none x0 rest = walk cap c₂ none x0 rest :=
    ProveDog.DecisionTheory.L1MDE.ThmExact.walk_congr rest h none x0
  first
  | (unfold outFinset emitted
     rw [hw])
  | (show ((walk cap c₁ none x0 rest).map (raise {o | o ∈ walk cap c₁ none x0 rest})).toFinset =
       ((walk cap c₂ none x0 rest).map (raise {o | o ∈ walk cap c₂ none x0 rest})).toFinset
     rw [hw])
  | (have he : emitted cap c₁ x0 rest = emitted cap c₂ x0 rest := by
       show ({o | o ∈ walk cap c₁ none x0 rest} : Set Label) = {o | o ∈ walk cap c₂ none x0 rest}
       rw [hw]
     show ((walk cap c₁ none x0 rest).map (raise (emitted cap c₁ x0 rest))).toFinset =
       ((walk cap c₂ none x0 rest).map (raise (emitted cap c₂ x0 rest))).toFinset
     rw [hw, he])

/-- **Lem-MergeNoG (i), the outputs as leaves holding points.** Over atoms in strictly left-right order, each holding a
point, together covering every stored label ((G) not assumed): every output of `W(0)` lies at or above an atom, and
the outputs are exactly the point-holding leaves of the paving whose internal nodes are their proper ancestors. -/
theorem outFinset_props (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, ∃ x ∈ x0 :: rest, AncOrSelf r x) ∧
    ({u | u ∈ outFinset cap c x0 rest} : Set Label) =
      {u | u ∈ leavesOf (internalOf (outFinset cap c x0 rest)) ∧ 0 < mass c u} := by
  obtain ⟨hE, hemit, hcover⟩ := emitted_spec_noG (cap := cap) hc x0 rest hsort hposA hcovA
  obtain ⟨hleaf, hempty⟩ := lem_mergeNoG_empty_leaves (cap := cap) hc x0 rest hsort hposA hcovA
  -- every output holds a point (raising keeps the points of its emitted subtree, MergeNoG's `mass_raise`)
  have hpos : ∀ r ∈ outFinset cap c x0 rest, 0 < mass c r := by
    intro r hr
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    have ho' : o ∈ emitted cap c x0 rest := ho
    rw [mass_raise hE hcover ho']
    exact (hemit o ho').1
  refine ⟨fun r hr => ?_, ?_⟩
  · -- an output is a raised emitted subtree, an ancestor-or-self of it, which lies above an atom
    obtain ⟨o, ho, rfl⟩ := mem_outFinset.1 hr
    have ho' : o ∈ emitted cap c x0 rest := ho
    obtain ⟨k, -, hrk, -, -⟩ := raise_props hE ho'
    obtain ⟨x, hx, hox⟩ := walk_anc_atom rest none x0 o ho
    refine ⟨x, hx, ?_⟩
    rw [hrk]
    exact ancOrSelf_trans (ancOrSelf_truncate k o) hox
  · -- the outputs are leaves holding points, and every other leaf holds none (`lem_mergeNoG_empty_leaves`)
    have key : ∀ u : Label, u ∈ ({u | u ∈ outFinset cap c x0 rest} : Set Label) ↔
        u ∈ ({u | u ∈ leavesOf (internalOf (outFinset cap c x0 rest)) ∧ 0 < mass c u} : Set Label) := by
      intro u
      show u ∈ outFinset cap c x0 rest ↔ u ∈ leavesOf (internalOf (outFinset cap c x0 rest)) ∧ 0 < mass c u
      constructor
      · intro hu
        exact ⟨hleaf u hu, hpos u hu⟩
      · rintro ⟨hl, hp⟩
        by_cases hno : u ∈ outFinset cap c x0 rest
        · exact hno
        · have h0 := hempty u hl hno
          exfalso
          omega
    first
    | (ext u
       exact key u)
    | exact Set.ext key
    | exact funext fun u => propext (key u)

/-! ### The records' counts and the driver -/

/-- **The records carry the global counts, without (G)** (Lem-Merge (i)'s local-equals-global step, which uses safety
alone; MergeNoGDist's `driver_atom_mass_local`). If each partition attaches to the raised version of an emitted subtree
the subtree's local count (`hcnt`), every driver record carries its atom's global count. -/
theorem noG_record_count {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (hsafe : SafeDepth part δ c) (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ E p, cnt (raiseD δ (E p) e) = mass (localCounts part p c) e)
    {y : Label} (hy : y ∈ driverAtoms δ E) : cnt y = mass c y := by
  obtain ⟨p, e, he, rfl⟩ := hy
  -- raising within the partition keeps the partition's points (MergeWalk's `mass_raiseD` on the local map)
  have hmeq := mass_raiseD (hE p) (hcovL p) he (hlocD p e he).2
  exact (hcnt p e he).trans (hmeq.symm.trans
    (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atom_mass_local hE hlocD hsafe he))

/-- **Lem-MergeNoG (iv) on the counts the records carry** (Thm-Exact (i) without (G), proof steps 2-3). Under a safe
`δ`, let each partition's emitted local subtrees meet Lem-MergeNoG (iv)'s hypotheses and carry their local counts
(`hcnt`), and let the driver list the raised outputs left to right. Then each record carries its atom's global count;
the driver's count map (`driverCounts`) gives every ancestor-or-self of an atom its global count; so the driver's walk
over the records' counts returns the raised outputs of the walk over the global counts (walk congruence on the atoms),
whose paving is `π*_D`; each output's count, as the driver computes it from the records, is its global count; and the
merged histogram's records are `π*_D`'s point-holding leaves with their counts. -/
theorem driver_noG_counts (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (cnt : Label → ℕ) (hcnt : ∀ p, ∀ e ∈ E p, cnt (raiseD δ (E p) e) = mass (localCounts part p c) e)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ E) :
    (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
    (∀ u, ∀ x ∈ y0 :: ys, AncOrSelf u x → mass (driverCounts cnt (y0 :: ys)) u = mass c u) ∧
    outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
    internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
    (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
      mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
    ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
      {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
    records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
      records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} := by
  have hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length :=
    fun p e he => ⟨(hloc p e he).1, (hloc p e he).2.1⟩
  -- the listed atoms each hold a point and together hold every stored label (MergeNoGDist)
  have hposA : ∀ y ∈ y0 :: ys, 0 < mass c y := fun y hy =>
    (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atom_props_noG hc hsafe hE hloc hcovL
      ((hlist y).1 hy)).1
  have hcovA : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l := by
    intro l hl
    obtain ⟨y, hy, hyl⟩ :=
      ProveDog.DecisionTheory.L1MDE.MergeNoGDist.driver_atoms_cover_noG hE hlocD hcovL l hl
    exact ⟨y, (hlist y).2 hy, hyl⟩
  -- each record carries its atom's global count
  have hcntA : ∀ y ∈ y0 :: ys, cnt y = mass c y := fun y hy =>
    noG_record_count hE hlocD hcovL hsafe cnt hcnt ((hlist y).1 hy)
  -- the driver's counts are the global counts on every ancestor-or-self of an atom (ThmExact's `mass_driverCounts_eq`)
  have hmassD : ∀ u, ∀ x ∈ y0 :: ys, AncOrSelf u x → mass (driverCounts cnt (y0 :: ys)) u = mass c u :=
    fun u x hx hux =>
      ProveDog.DecisionTheory.L1MDE.ThmExact.mass_driverCounts_eq cnt (y0 :: ys) hsort hcovA hcntA hx hux
  -- walk congruence: the driver's walk over the records' counts is the walk over the global counts
  have hout : outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys :=
    outFinset_congr y0 ys (fun u x hx hux => hmassD u x (exactNoG_mem_tail_aux _ hx) hux)
  -- Lem-MergeNoG (iv): the walk over the global counts returns `π*_D`
  have hpi : internalOf (outFinset cap c y0 ys) = starSet D cap c :=
    ProveDog.DecisionTheory.L1MDE.MergeNoGDist.lem_mergeNoG_iv hc hsafe hE hloc hcovL y0 ys hsort hlist
  obtain ⟨hanc, hleaves⟩ := outFinset_props (cap := cap) hc y0 ys hsort hposA hcovA
  -- each output lies above an atom, so its count from the records is its global count
  have hcounts : ∀ r ∈ outFinset cap c y0 ys, mass (driverCounts cnt (y0 :: ys)) r = mass c r := by
    intro r hr
    obtain ⟨x, hx, hrx⟩ := hanc r hr
    exact hmassD r x hx hrx
  have hset : ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
      {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} := by
    rw [hout, hleaves, hpi]
  have hrec : records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
      records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} := by
    rw [← hset, hout]
    apply Set.ext
    intro r
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.trans (hcounts r.1 h1).symm⟩
  refine ⟨hcntA, hmassD, hout, (congrArg internalOf hout).trans hpi, ?_, hset, hrec⟩
  rw [hout]
  exact hcounts

/-! ### Thm-Exact without (G), on the records' counts, and the composite -/

/-- **Thm-Exact without (G), on the counts the records carry** (Thm-Exact (i)-(iv) without (G); proof steps 2-3: "P is
computed on the driver from the merged histogram's leaves and counts"). Fix the training sample (`c` at depth `D`),
`cap`, the validation records and the rounds. Let `δ ≤ D` be safe for `part`, let each partition list its stored labels
in left-right order, run `W(δ)` keeping an over-full stored label as an atom, and attach to each raised output its local
count (`hcnt`); let the validation records of each round be spread over any partitions with (C), (E), (S), (R). Then for
every left-right listing of the collected outputs: each record carries its atom's global count; (i) the driver's walk
over the records' counts returns the outputs of the walk over the global counts, its paving is `π*_D` (`s*` under (G)),
each output's count from the records is its global count, and the merged histogram's records are `π*_D`'s point-holding
leaves with their counts; (ii) every function of the histogram's records (the path `P`, every arc length along it) is
the sequential one; (iii) every function of the histogram's records and the counts (the scored states, the scores bit
for bit, the estimate, the report) is the sequential one; (iv) every statement about the sequential estimate holds for
the distributed one; (iii)-(iv) also for every function that reads the paving's tree as well. -/
theorem thm_exact_noG_records {R ι β : Type*} (hc : AtDepth D c)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
      cnt (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) = mass (localCounts part p c) e)
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      -- each record carries its atom's global count
      (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
      -- (i) the driver's walk over the records' counts is the walk over the global counts
      outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
      -- (i) `π*_D`, which is `s*` under (G), with `s*`'s records
      internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D ∧
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u}) ∧
      -- (i) each output's count, as the driver computes it from the records, is its global count
      (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
        mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
      -- (i) the stored leaves are `π*_D`'s point-holding leaves, and the records are those leaves with their counts
      ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
        {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      -- (ii) the path and its arc lengths: every function of the histogram's records
      (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
        F (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) =
          F (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})) ∧
      -- (iii) the scored states, their counts and scores, the estimate and the report
      search (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs) ∧
      -- (iv) every statement about the sequential estimate
      (∀ Q : β → Prop,
        Q (search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys))
            {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) (distCount cells f parts))) ∧
      -- (iii)-(iv) for every function that also reads the paving's tree
      ∀ searchT : Finset Label → Set (Label × ℕ) → (R → ι → ι → ℕ) → β,
        searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts) =
          searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs) ∧
        ∀ Q : β → Prop,
          Q (searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs)) →
          Q (searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts)) := by
  intro y0 ys hsort hlist
  -- the count oracle (Thm-DSSC (i), every round and every pair; ThmExact's `distCount_eq_seqCount`)
  have hcount : distCount cells f parts = seqCount cells f recs :=
    ProveDog.DecisionTheory.L1MDE.ThmExact.distCount_eq_seqCount cells f parts recs hcs hperm hS hR
  -- every partition's local walk meets Lem-MergeNoG (iv)'s hypotheses (MergeNoGDist's `localWalk_props`)
  have hE : ∀ p, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
      ∀ e' ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), e ≠ e' → ¬ AncOrSelf e e' :=
    fun p e he e' he' hne =>
      (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p) (hxs p)
        (hlistp p)).1 e he e' he' hne
  have hloc : ∀ p, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
      0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
        (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support) :=
    fun p e he =>
      (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p) (hxs p)
        (hlistp p)).2.1 e he
  have hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support,
      ∃ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), AncOrSelf e l := by
    intro p l hl
    obtain ⟨e, he, hel⟩ :=
      (ProveDog.DecisionTheory.L1MDE.MergeNoGDist.localWalk_props (cap := cap) hc hδD (xs p) (hxs p)
        (hlistp p)).2.2 l hl
    exact ⟨e, he, hel⟩
  -- the driver over the records' counts (`driver_noG_counts`)
  obtain ⟨hcntA, -, hout, hpi, hcountsD, hset, hrec⟩ :=
    driver_noG_counts (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hc hsafe hE hloc hcovL
      cnt hcnt y0 ys hsort hlist
  -- under (G): `π*_D = s*` (MergeNoG's `starSet_eq_of_condG`), with `s*`'s point-holding leaves (ThresholdPaving)
  have hG' : CondG D cap c → starSet D cap c = internalSet cap c D ∧
      records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} =
        records c {u | IsLeaf cap c u ∧ 0 < mass c u} := by
    intro hG
    have key : ∀ u : Label, u ∈ ({u | u ∈ leavesOf (internalSet cap c D) ∧ 0 < mass c u} : Set Label) ↔
        u ∈ ({u | IsLeaf cap c u ∧ 0 < mass c u} : Set Label) := by
      intro u
      show u ∈ leafSet D cap c ∧ 0 < mass c u ↔ IsLeaf cap c u ∧ 0 < mass c u
      first
      | (rw [mem_leafSet hc, isLeafD_iff hc hG]; done)
      | exact ⟨fun h => ⟨(isLeafD_iff hc hG).1 ((mem_leafSet hc).1 h.1), h.2⟩,
          fun h => ⟨(mem_leafSet hc).2 ((isLeafD_iff hc hG).2 h.1), h.2⟩⟩
    have hleafS : ({u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} : Set Label) =
        {u | IsLeaf cap c u ∧ 0 < mass c u} := by
      rw [starSet_eq_of_condG hc hG]
      first
      | (ext u
         exact key u)
      | exact Set.ext key
      | exact funext fun u => propext (key u)
    exact ⟨starSet_eq_of_condG hc hG, congrArg (records c) hleafS⟩
  -- (iii) the search over the histogram's records and the count oracle
  have hs : search (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
        (distCount cells f parts) =
      search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs) := by
    rw [hrec, hcount]
  refine ⟨hcntA, hout, hpi, hG', hcountsD, hset, hrec, fun _ F => congrArg F hrec, hs,
    fun Q hQ => (congrArg Q hs).mpr hQ, fun searchT => ?_⟩
  -- (iii)-(iv) for a search that also reads the tree
  have hT : searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
        (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
        (distCount cells f parts) =
      searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
        (seqCount cells f recs) := by
    rw [hpi, hrec, hcount]
  exact ⟨hT, fun Q hQ => (congrArg Q hT).mpr hQ⟩

/-- **Thm-Exact, as written, under (G) and without it** (the composite of the two cases). The same hypotheses as
ExactTheorem's `thm_exact_book` and `thm_exact_noG_records` (they coincide): the first conjunct is `thm_exact_book`'s
conclusion verbatim (the hypothesis on `δ`, (X3)'s sort, the counts, (i)-(iv) under (G), (i) without (G)); the second is
`thm_exact_noG_records`' conclusion verbatim ((i)-(iv) without (G) on the counts the records carry). Proved by pairing
the two. -/
theorem thm_exact_full {R ι β : Type*} (hc : AtDepth D c)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
      cnt (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) = mass (localCounts part p c) e)
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    -- `thm_exact_book`'s conclusion
    ((∀ (part' : Label → ℕ) (ls : List Label), ls.Pairwise IsStrictLeftOf → (∀ l, l ∈ c.support ↔ l ∈ ls) →
      SafeDepth part' (cutDepth part' ls) c ∧ cutDepth part' ls ≤ D) ∧
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
    distCount cells f parts = seqCount cells f recs ∧
    (∀ parts₂ : R → List (List (Label × ℕ)), (∀ Θ, (parts₂ Θ).flatten.Perm recs) →
      (∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1))) →
      ∀ searchC : (R → ι → ι → ℕ) → β, searchC (distCount cells f parts) = searchC (distCount cells f parts₂)) ∧
    (Sorted (recs.map (·.1)) → ∀ searchC : (R → ι → ι → ℕ) → β,
      searchC (distCount cells f parts) = searchC (distCount cells f fun _ => [recs])) ∧
    (CondG D cap c →
      (1 ≤ cap → D * (total c / (cap + 1)) < 1 + (D * total c + cap - 1) / cap) ∧
      (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
        (∀ S : Finset Label, BackFrom (internalSet cap c D) c S →
            (AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
              ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v) ∧
            ReachIn D cap mbar c S.card S ∧
            Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D)) ∧
          (¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S') ∧
          (∀ next : Finset Label → Finset Label,
            (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) → next ∅ = ∅ →
              (∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D))) ∧
              ∀ start : ℕ → Finset Label, start 0 = internalSet cap c D →
                (∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) →
                  ∀ r j, OnPath next (internalSet cap c D) (next^[j] (start r)) ∧
                    BackFrom (internalSet cap c D) c (next^[j] (start r)))) ∧
      ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
        (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
        mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
          (∃ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S ∧ ¬ ∃ S', SEBStep D cap mbar c S S') ∧
          ∀ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S → k ≤ (internalSet cap c D).card ∧
            ((¬ ∃ S', SEBStep D cap mbar c S S') → S = internalSet cap c D ∧
              mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
              records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
                records c {u | u ∈ leavesOf S ∧ 0 < mass c u})) ∧
        (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
          F (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) =
            F (records c {u | IsLeaf cap c u ∧ 0 < mass c u})) ∧
        search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts) =
          search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs) ∧
        (∀ Q : β → Prop, Q (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts))) ∧
        ∀ (errOf : β → ℝ) (err d score : ℕ → ℝ), (∀ i, |err i - err (i + 1)| ≤ d i) → (∀ t, 0 ≤ err t) →
          ∀ (ξ ε0 Δbar : ℝ), 0 ≤ ξ → 0 ≤ ε0 → ∀ (Lp : ℕ) (U : Finset ℕ), 0 ∈ U → Lp ∈ U →
            (∀ s ∈ U, 2 * (score s - Δbar) ≤ err s) →
            (∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
              ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
                max (ξ * (score s + score s' - 2 * Δbar -
                  ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0) →
            (∀ s ∈ U, errOf (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) ≤
              3 * err s + 4 * Δbar) →
            ∀ t ≤ Lp, errOf (search (records (driverCounts cnt (y0 :: ys))
                (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) (distCount cells f parts)) ≤
              3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar) ∧
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      internalOf (outFinset cap c y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D) ∧
      (∀ (γ : Type) (F : Finset Label → γ), F (internalOf (outFinset cap c y0 ys)) = F (starSet D cap c)) ∧
      ∀ searchN : Finset Label → (R → ι → ι → ℕ) → β,
        searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts) =
            searchN (starSet D cap c) (seqCount cells f recs) ∧
          ∀ Q : β → Prop, Q (searchN (starSet D cap c) (seqCount cells f recs)) →
            Q (searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts)))) ∧
    -- `thm_exact_noG_records`' conclusion
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
      outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
      internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D ∧
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u}) ∧
      (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
        mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
      ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
        {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
        F (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) =
          F (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})) ∧
      search (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs) ∧
      (∀ Q : β → Prop,
        Q (search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys))
            {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) (distCount cells f parts))) ∧
      ∀ searchT : Finset Label → Set (Label × ℕ) → (R → ι → ι → ℕ) → β,
        searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts) =
          searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs) ∧
        ∀ Q : β → Prop,
          Q (searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs)) →
          Q (searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts))) :=
  ⟨ProveDog.DecisionTheory.L1MDE.ExactTheorem.thm_exact_book hc hδD hsafe xs hxs hlistp cnt hcnt cells f parts recs
      hcs hperm hS hR search,
    thm_exact_noG_records hc hδD hsafe xs hxs hlistp cnt hcnt cells f parts recs hcs hperm hS hR search⟩

end ProveDog.DecisionTheory.L1MDE.ExactNoGCounts

#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.walk_anc_atom
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.outFinset_congr
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.outFinset_props
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.noG_record_count
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.driver_noG_counts
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.thm_exact_noG_records
#print axioms ProveDog.DecisionTheory.L1MDE.ExactNoGCounts.thm_exact_full
