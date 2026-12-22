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
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Defs.PartialOrder

/-!
# Lem-MergeNoG, as written: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. The module has no definition, so it has no Defs layer of its own: this file imports only
the Defs layers of MergeNoGDist (`localWalk`), DSSCConditions (`sortRecs`), MergeNoG (`outFinset`, `internalOf`,
`OneCell`, `InternalStar`, `starSet`), MergeWalk (`SafeDepth`, `localCounts`, `driverAtoms`), ThresholdPaving
(`AncClosed`, `leavesOf`, `InternalD`, `Internal`, `CondG`, `internalSet`), CountMap (`CountMap`, `AtDepth`, `mass`,
`total`) and Labels (`Label`, `IsStrictLeftOf`, `AncOrSelf`), and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's,
less the tactic file, so that each statement (`Finset.card`, `Finset.Nonempty`, the set-builder `{o | ...}`)
elaborates with the same instances on both sides. The `variable` line and the `open` lines are part of the statements
and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma` of ProveDog's v4.32 development
(namespace unchanged, `ProveDog.DecisionTheory.L1MDE.MergeNoGLemma`). No theorem sits in a Defs layer, so both are
here. Their text is the v4.32 text, unchanged: no statement writes a declaration of the closure in full. The
namespaces opened move from the v4.32 development's `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`,
`L1MDE.MergeWalk` and `L1MDE.MergeNoG` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.MergeWalk` and
`ProveDog.DecisionTheory.L1MDE.MergeNoG`, and the selective `open`s of MergeNoGDist and DSSCConditions (namespaces
unchanged) name only their definitions (`localWalk`; `sortRecs`): the theorems the source also opened (MergeNoGDist's
`localWalk_props`, `driver_atoms_cover_noG`, `driver_atoms_antichain_noG`, `lem_mergeNoG_iv_walks`; DSSCConditions'
`sortRecs_perm`, `sortRecs_sorted`; FindSubtree's `pairwise_strict_of_sorted`) live in proof modules, which this layer
never imports, and no statement names them. FindSubtree is neither imported nor opened here: no statement uses its
definitions.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoGLemma

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (sortRecs)

variable {D cap : ℕ} {c : CountMap}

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
  sorry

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
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeNoGLemma
