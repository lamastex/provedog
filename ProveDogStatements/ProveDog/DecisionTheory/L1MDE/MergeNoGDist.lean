/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Lem-MergeNoG (iv), the distributed merge without condition (G): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist (the distributed execution of the paper's own merge,
beside MergeNoG; the three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every
theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only the Defs layers
(this module's, and those of MergeNoG, MergeWalk, ThresholdPaving, CountMap and Labels), never a proof module, and it
is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. The proof module imports no Mathlib
file of its own (its Mathlib comes through the modules it imports, as the source's did), so this layer imports none
either.

Split from the v4.32 development's module at this home, which already declared in this same namespace; the statements
are restated here with their names and statement text unchanged, with this module as the challenge module. Only the
namespaces opened change: from the v4.32 development's `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`,
`L1MDE.MergeWalk` and `L1MDE.MergeNoG` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.MergeWalk` and
`ProveDog.DecisionTheory.L1MDE.MergeNoG`; the source's open of the v4.32 development's ancestor namespace `L1MDE` is
dropped (no statement used it).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoGDist

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG

variable {D cap : ℕ} {c : CountMap}

/-! ### The local walk `W(delta)` without (G) -/

/-- **The local walk's properties without (G)**: each emitted subtree holds a point, has depth `>= delta`, and holds
at most `cap` points or is the current subtree or a remaining atom; sorted output; coverage. -/
theorem walkD_spec_noG (hc : AtDepth D c) (δ : ℕ) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvDN δ cap c e w rest →
      (∀ o ∈ walkD δ cap c e w rest, 0 < mass c o ∧ δ ≤ o.length ∧ (mass c o ≤ cap ∨ o ∈ w :: rest)) ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walkD δ cap c e w rest, AncOrSelf o y) := by
  sorry

/-- **A partition's local walk without (G)** over its stored labels in strictly left-right order (`delta <= D`): its
emitted subtrees are non-nested, each holds a point and has depth `>= delta`, each holds at most `cap` points
locally or is one of the partition's stored labels, and together they cover the partition's stored labels. -/
theorem local_walk_props_noG (hc : AtDepth D c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) :
    (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest, ∀ e' ∈ walkD δ cap (localCounts part p c) none x0 rest,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest,
      0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
        (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support)) ∧
    (∀ l ∈ (localCounts part p c).support,
      ∃ e ∈ walkD δ cap (localCounts part p c) none x0 rest, AncOrSelf e l) := by
  sorry

/-! ### The driver's atoms without (G) -/

/-- Raising within a partition keeps the partition's stored labels: a stored label below the raised node lies below
its emitted subtree. -/
theorem sub_raiseD {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length)
    {l : Label} (hl : l ∈ c.support) (hrl : AncOrSelf (raiseD δ E e) l) : AncOrSelf e l := by
  sorry

/-- **Every driver atom holds a point and, globally, at most `cap` points or all its points in one stored cell.**
Local count = global count under a safe `delta`; an over-full local output is a stored label `e`, and every stored
label below its raised node is on its partition (safety) and below `e` (the raising), so it is `e`. -/
theorem driver_atom_props_noG (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    {y : Label} (hy : y ∈ driverAtoms δ E) : 0 < mass c y ∧ (mass c y ≤ cap ∨ OneCell c y) := by
  sorry

/-- **The driver atoms cover every stored label** (no cap on the local outputs). -/
theorem driver_atoms_cover_noG {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l) :
    ∀ l ∈ c.support, ∃ y ∈ driverAtoms δ E, AncOrSelf y l := by
  sorry

/-- **The driver atoms form an antichain** (no cap on the local outputs): within a partition by the raising, across
partitions by safety; so the driver's sort sorts an antichain. -/
theorem driver_atoms_antichain_noG {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hsafe : SafeDepth part δ c) {y y' : Label} (hy : y ∈ driverAtoms δ E)
    (hy' : y' ∈ driverAtoms δ E) (hne : y ≠ y') : ¬ AncOrSelf y y' := by
  sorry

/-- **The driver's counts are the global counts.** Under a safe `delta`, a raised local output's count on its
partition is the global count of its node, so the driver's walk over the records' own counts is the walk over the
global counts `mass c` that `lem_mergeNoG_iv` runs. -/
theorem driver_atom_mass_local {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hsafe : SafeDepth part δ c) {p : ℕ} {e : Label} (he : e ∈ E p) :
    mass (localCounts part p c) (raiseD δ (E p) e) = mass c (raiseD δ (E p) e) := by
  sorry

/-! ### Lem-MergeNoG (iv) -/

/-- **Lem-MergeNoG (iv).** Under a safe `delta`, let each partition's emitted local subtrees be non-nested, each
holding a point, of depth `>= delta`, and within `cap` locally or a stored label (an over-full stored label kept as
an atom), covering the partition's stored labels. Then the driver's walk `W(0)` over the raised local outputs, in
left-right order, returns `π*_D`: its internal nodes are exactly `I*`. -/
theorem lem_mergeNoG_iv (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ E) :
    internalOf (outFinset cap c y0 ys) = starSet D cap c := by
  sorry

/-- `local_walk_props_noG` for any partition, empty ones included. -/
theorem localWalk_props (hc : AtDepth D c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D) (L : List Label)
    (hsort : L.Pairwise IsStrictLeftOf) (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ L) :
    (∀ e ∈ localWalk δ cap (localCounts part p c) L, ∀ e' ∈ localWalk δ cap (localCounts part p c) L,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ localWalk δ cap (localCounts part p c) L, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support)) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ localWalk δ cap (localCounts part p c) L, AncOrSelf e l) := by
  sorry

/-- **Lem-MergeNoG (iv), with the local walks written out.** Every partition `p` runs `W(delta)` over its stored
labels `xs p`, sorted, keeping an over-full stored label as an atom; the driver runs `W(0)` over the raised local
outputs in left-right order. For every safe `delta <= D` the result is `π*_D`. -/
theorem lem_mergeNoG_iv_walks (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (hsafe : SafeDepth part δ c) (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔
      y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) :
    internalOf (outFinset cap c y0 ys) = starSet D cap c := by
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeNoGDist
