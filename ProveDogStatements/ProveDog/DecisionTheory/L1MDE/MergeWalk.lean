/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations

/-!
# Lem-Merge, the merge walk and the raising: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk, minus its generic label lemmas (the three layers:
definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof module, with the
SAME name and statement and a `sorry` body. It imports only the Defs layers (this module's, and those of
ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib files as the proof module, less the
tactic files, so that each statement elaborates to the same term on both sides. The `section Driver` with its `variable`
and `include` lines is part of the statements and is kept.

Split from ProveDog's v4.32 development module `L1MDE.MergeWalk`, after the proofs. The declarations move from the
namespace `L1MDE.MergeWalk` to `ProveDog.DecisionTheory.L1MDE.MergeWalk`; the statements are unchanged. The namespaces
opened move from `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.ThresholdPaving`. Not here, moved to their home in
ProveDog's library layout: the generic label lemmas `ancOrSelf_trans`, `ancOrSelf_of_truncate_eq`,
`ancOrSelf_comparable`, `ancOrSelf_truncate`, `ancOrSelf_iff_suffix`, `join_ancOrSelf_left`, `join_ancOrSelf_right`,
`join_greatest`, `join_eq_of_ancOrSelf`, `strictLeft_not_nested`, `not_nested_total`, `strictLeft_of_ext_right`,
`strictLeft_of_ext_left` and `pairwise_or_of_mem`, now stated, with their statements unchanged, in Labels
(`ProveDogStatements.ProveDog.RegularPaving.Labels`, namespace `ProveDog.RegularPaving.Labels`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeWalk

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

variable {D cap : ℕ} {c : CountMap}

/-! ### Ancestor-or-self -/

/-- A node holding a point has a stored label at or below it. -/
theorem exists_of_mass_pos {u : Label} (h : 0 < mass c u) : ∃ l ∈ c.support, truncate u.length l = u := by
  sorry

/-! ### The specification's last step -/

/-- **The output is the nonempty leaves of `s*`** (the last step of Lem-Merge). If every node of `W` has (b)
`#(w) <= cap` and (c) `w` is the root or `#(parent w) > cap`, and every stored label lies below some node of `W`,
then every node of `W` is a leaf of `s*`, and every leaf of `s*` holding a point is in `W`. -/
theorem output_eq_leaves (hc : AtDepth D c) {W : Set Label}
    (hb : ∀ w ∈ W, mass c w ≤ cap) (hcp : ∀ w ∈ W, w = [] ∨ cap < mass c (parent w))
    (hcover : ∀ l ∈ c.support, ∃ w ∈ W, truncate w.length l = w) :
    (∀ w ∈ W, IsLeaf cap c w) ∧ (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ W) := by
  sorry

/-! ### Distributed execution under a safe depth limit -/

/-- **Local counts are global counts.** Under a safe `delta`, a node of depth `>= delta` holding the stored label
`l₀` has the same count in the local count map of `l₀`'s partition as in the global count map. -/
theorem mass_localCounts {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c) {u : Label}
    (hu : δ ≤ u.length) {l₀ : Label} (hl₀ : l₀ ∈ c.support) (hul₀ : AncOrSelf u l₀) :
    mass (localCounts part (part l₀) c) u = mass c u := by
  sorry

/-- **Local outputs of different partitions are not nested** (the roots collected at MergeEstimator L314 form an
antichain). Two nodes of depth `>= delta`, holding stored labels of different partitions, are never nested. -/
theorem local_outputs_not_nested {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c) {w w' l l' : Label}
    (hw : δ ≤ w.length) (hw' : δ ≤ w'.length) (hl : l ∈ c.support) (hwl : AncOrSelf w l)
    (hl' : l' ∈ c.support) (hw'l' : AncOrSelf w' l') (hp : part l ≠ part l') :
    ¬ AncOrSelf w w' ∧ ¬ AncOrSelf w' w := by
  sorry

/-- **The atoms partition the nonempty sample.** In a family of pairwise non-nested nodes, a label lies below at
most one of them. -/
theorem atom_unique {W : Set Label} (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ AncOrSelf w w')
    {l w w' : Label} (hw : w ∈ W) (hw' : w' ∈ W) (h : AncOrSelf w l) (h' : AncOrSelf w' l) : w = w' := by
  sorry

/-! ### Part 2a: raising the emitted subtrees -/

/-- In a non-nested family `E`, for `e ∈ E`, `raise E e` is `truncate k e` for some `k ≤ e.length` with
`Alone E e (truncate k e)`, and `Alone E e (truncate j e)` fails for every `j < k`. -/
theorem raise_props {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e') {e : Label}
    (he : e ∈ E) : ∃ k, k ≤ e.length ∧ raise E e = truncate k e ∧ Alone E e (truncate k e) ∧
      ∀ j < k, ¬ Alone E e (truncate j e) := by
  sorry

/-- If every stored label below `r` is below `e`, and `e` is below `r`, they hold the same points. -/
theorem mass_eq_of_sub {r e : Label} (hre : AncOrSelf r e)
    (hsub : ∀ l ∈ c.support, AncOrSelf r l → AncOrSelf e l) : mass c r = mass c e := by
  sorry

/-- **The raised set satisfies Lem-Merge's (b), (c) and coverage.** -/
theorem raised_spec (hc : AtDepth D c) {E : Set Label}
    (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcap : ∀ e ∈ E, mass c e ≤ cap)
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) :
    (∀ e ∈ E, mass c (raise E e) ≤ cap) ∧
    (∀ e ∈ E, raise E e = [] ∨ cap < mass c (parent (raise E e))) ∧
    (∀ l ∈ c.support, ∃ e ∈ E, truncate (raise E e).length l = raise E e) := by
  sorry

/-- **Lem-Merge from the walk's properties.** If the emitted set `E` is non-nested, each emitted subtree holds at
most `cap` points and at least one, `E` covers every stored label, and every common ancestor of two distinct
emitted subtrees holds more than `cap` points, then the raised outputs are exactly the leaves of `s*` holding
points. -/
theorem raised_eq_leaves (hc : AtDepth D c) {E : Set Label}
    (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcap : ∀ e ∈ E, mass c e ≤ cap)
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) :
    (∀ w ∈ raise E '' E, IsLeaf cap c w) ∧ (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ raise E '' E) := by
  sorry

/-! ### Part 2b: the walk `W(0)` (Scala `maximalCountSubtreeGeneration`, depth limit `0`) -/

/-- `#` decreases down the tree, in ancestor-or-self form. -/
theorem mass_mono (hc : AtDepth D c) {u v : Label} (h : AncOrSelf u v) : mass c v ≤ mass c u := by
  sorry

/-- `Heavy cap c` is symmetric: `Heavy cap c a b` gives `Heavy cap c b a`. -/
theorem heavy_symm {a b : Label} (h : Heavy cap c a b) : Heavy cap c b a := by
  sorry

/-- If consecutive members of `a :: t` are `Heavy` (`ConsecHeavy cap c`), so are those of `t`. -/
theorem consecHeavy_tail {a : Label} {t : List Label} (h : ConsecHeavy cap c (a :: t)) : ConsecHeavy cap c t := by
  sorry

/-- **The walk's properties** (Lem-Merge (a) and the bookkeeping): from an invariant state, the emitted list,
preceded by the last emitted subtree, is strictly left-right sorted with heavy consecutive pairs; every emitted
subtree holds at most `cap` points and at least one; and the current subtree and all remaining atoms lie below
emitted subtrees. -/
theorem walk_spec (hc : AtDepth D c) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInv cap c e w rest →
      (∀ o ∈ walk cap c e w rest, mass c o ≤ cap ∧ 0 < mass c o) ∧
      (e.toList ++ walk cap c e w rest).Pairwise IsStrictLeftOf ∧
      ConsecHeavy cap c (e.toList ++ walk cap c e w rest) ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walk cap c e w rest, AncOrSelf o y) := by
  sorry

/-- **Contiguity lifts (a) to all pairs.** In a strictly left-right sorted list whose consecutive members are
`Heavy`, every two distinct members are `Heavy`. -/
theorem pairHeavy_of_consec : ∀ (l : List Label), l.Pairwise IsStrictLeftOf → ConsecHeavy cap c l →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Heavy cap c a b := by
  sorry

/-- **Lem-Merge (the driver walk `W(0)`).** Over atoms listed in strictly left-right order, each holding at most
`cap` points and at least one, and together covering every stored label, the merge's output is exactly the set of
leaves of `s*` that hold points. -/
theorem lem_merge (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hcapA : ∀ x ∈ x0 :: rest, mass c x ≤ cap) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ w ∈ mergeOutput cap c x0 rest, IsLeaf cap c w) ∧
    (∀ u, IsLeaf cap c u → 0 < mass c u → u ∈ mergeOutput cap c x0 rest) ∧
    (∀ w ∈ mergeOutput cap c x0 rest, 0 < mass c w) := by
  sorry

/-! ### Part 3: the local walks `W(delta)` and the driver's atoms -/

/-- **The local walk's properties**: sorted output, each emitted subtree within `cap`, nonempty and of depth
`>= delta`, and coverage. -/
theorem walkD_spec (hc : AtDepth D c) (δ : ℕ) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvD δ cap c e w rest →
      (∀ o ∈ walkD δ cap c e w rest, mass c o ≤ cap ∧ 0 < mass c o ∧ δ ≤ o.length) ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walkD δ cap c e w rest, AncOrSelf o y) := by
  sorry

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` is `truncate k e` for some `k` with
`δ ≤ k ≤ e.length` and `Alone E e (truncate k e)`. -/
theorem raiseD_props {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) :
    ∃ k, δ ≤ k ∧ k ≤ e.length ∧ raiseD δ E e = truncate k e ∧ Alone E e (truncate k e) := by
  sorry

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` is an ancestor-or-self of `e`. -/
theorem raiseD_anc {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) : AncOrSelf (raiseD δ E e) e := by
  sorry

/-- In a non-nested family `E`, for `e ∈ E` with `δ ≤ e.length`, `raiseD δ E e` has depth at least `δ`. -/
theorem raiseD_depth {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) : δ ≤ (raiseD δ E e).length := by
  sorry

/-- Raising within a partition keeps the partition's points. -/
theorem mass_raiseD {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) (hδ : δ ≤ e.length) :
    mass c (raiseD δ E e) = mass c e := by
  sorry

/-- Distinct raised outputs of one partition are not nested. -/
theorem raiseD_not_nested {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e e' : Label} (he : e ∈ E) (he' : e' ∈ E) (hδ : δ ≤ e.length) (hδ' : δ ≤ e'.length) (hne : e ≠ e') :
    ¬ AncOrSelf (raiseD δ E e) (raiseD δ E e') := by
  sorry

/-- `l` is a stored label of the local count map `localCounts part p c` exactly when it is a stored label of `c` and
`part l = p`. -/
theorem mem_support_localCounts {part : Label → ℕ} {p : ℕ} {l : Label} :
    l ∈ (localCounts part p c).support ↔ l ∈ c.support ∧ part l = p := by
  sorry

/-- If `c` is a count map at depth `D`, so is every local count map `localCounts part p c`. -/
theorem atDepth_localCounts (hc : AtDepth D c) (part : Label → ℕ) (p : ℕ) :
    AtDepth D (localCounts part p c) := by
  sorry

/-- **A partition's local walk** over its stored labels in strictly left-right order (under (G), `delta <= D`):
its emitted subtrees are non-nested, each within `cap` locally, nonempty and of depth `>= delta`, and they cover
the partition's stored labels. -/
theorem local_walk_props (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) :
    (∀ e ∈ emittedD δ cap (localCounts part p c) x0 rest, ∀ e' ∈ emittedD δ cap (localCounts part p c) x0 rest,
      e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ emittedD δ cap (localCounts part p c) x0 rest,
      mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ emittedD δ cap (localCounts part p c) x0 rest, AncOrSelf e l) := by
  sorry

section Driver

variable {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
  (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
  (hloc : ∀ p, ∀ e ∈ E p,
    mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
  (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
include hE hloc hcovL

/-- **Every driver atom holds at most `cap` points and at least one, globally** (local count = global count under
a safe `delta`). -/
theorem driver_atom_props (hsafe : SafeDepth part δ c) {y : Label} (hy : y ∈ driverAtoms δ E) :
    mass c y ≤ cap ∧ 0 < mass c y := by
  sorry

/-- **The driver atoms cover every stored label.** -/
theorem driver_atoms_cover : ∀ l ∈ c.support, ∃ y ∈ driverAtoms δ E, AncOrSelf y l := by
  sorry

/-- **The driver atoms form an antichain** (so the driver's `leftRightOrd` sort, MergeEstimator L314, sorts an
antichain): within a partition by the raising, across partitions by safety. -/
theorem driver_atoms_antichain (hsafe : SafeDepth part δ c) {y y' : Label} (hy : y ∈ driverAtoms δ E)
    (hy' : y' ∈ driverAtoms δ E) (hne : y ≠ y') : ¬ AncOrSelf y y' := by
  sorry

end Driver

/-! ### Subtree partitioning gives a safe depth limit -/

/-- **Subtree partitioning is safe.** Let `root l` be the subtree root above the stored label `l`, the roots
pairwise non-nested and of depth at most `delta`, and `part l = assign (root l)`. Then `SafeDepth part delta c`:
every node of depth `>= delta` has all its stored labels below one root, hence on one machine. -/
theorem safeDepth_of_roots {part : Label → ℕ} {δ : ℕ} {R : Set Label}
    (hR : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ¬ AncOrSelf r r') (hdepth : ∀ r ∈ R, r.length ≤ δ)
    (root : Label → Label) (hroot : ∀ l ∈ c.support, root l ∈ R ∧ AncOrSelf (root l) l)
    (assign : Label → ℕ) (hpart : ∀ l ∈ c.support, part l = assign (root l)) : SafeDepth part δ c := by
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeWalk
