/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.BottomUp
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.StreamCounts
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder

/-!
# Lem-Merge, as written: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeLemma (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. The module has no definition, so it has no Defs layer of its own: this file imports only the Defs
layers of BottomUp (`MergeQueue`, `Stopped`), Consistency (`SEBTerminal`), MergeNoGDist (`localWalk`), Exact
(`ReachIn`, `SEBStep`), MergeWalk (`mergeOutput`, `walkD`, `emittedD`, `raiseD`, `SafeDepth`, `localCounts`,
`driverAtoms`), Stream (`streamWalk`, `streamOutput`, `streamBuf`), StreamCounts (`streamWalkC`), ThresholdPaving
(`CondG`, `IsLeaf`, `leavesOf`), CountMap (`CountMap`, `AtDepth`, `mass`, `total`) and Labels (`Label`,
`IsStrictLeftOf`, `AncOrSelf`), and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's (which imports no tactic file), so
that each statement (the count map's support and values, `Finset.Nonempty`, the set-builder `{o | ...}`, the order on
`ℕ`) elaborates with the same instances on both sides. The `variable` line and the `open` lines are part of the
statements and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.MergeLemma` of ProveDog's v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.MergeLemma`), after the proofs. No theorem sits in a Defs layer, so all three
are here. Their text is the v4.32 text, unchanged: no statement writes a declaration of the closure in full. The
namespaces opened move from `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving` and `L1MDE.MergeWalk` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving` and
`ProveDog.DecisionTheory.L1MDE.MergeWalk`; the selective `open`s of `L1MDE.Exact` and of the older namespaces
`ProveDog.L1MDE.Stream` and `ProveDog.L1MDE.Stream.Counts` (where the definitions have no alias) move to
`ProveDog.DecisionTheory.L1MDE.Exact`, `ProveDog.DecisionTheory.L1MDE.Stream` and
`ProveDog.DecisionTheory.L1MDE.StreamCounts`. Every selective `open` here names only definitions (`ReachIn`, `SEBStep`;
`MergeQueue`, `Stopped`; `SEBTerminal`; `localWalk`; `streamWalk`, `streamOutput`, `streamBuf`; `streamWalkC`): the
theorems the source also opened (Exact's `thm_exact_merge`, BottomUp's `lem_bottomUp`, SEBLemma's `lem_seb_fin`,
MergeNoGDist's `localWalk_props`, `local_walk_props_noG` and `driver_atom_mass_local`, MergeNoGLemma's
`exists_sorted_listing`, Stream's `lem_merge_iii_partition`, StreamCounts' `lem_merge_iii_counts`) live in proof
modules, which this layer never imports, and no statement names them. SEBLemma and MergeNoGLemma have no Defs layer and
no statement uses their names, so neither is imported nor opened here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeLemma

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk
open ProveDog.DecisionTheory.L1MDE.Exact (ReachIn SEBStep)
open ProveDog.DecisionTheory.L1MDE.BottomUp (MergeQueue Stopped)
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)
open ProveDog.DecisionTheory.L1MDE.Stream (streamWalk streamOutput streamBuf)
open ProveDog.DecisionTheory.L1MDE.StreamCounts (streamWalkC)

variable {D cap : ℕ} {c : CountMap}

/-- **(G) from the atoms** (Lem-Merge (i), "Then (G) holds"). If every atom holds at most `cap` points and every stored
label lies below an atom, then every depth-`D` cell holds at most `cap` points: a stored depth-`D` label lies below an
atom, so its count is at most the atom's. -/
theorem condG_of_atoms (hc : AtDepth D c) {A : List Label} (hcapA : ∀ x ∈ A, mass c x ≤ cap)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ A, AncOrSelf x l) : CondG D cap c := by
  sorry

/-- **The streaming walk's counts, raised** (Lem-Merge (iii), "emits and raises exactly what `W(δ)` emits and raises",
with Dfn-Walk's output counts `#_W(r_j) = #_W(e_j)` of Lem-CountWalk (c)). On partition `p`'s stored labels
`x0 :: rest` in left-right order, with `δ ≤ D`: the streaming walk emits `W(δ)`'s emitted subtrees, each with its count
(StreamCounts' `lem_merge_iii_counts`); each raised output of `W(δ)` holds exactly the points of its emitted subtree,
holds a point and has depth `≥ δ` (MergeWalk's `mass_raiseD` and `raiseD_depth`, on MergeNoGDist's
`local_walk_props_noG`); so the streaming walk's emitted subtrees, raised, with the counts it carries, are `W(δ)`'s
outputs with their counts. -/
theorem raised_counts_props (hc : AtDepth D c) {part : Label → ℕ} {p δ : ℕ} (hδD : δ ≤ D)
    (x0 : Label) (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) :
    streamWalkC δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) rest =
        (walkD δ cap (localCounts part p c) none x0 rest).map (fun o => (o, mass (localCounts part p c) o)) ∧
      (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest,
        mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e) =
            mass (localCounts part p c) e ∧
          0 < mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e) ∧
          δ ≤ (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e).length) ∧
      (streamWalkC δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) rest).map
          (fun q => (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) q.1, q.2)) =
        (walkD δ cap (localCounts part p c) none x0 rest).map
          (fun o => (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o,
            mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o))) := by
  sorry

/-- **Lem-Merge, as written** (the merge computes the threshold paving).
(i) One list. Let the atoms `x0 :: rest`, in left-right order, each hold between `1` and `cap` points (`κ = #`), and
let every stored label lie below an atom. Then (G) holds, and `W(0)` returns exactly the leaves of `s*` that hold
points (each with its count `#`). They are the stored leaves of the output of the merge queue (Lem-BottomUp) and of the
terminal state of every run of SEBTreeMC with leaf cap `mbar > D floor(n'/(cap+1))`, whatever its tie-breaking
(Lem-SEB). In particular the stored labels meet these hypotheses when (G) holds.
(ii) Distributed. Assume (G), let `δ ≤ D` be safe for `part`, and let each partition list its stored labels in
left-right order (any grouping, empty partitions included). Each partition runs `W(δ)`; the driver collects the raised
outputs. Then they form an antichain, and the driver's left-right sort of them exists (when a label is stored); the
count of each on its partition is its global count, between `1` and `cap`; between them they hold every stored label;
and the driver's `W(0)` over any left-right listing of them returns exactly the leaves of `s*` that hold points.
(iii) Streaming. On a partition's stored labels arriving in left-right order, the streaming walk emits exactly what
`W(δ)` emits, each with its count, raises exactly what `W(δ)` raises, carrying the counts of `W(δ)`'s raised output,
and its buffer never holds more than `cap + 1` records. -/
theorem lem_merge_book (hc : AtDepth D c) :
    -- (i) one list
    (∀ (x0 : Label) (rest : List Label), (x0 :: rest).Pairwise IsStrictLeftOf →
      (∀ x ∈ x0 :: rest, 0 < mass c x) → (∀ x ∈ x0 :: rest, mass c x ≤ cap) →
      (∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) →
        CondG D cap c ∧
        (∀ u, u ∈ mergeOutput cap c x0 rest ↔ IsLeaf cap c u ∧ 0 < mass c u) ∧
        ((∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x ∧ Stopped cap c (θ k)) ∧
          ∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x → Stopped cap c (θ k) →
            ∀ u, u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf (θ k) ∧ 0 < mass c u) ∧
        ∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
          (∃ S : Finset Label, SEBTerminal D cap mbar c S) ∧
          (∀ S : Finset Label, SEBTerminal D cap mbar c S →
            ∀ u, u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf S ∧ 0 < mass c u) ∧
          ∀ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S → (¬ ∃ S', SEBStep D cap mbar c S S') →
            ∀ u, u ∈ mergeOutput cap c x0 rest ↔ u ∈ leavesOf S ∧ 0 < mass c u) ∧
    -- (i), in particular: the stored labels under (G)
    (∀ (x0 : Label) (rest : List Label), (∀ l, l ∈ c.support ↔ l ∈ x0 :: rest) → CondG D cap c →
      (∀ x ∈ x0 :: rest, 0 < mass c x) ∧ (∀ x ∈ x0 :: rest, mass c x ≤ cap) ∧
        ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) ∧
    -- (ii) distributed
    (CondG D cap c → ∀ (part : Label → ℕ) (δ : ℕ), δ ≤ D → SafeDepth part δ c →
      ∀ xs : ℕ → List Label, (∀ p, (xs p).Pairwise IsStrictLeftOf) →
      (∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p) →
        (∀ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
          ∀ y' ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
            y ≠ y' → ¬ AncOrSelf y y') ∧
        (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
          ∀ y, y ∈ y0 :: ys ↔
            y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
        (∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
          mass (localCounts part p c) (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) =
              mass c (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) ∧
            0 < mass c (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) ∧
            mass c (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) ≤ cap) ∧
        (∀ l ∈ c.support, ∃ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}),
          AncOrSelf y l) ∧
        ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
          (∀ y, y ∈ y0 :: ys ↔
            y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
          ∀ u, u ∈ mergeOutput cap c y0 ys ↔ IsLeaf cap c u ∧ 0 < mass c u) ∧
    -- (iii) streaming
    (∀ (part : Label → ℕ) (p δ : ℕ), δ ≤ D → ∀ (x0 : Label) (rest : List Label),
      (x0 :: rest).Pairwise IsStrictLeftOf → (∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) →
        streamWalk δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) rest =
            walkD δ cap (localCounts part p c) none x0 rest ∧
          streamWalkC δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) rest =
            (walkD δ cap (localCounts part p c) none x0 rest).map (fun o => (o, mass (localCounts part p c) o)) ∧
          streamOutput δ cap (localCounts part p c) x0 rest =
            (walkD δ cap (localCounts part p c) none x0 rest).map
              (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest)) ∧
          (∀ e ∈ walkD δ cap (localCounts part p c) none x0 rest,
            mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e) =
                mass (localCounts part p c) e ∧
              0 < mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e) ∧
              δ ≤ (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) e).length) ∧
          (streamWalkC δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) rest).map
              (fun q => (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) q.1, q.2)) =
            (walkD δ cap (localCounts part p c) none x0 rest).map
              (fun o => (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o,
                mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o))) ∧
          streamBuf δ cap (localCounts part p c) none x0 ((localCounts part p c) x0) 0 rest ≤ cap + 1) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeLemma
