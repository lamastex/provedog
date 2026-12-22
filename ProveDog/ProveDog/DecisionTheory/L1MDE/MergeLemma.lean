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
public import ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder

/-!
# Lem-Merge, as written: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeLemma. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no
definition, so it has no Defs layer of its own. Its three theorems, `condG_of_atoms`, `raised_counts_props` and
`lem_merge_book`, are stated, with the same names, the same statements and unproved bodies, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeLemma`, which this module never imports. It imports the
Statements layer's own Defs layers (BottomUp, Consistency, MergeNoGDist, Exact, MergeWalk, Stream, StreamCounts,
ThresholdPaving, CountMap and Labels) and its four Mathlib files (no tactic file: every tactic used here is Lean core's;
the one Mathlib name used, `Finsupp.mem_support_iff`, is in `Mathlib.Data.Finsupp.Defs`); and the proof modules of
BottomUp (`lem_bottomUp`), SEBLemma (`lem_seb_fin`), MergeNoGDist (`localWalk_props`, `local_walk_props_noG`,
`driver_atom_mass_local`), MergeNoGLemma (`exists_sorted_listing`), Exact (`thm_exact_merge`), MergeWalk (`lem_merge`,
`mass_raiseD`, `raiseD_depth`, `mass_mono`, `mem_support_localCounts`, `atDepth_localCounts`, `mass_localCounts`,
`driver_atom_props`, `driver_atoms_cover`, `driver_atoms_antichain`), Stream (`lem_merge_iii_partition`), StreamCounts
(`lem_merge_iii_counts`), ThresholdPaving (`mass_eq_apply_of_depth`, `mem_leafSet`, `isLeafD_iff`) and Labels
(`ancOrSelf_refl`), for their frozen theorems, cited, never re-proved.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/MergeLemma.lean` (namespace `ProveDog.DecisionTheory.L1MDE.MergeLemma`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.MergeWalk`, `IasCert.L1MDE.Exact`, `ProveDog.L1MDE.Stream` and `ProveDog.L1MDE.Stream.Counts` read as the
release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk`, `ProveDog.DecisionTheory.L1MDE.Exact`, `ProveDog.DecisionTheory.L1MDE.Stream`
and `ProveDog.DecisionTheory.L1MDE.StreamCounts`. The proof modules of MergeNoGLemma, Stream and StreamCounts are
ported in parallel and are cited by their frozen Statements names. The statements are unchanged, and every proof is
still the source's composition of the cited theorems. Every hypothesis is the statement's own. Where a proof departs
from the source's:
- Consistency's proof module is not ported in this stage (it also holds the measure-theoretic `thm_consistency`), so
  this module imports only its Defs layer, for `SEBTerminal`, the one Consistency name the statements use (the source
  imported the proof module for that name only). SEBLemma's `lem_seb_fin` supplies every `SEBTerminal` fact used (a
  terminal state exists; a terminal state is `s*_D` when `mbar > D floor(n'/(cap+1))`), as in the source.
- The opens are the Statements layer's, which name definitions only; the theorems the source opened beside them
  (`thm_exact_merge`, `lem_bottomUp`, `lem_seb_fin`, `localWalk_props`, `local_walk_props_noG`,
  `driver_atom_mass_local`, `exists_sorted_listing`, `lem_merge_iii_partition`, `lem_merge_iii_counts`) are opened by
  selective `open`s below them, in their release namespaces.
- Order lemmas on `ℕ`: `le_trans` and `le_of_eq` (`condG_of_atoms`; `lem_merge_book` (ii), the local cap of a kept
  stored label) become `Nat.le_trans` and `Nat.le_of_eq`; `lt_of_le_of_lt` (`lem_merge_book` (i), `0 < mbar`) becomes
  `Nat.lt_of_le_of_lt`.
- One private helper, `mergeLemma_map_pair_aux`, re-proves by induction on the list the source's `List.map_map` and
  `List.map_congr_left` step (`raised_counts_props`, its last clause).
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `condG_of_atoms` (`rw [h0]` with `Nat.zero_le` against `omega`); `raised_counts_props`, its last clause
  (`rw [hcnt, List.map_map]`, `List.map_congr_left` and `mass_raiseD` against `congrArg` of `hcnt` composed with
  `mergeLemma_map_pair_aux`); `lem_merge_book` (i) (`Nat.lt_of_le_of_lt` against `omega`, for `0 < mbar`); and, in the
  helper `mergeLemma_map_pair_aux` (no source step), `rfl` against `simp only [List.map_nil]` on the empty list and
  `simp only [List.map_cons, ...]` against a `show` of the unfolded maps closed by `rw` on a cons.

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
open ProveDog.DecisionTheory.L1MDE.Exact (thm_exact_merge)
open ProveDog.DecisionTheory.L1MDE.BottomUp (lem_bottomUp)
open ProveDog.DecisionTheory.L1MDE.SEBLemma (lem_seb_fin)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk_props local_walk_props_noG driver_atom_mass_local)
open ProveDog.DecisionTheory.L1MDE.MergeNoGLemma (exists_sorted_listing)
open ProveDog.DecisionTheory.L1MDE.Stream (lem_merge_iii_partition)
open ProveDog.DecisionTheory.L1MDE.StreamCounts (lem_merge_iii_counts)

variable {D cap : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module) -/

/-- Pairing each node with one count and then moving the first coordinate by `f` is pairing each node's image under
`f` with another count, when the two counts agree across `f` on the list (the source's `List.map_map` and
`List.map_congr_left` step, re-proved by induction on the list). -/
private theorem mergeLemma_map_pair_aux (f : Label → Label) (g k : Label → ℕ) (L : List Label)
    (hL : ∀ o ∈ L, g o = k (f o)) :
    (L.map (fun o => (o, g o))).map (fun q => (f q.1, q.2)) = L.map (fun o => (f o, k (f o))) := by
  induction L with
  | nil =>
    first
    | rfl
    | (simp only [List.map_nil]; done)
  | cons a L ih =>
    have h1 : g a = k (f a) := hL a (List.Mem.head _)
    have h2 := ih (fun o ho => hL o (List.Mem.tail _ ho))
    first
    | (simp only [List.map_cons, h1, h2]; done)
    | (show (f a, g a) :: (L.map (fun o => (o, g o))).map (fun q => (f q.1, q.2)) =
          (f a, k (f a)) :: L.map (fun o => (f o, k (f o)))
       rw [h1, h2])

/-! ### Two small lemmas -/

/-- **(G) from the atoms** (Lem-Merge (i), "Then (G) holds"). If every atom holds at most `cap` points and every stored
label lies below an atom, then every depth-`D` cell holds at most `cap` points: a stored depth-`D` label lies below an
atom, so its count is at most the atom's. -/
theorem condG_of_atoms (hc : AtDepth D c) {A : List Label} (hcapA : ∀ x ∈ A, mass c x ≤ cap)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ A, AncOrSelf x l) : CondG D cap c := by
  intro l hl
  by_cases h0 : c l = 0
  · first
    | (rw [h0]
       exact Nat.zero_le cap)
    | omega
  · obtain ⟨x, hx, hxl⟩ := hcovA l (Finsupp.mem_support_iff.2 h0)
    exact Nat.le_trans (Nat.le_of_eq (mass_eq_apply_of_depth hc hl).symm)
      (Nat.le_trans (mass_mono hc hxl) (hcapA x hx))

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
  -- the emitted counts (StreamCounts' `lem_merge_iii_counts`, on the partition's stored labels)
  have hcl := atDepth_localCounts hc part p
  have hκ : ∀ y ∈ x0 :: rest, (localCounts part p c) y = mass (localCounts part p c) y :=
    fun y hy => (mass_eq_apply_of_depth hcl (hcl y ((hlist y).2 hy))).symm
  have hcovA : ∀ l ∈ (localCounts part p c).support, ∃ y ∈ x0 :: rest, AncOrSelf y l :=
    fun l hl => ⟨l, (hlist l).1 hl, ancOrSelf_refl l⟩
  have hcnt := (lem_merge_iii_counts δ cap (κ := localCounts part p c) x0 rest hsort hκ hcovA).1
  -- the emitted set of `W(δ)`: non-nested, each of depth `≥ δ`, covering (MergeNoGDist's `local_walk_props_noG`)
  obtain ⟨hE, hloc, hcov⟩ := local_walk_props_noG (cap := cap) hc hδD x0 rest hsort hlist
  have hE' : ∀ e ∈ emittedD δ cap (localCounts part p c) x0 rest,
      ∀ e' ∈ emittedD δ cap (localCounts part p c) x0 rest, e ≠ e' → ¬ AncOrSelf e e' :=
    fun e he e' he' hne => hE e he e' he' hne
  have hcov' : ∀ l ∈ (localCounts part p c).support,
      ∃ e ∈ emittedD δ cap (localCounts part p c) x0 rest, AncOrSelf e l := by
    intro l hl
    obtain ⟨e, he, hel⟩ := hcov l hl
    exact ⟨e, he, hel⟩
  refine ⟨hcnt, fun e he => ?_, ?_⟩
  · -- a raised output keeps the points of its emitted subtree (MergeWalk's `mass_raiseD`)
    obtain ⟨hpos, hδe, -⟩ := hloc e he
    have heE : e ∈ emittedD δ cap (localCounts part p c) x0 rest := he
    have hmeq := mass_raiseD hE' hcov' heE hδe
    refine ⟨hmeq, ?_, raiseD_depth hE' heE hδe⟩
    rw [hmeq]
    exact hpos
  · -- the streamed subtrees, raised, with the counts they carry
    first
    | (rw [hcnt, List.map_map]
       apply List.map_congr_left
       intro o ho
       have hoE : o ∈ emittedD δ cap (localCounts part p c) x0 rest := ho
       show (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o, mass (localCounts part p c) o) =
         (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o,
           mass (localCounts part p c) (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) o))
       rw [mass_raiseD hE' hcov' hoE (hloc o ho).2.1]
       done)
    | exact (congrArg (List.map (fun q : Label × ℕ =>
          (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest) q.1, q.2))) hcnt).trans
        (mergeLemma_map_pair_aux (raiseD δ (emittedD δ cap (localCounts part p c) x0 rest))
          (mass (localCounts part p c)) (mass (localCounts part p c)) _
          (fun o ho => (mass_raiseD hE' hcov'
            (show o ∈ emittedD δ cap (localCounts part p c) x0 rest from ho) (hloc o ho).2.1).symm))

/-! ### Lem-Merge, as written -/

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
  refine ⟨fun x0 rest hsort hposA hcapA hcovA => ?_, fun x0 rest hlist hG => ?_,
    fun hG part δ hδD hsafe xs hxs hlistp => ?_, fun part p δ hδD x0 rest hsort hlist => ?_⟩
  · -- (i): (G) from the atoms; the walk returns the point-holding leaves of `s*` (`lem_merge`); under (G) these are the
    -- stored leaves of `s*_D`, the stop of the merge queue (`lem_bottomUp`) and of SEBTreeMC (`lem_seb_fin`,
    -- `thm_exact_merge`)
    have hG : CondG D cap c := condG_of_atoms hc hcapA hcovA
    obtain ⟨hA, hB, hpos⟩ := lem_merge hc x0 rest hsort hcapA hposA hcovA
    have hleaf : ∀ u, u ∈ mergeOutput cap c x0 rest ↔ IsLeaf cap c u ∧ 0 < mass c u :=
      fun u => ⟨fun hu => ⟨hA u hu, hpos u hu⟩, fun h => hB u h.1 h.2⟩
    have hL : ∀ u, u ∈ leafSet D cap c ↔ IsLeaf cap c u := fun u => (mem_leafSet hc).trans (isLeafD_iff hc hG)
    have hstar : ∀ u, u ∈ mergeOutput cap c x0 rest ↔ u ∈ leafSet D cap c ∧ 0 < mass c u :=
      fun u => (hleaf u).trans ⟨fun h => ⟨(hL u).2 h.1, h.2⟩, fun h => ⟨(hL u).1 h.1, h.2⟩⟩
    refine ⟨hG, hleaf, ⟨(lem_bottomUp (cap := cap) hc).1, fun k θ x hq hs u => ?_⟩, fun mbar hm => ?_⟩
    · rw [((lem_bottomUp (cap := cap) hc).2.2 k θ x hq).1 hs]
      exact hstar u
    · have hmbar : 0 < mbar := by
        first
        | exact Nat.lt_of_le_of_lt (Nat.zero_le _) hm
        | omega
      refine ⟨(lem_seb_fin (cap := cap) hc hmbar).1, fun S hS u => ?_,
        fun k S hr hstop u => thm_exact_merge hc hG hm x0 rest hsort hcapA hposA hcovA hr hstop u⟩
      rw [(((lem_seb_fin (cap := cap) hc hmbar).2.2 S hS).2.2.1 hm).2]
      exact hstar u
  · -- (i), in particular: under (G) each stored label holds between `1` and `cap` points, and they cover themselves
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ⟨l, (hlist l).1 hl, ancOrSelf_refl l⟩⟩
    · have hxs := (hlist x).2 hx
      rw [mass_eq_apply_of_depth hc (hc x hxs)]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hxs)
    · have hxs := (hlist x).2 hx
      rw [mass_eq_apply_of_depth hc (hc x hxs)]
      exact hG x (hc x hxs)
  · -- (ii): the local walks' properties (MergeNoGDist's `localWalk_props`; under (G) a stored label kept as an output
    -- holds at most `cap` points, globally and so locally by safety), then MergeWalk's driver lemmas and `lem_merge`
    have hE : ∀ p : ℕ, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
        ∀ e' ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), e ≠ e' → ¬ AncOrSelf e e' :=
      fun p e he e' he' hee => (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).1 e he e' he' hee
    have hloc : ∀ p : ℕ, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
        mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length := by
      intro p e he
      obtain ⟨hpos, hδe, hor⟩ := (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).2.1 e he
      refine ⟨?_, hpos, hδe⟩
      rcases hor with hle | hmem
      · exact hle
      · obtain ⟨hes, hep⟩ := mem_support_localCounts.1 hmem
        have hglob := mass_localCounts hsafe hδe hes (ancOrSelf_refl e)
        rw [hep] at hglob
        rw [hglob]
        exact Nat.le_trans (Nat.le_of_eq (mass_eq_apply_of_depth hc (hc e hes))) (hG e (hc e hes))
    have hlocD : ∀ p : ℕ, ∀ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label),
        0 < mass (localCounts part p c) e ∧ δ ≤ e.length :=
      fun p e he => ⟨(hloc p e he).2.1, (hloc p e he).2.2⟩
    have hcovL : ∀ p : ℕ, ∀ l ∈ (localCounts part p c).support,
        ∃ e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label), AncOrSelf e l := by
      intro p l hl
      obtain ⟨e, he, hel⟩ := (localWalk_props (cap := cap) hc hδD (xs p) (hxs p) (hlistp p)).2.2 l hl
      exact ⟨e, he, hel⟩
    refine ⟨fun y hy y' hy' hyy => driver_atoms_antichain
        (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hE hloc hcovL hsafe hy hy' hyy,
      fun hne => exists_sorted_listing (cap := cap) hc hδD hsafe xs hxs hlistp hne, fun p e he => ?_,
      driver_atoms_cover (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hE hloc hcovL,
      fun y0 ys hsort' hlist u => ?_⟩
    · -- a collected output's count on its partition is its global count, between `1` and `cap`
      have heE : e ∈ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label) := he
      have hy : raiseD δ ({o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} : Set Label) e ∈
          driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) := ⟨p, e, heE, rfl⟩
      have hb := driver_atom_props (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})
        hE hloc hcovL hsafe hy
      exact ⟨driver_atom_mass_local (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})
        (p := p) (e := e) hE hlocD hsafe heE, hb.2, hb.1⟩
    · -- the driver's atoms meet `lem_merge`'s hypotheses
      have hcapA : ∀ y ∈ y0 :: ys, mass c y ≤ cap := fun y hy =>
        (driver_atom_props (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})
          hE hloc hcovL hsafe ((hlist y).1 hy)).1
      have hposA : ∀ y ∈ y0 :: ys, 0 < mass c y := fun y hy =>
        (driver_atom_props (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})
          hE hloc hcovL hsafe ((hlist y).1 hy)).2
      have hcovA : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l := by
        intro l hl
        obtain ⟨y, hy, hyl⟩ := driver_atoms_cover
          (E := fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) hE hloc hcovL l hl
        exact ⟨y, (hlist y).2 hy, hyl⟩
      obtain ⟨hA, hB, hpos⟩ := lem_merge hc y0 ys hsort' hcapA hposA hcovA
      exact ⟨fun hu => ⟨hA u hu, hpos u hu⟩, fun h => hB u h.1 h.2⟩
  · -- (iii): Stream's `lem_merge_iii_partition` on the partition's count map, and the counts (`raised_counts_props`)
    obtain ⟨h1, h2, h3, -⟩ := lem_merge_iii_partition δ cap (atDepth_localCounts hc part p) x0 rest hsort hlist
    obtain ⟨hR0, hR1, hR2⟩ := raised_counts_props (cap := cap) hc hδD x0 rest hsort hlist
    exact ⟨h1, hR0, h2, hR1, hR2, h3⟩

end ProveDog.DecisionTheory.L1MDE.MergeLemma

#print axioms ProveDog.DecisionTheory.L1MDE.MergeLemma.condG_of_atoms
#print axioms ProveDog.DecisionTheory.L1MDE.MergeLemma.raised_counts_props
#print axioms ProveDog.DecisionTheory.L1MDE.MergeLemma.lem_merge_book
