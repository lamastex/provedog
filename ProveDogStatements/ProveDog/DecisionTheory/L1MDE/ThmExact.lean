/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Thm-Exact, exactness under distribution, the capstone: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (this module's, for `distCount`, `seqCount`, `driverCounts`
and `records`; Pipeline's, for `localEmitted`; Exact's, for `ReachIn` and `SEBStep`; MergeWalk's, for `SafeDepth`,
`localCounts`, `driverAtoms`, `walk`, `mergeOutput` and `raiseD`; Scan's, for `Sorted`; DSSC's, whose namespace is
opened as in the source; CertifiedSearch's, for `arc`; Depth's, for `gDepth` and `seqHist`; RangeSafe's, for
`cutDepth`; and those of ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as the proof
module, less the tactic files, so that each statement elaborates to the same term on both sides. The two `variable`
lines are part of the statements and are kept. `list_sum_map_eq_zero`, `list_sum_eq_single` and `list_sum_finsupp_sum`,
proved by structural recursion on the list in the proof module, keep their statements here with a `sorry` body.

Split from ProveDog's v4.32 development module `L1MDE.ThmExact`, after the proofs. The declarations move from the
namespace `ProveDog.L1MDE.ThmExact` to `ProveDog.DecisionTheory.L1MDE.ThmExact`. The namespaces opened move from
`L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.MergeWalk`, `L1MDE.Exact`, `L1MDE.Pipeline`,
`L1MDE.DSSC` and `L1MDE.Scan` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.MergeWalk`,
`ProveDog.DecisionTheory.L1MDE.Exact`, `ProveDog.DecisionTheory.L1MDE.Pipeline`, `ProveDog.DecisionTheory.L1MDE.DSSC`
and `ProveDog.DecisionTheory.L1MDE.Scan`. The statements are otherwise unchanged: Depth's and RangeSafe's names keep
their relative forms `Depth.gDepth`, `Depth.seqHist` and `RangeSafe.cutDepth`, which now resolve to the sibling modules
`ProveDog.DecisionTheory.L1MDE.Depth` and `ProveDog.DecisionTheory.L1MDE.RangeSafe`; CertifiedSearch's `arc`, which
`thm_exact_certified` names in full, is now `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc` (the same definition).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ThmExact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.Pipeline
  ProveDog.DecisionTheory.L1MDE.DSSC ProveDog.DecisionTheory.L1MDE.Scan

variable {R ι : Type*}

/-! ### The count half, over every round -/

/-- **Thm-DSSC (i), for every round.** Under (C), (E) (`hperm`), (S) (`hS`), (R) (`hR`) and a sorted collation
(`hcs`), the distributed count oracle is the sequential one. -/
theorem distCount_eq_seqCount (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x) :
    distCount cells f parts = seqCount cells f recs := by
  sorry

/-! ### The capstone -/

variable {D cap : ℕ} {c : CountMap}

/-- **Thm-Exact.** The merge half (the partitions' local walks `W(delta)`, raised, collected, sorted and walked by the
driver, against SEBTreeMC with `m_n = 1 + ceil(D n / cap)`) and the count half (each round's scans over any
partitioning of the validation records), composed. (i) The merged histogram is the set of point-holding leaves of the
terminal state `S` of SEBTreeMC, the sequential one. (ii)-(iv) Every selection procedure that reads the merged histogram
and the round counts returns, on the distributed run, what it returns on the sequential run. -/
theorem thm_exact {β : Type*} (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set Label → (R → ι → ι → ℕ) → β) :
    mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (mergeOutput cap c y0 ys) (distCount cells f parts) =
        search {u | u ∈ leavesOf S ∧ 0 < mass c u} (seqCount cells f recs) := by
  sorry

/-- **Every grouping.** Two partitionings of the validation records, each meeting (C), (E), (S), give the same count
oracle, hence the same estimate from any selection procedure. -/
theorem thm_exact_regroup {β : Type*} (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts₁ parts₂ : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm₁ : ∀ Θ, (parts₁ Θ).flatten.Perm recs) (hperm₂ : ∀ Θ, (parts₂ Θ).flatten.Perm recs)
    (hS₁ : ∀ Θ, ∀ p ∈ parts₁ Θ, Sorted (p.map (·.1))) (hS₂ : ∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : (R → ι → ι → ℕ) → β) :
    search (distCount cells f parts₁) = search (distCount cells f parts₂) := by
  sorry

/-- **One partition.** The distributed estimate is that of a run with one partition per round, holding all the
records, sorted. -/
theorem thm_exact_one_partition {β : Type*} (cells : R → List Label) (f : R → ι → Label → ℝ)
    (parts : R → List (List (Label × ℕ))) (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1))) (hrecs : Sorted (recs.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : (R → ι → ι → ℕ) → β) :
    search (distCount cells f parts) = search (distCount cells f fun _ => [recs]) := by
  sorry

/-! ### The driver walk over the counts its records carry

The driver receives from the partitions records `(y, cnt y)`: each raised local output `y` with the count its partition
attached. Its count of a node is the sum of the carried counts of the records below the node: the records as a count
map, `driverCounts cnt (y0 :: ys)`. The walk reads counts only at ancestors-or-self of its atoms (`walk_congr`), and
there the records' counts are the global counts (`mass_driverCounts_eq`). -/

/-- **The walk reads only the counts of its atoms' ancestors.** Two count maps that give every ancestor-or-self of a
remaining atom the same count give the same walk. -/
theorem walk_congr {c₁ c₂ : CountMap} (rest : List Label) :
    (∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) →
      ∀ (e : Option Label) (w : Label), walk cap c₁ e w rest = walk cap c₂ e w rest := by
  sorry

/-- **The merge reads only the counts of its atoms' ancestors.** -/
theorem mergeOutput_congr {c₁ c₂ : CountMap} (x0 : Label) (rest : List Label)
    (h : ∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) :
    mergeOutput cap c₁ x0 rest = mergeOutput cap c₂ x0 rest := by
  sorry

/-- `#(u)` of a single record `(y, n)`: `n` if `y` lies at or below `u`, else `0`. -/
theorem mass_single (y : Label) (n : ℕ) (u : Label) :
    mass (Finsupp.single y n) u = if truncate u.length y = u then n else 0 := by
  sorry

theorem driverCounts_cons (cnt : Label → ℕ) (y : Label) (as : List Label) :
    driverCounts cnt (y :: as) = Finsupp.single y (cnt y) + driverCounts cnt as := by
  sorry

/-- The driver's count of a node: the sum of the carried counts of the records at or below it. -/
theorem mass_driverCounts (cnt : Label → ℕ) (as : List Label) (u : Label) :
    mass (driverCounts cnt as) u = (as.map fun y => if truncate u.length y = u then cnt y else 0).sum := by
  sorry

theorem list_sum_map_eq_zero (Q : Label → ℕ) : ∀ t : List Label, (∀ y ∈ t, Q y = 0) → (t.map Q).sum = 0 := by
  sorry

/-- Over a strictly left-right sorted list (no label twice), a sum with one nonzero term is that term. -/
theorem list_sum_eq_single (Q : Label → ℕ) {y₀ : Label} : ∀ (as : List Label), as.Pairwise IsStrictLeftOf →
    y₀ ∈ as → (∀ y ∈ as, y ≠ y₀ → Q y = 0) → (as.map Q).sum = Q y₀ := by
  sorry

/-- A list of sums over one count map is the sum over the map of the list. -/
theorem list_sum_finsupp_sum (v : CountMap) (F : Label → ℕ) (H : Label → Label → ℕ → ℕ)
    (hF : ∀ y, F y = v.sum (H y)) :
    ∀ as : List Label, (as.map F).sum = v.sum fun l n => (as.map fun y => H y l n).sum := by
  sorry

/-- **The atoms partition every count above them.** For atoms in strictly left-right order covering the stored labels,
an ancestor-or-self `u` of an atom holds exactly the points of the atoms at or below it. -/
theorem mass_eq_sum_atoms (as : List Label) (has : as.Pairwise IsStrictLeftOf)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) {u x : Label} (hx : x ∈ as) (hux : AncOrSelf u x) :
    (as.map fun y => if truncate u.length y = u then mass c y else 0).sum = mass c u := by
  sorry

/-- **The driver's counts are the global counts on every node the walk reads.** If each listed atom's record carries
the atom's global count, the driver's count map gives every ancestor-or-self of an atom its global count. -/
theorem mass_driverCounts_eq (cnt : Label → ℕ) (as : List Label) (has : as.Pairwise IsStrictLeftOf)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) (hcnt : ∀ y ∈ as, cnt y = mass c y)
    {u x : Label} (hx : x ∈ as) (hux : AncOrSelf u x) : mass (driverCounts cnt as) u = mass c u := by
  sorry

/-- **Every point-holding leaf lies at or above an atom.** Over atoms within `cap` that cover the stored labels, a leaf
of `s*` holding a point is an ancestor-or-self of one of them (an atom strictly above a leaf would make the leaf's
parent, below the atom, hold more than `cap` points). -/
theorem output_below_atom (hc : AtDepth D c) {as : List Label} (hcapA : ∀ y ∈ as, mass c y ≤ cap)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ as, AncOrSelf y l) {u : Label} (hleaf : IsLeaf cap c u)
    (hpos : 0 < mass c u) : ∃ y ∈ as, AncOrSelf u y := by
  sorry

/-- **The records carry the global counts.** Under a safe `delta`, the count a partition attaches to the raised version
of an emitted subtree (the subtree's local count) is the global count of that driver atom. -/
theorem driver_record_count (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (hsafe : SafeDepth part δ c) (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {y : Label} (hy : y ∈ driverAtoms δ (localEmitted δ cap part c L)) : cnt y = mass c y := by
  sorry

/-- The records of the point-holding leaves of `S` are the sequential merged histogram `Depth.seqHist`. -/
theorem records_leaves (v : CountMap) (S : Finset Label) :
    records v {u | u ∈ leavesOf S ∧ 0 < mass v u} = Depth.seqHist v S := by
  sorry

/-- **Thm-Exact, over the records' own counts.** The hypotheses of `thm_exact`, and the count `cnt y` each driver
record carries, attached by its partition (`hcnt`: the local count of the emitted subtree). The driver walks its
records, reading the counts they carry (`driverCounts`), not the global map. (i) The merged histogram is the set of
point-holding leaves of the terminal state `S` of SEBTreeMC, and its records, each leaf with the count the driver
computes from the records, are those leaves with their counts `#(u)`: `s*` with its stored leaves and their counts.
(ii)-(iv) Every selection procedure that reads the histogram's records and the round counts returns, on the
distributed run, what it returns on the sequential run. -/
theorem thm_exact_records {β : Type*} (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  sorry

/-- **Thm-Exact at every depth past the (G)-depth** (Lem-Depth (iii), "so by Thm-Exact"). The training points are a
count map `c` at a finest depth `M` with (G) there; the run is at a depth `D` with `gDepth <= D <= M`, on the
depth-`D` counts `coarsen D c`, the validation records labelled at `D` (their depth-`M` labels truncated), and the
hypotheses of `thm_exact_records` at `D`. If every round's cells are nodes of `s*` (`hcell`), the distributed run at
`D` returns, for every selection procedure reading the histogram's records and the round counts, what the sequential
run at `M` returns (any terminal run `SM` of SEBTreeMC at `M`). `search` does not read `D`: it is a function of the
records and the round counts alone ((X7)). `hR` is stated on the records labelled at `D`; it holds
whenever the records have depth at least `D` and every cell has depth at most `D` (as `hcell` gives), and is kept as a
hypothesis. -/
theorem thm_exact_depth {β : Type*} {M : ℕ} (hc : AtDepth M c) (hG : CondG M cap c)
    (hgD : Depth.gDepth cap c M ≤ D) (hDM : D ≤ M) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ (coarsen D c))
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p (coarsen D c)).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p (coarsen D c)).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part (coarsen D c) L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part (coarsen D c) L p,
      cnt (raiseD δ (localEmitted δ cap part (coarsen D c) L p) e) = mass (localCounts part p (coarsen D c)) e)
    {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap (1 + (D * total (coarsen D c) + cap - 1) / cap) (coarsen D c) k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total (coarsen D c) + cap - 1) / cap) (coarsen D c) S S')
    {mM kM : ℕ} {SM : Finset Label} (hmM : M * (total c / (cap + 1)) < mM)
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm (recs.map fun r => (truncate D r.1, r.2)))
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs.map (fun r => (truncate D r.1, r.2)), ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
        (distCount cells f parts) =
      search (Depth.seqHist c SM) (seqCount cells f recs) := by
  sorry

/-! ### Any leaf cap, range partitioning, Thm-Certified

Every leaf cap `mbar > D * floor(n' / (cap + 1))`, `cap = 0` included (the earlier theorems fix
`mbar = 1 + ceil(D n' / cap)` and need `cap >= 1`); the instance at range partitioning's least safe depth limit;
Thm-Certified plugged in. -/

/-- **Thm-Exact, any leaf cap**. The statement of `thm_exact` for every run of SEBTreeMC with leaf cap
`mbar > D * floor(n' / (cap + 1))` (Lem-SEB), with no `cap >= 1`. -/
theorem thm_exact_mbar {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set Label → (R → ι → ι → ℕ) → β) :
    mergeOutput cap c y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (mergeOutput cap c y0 ys) (distCount cells f parts) =
        search {u | u ∈ leavesOf S ∧ 0 < mass c u} (seqCount cells f recs) := by
  sorry

/-- **Thm-Exact over the records' own counts, any leaf cap**. The statement of `thm_exact_records` for every run of
SEBTreeMC with leaf cap `mbar > D * floor(n' / (cap + 1))`, with no `cap >= 1`. -/
theorem thm_exact_records_mbar {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  sorry

/-- **Thm-Exact at every depth past the (G)-depth, any leaf cap**. The statement of `thm_exact_depth` for every run
of SEBTreeMC at `D` with leaf cap `mbar > D * floor(n' / (cap + 1))`, with no `cap >= 1`. `search` does not read
`D`. -/
theorem thm_exact_depth_mbar {β : Type*} {M mbar : ℕ} (hc : AtDepth M c) (hG : CondG M cap c)
    (hgD : Depth.gDepth cap c M ≤ D) (hDM : D ≤ M) (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ (coarsen D c))
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p (coarsen D c)).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p (coarsen D c)).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part (coarsen D c) L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part (coarsen D c) L p,
      cnt (raiseD δ (localEmitted δ cap part (coarsen D c) L p) e) = mass (localCounts part p (coarsen D c)) e)
    {k : ℕ} {S : Finset Label}
    (hr : ReachIn D cap mbar (coarsen D c) k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar (coarsen D c) S S')
    {mM kM : ℕ} {SM : Finset Label} (hmM : M * (total c / (cap + 1)) < mM)
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm (recs.map fun r => (truncate D r.1, r.2)))
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs.map (fun r => (truncate D r.1, r.2)), ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
        (distCount cells f parts) =
      search (Depth.seqHist c SM) (seqCount cells f recs) := by
  sorry

/-- **Thm-Exact at range partitioning's least safe depth limit** (the instance at `delta = 1 + max_i |c_i|`). The
stored labels `ls`, in strictly left-right order, are the support of `c`, and the partitioner `part` is read along
them (`RangeSafe`). At `delta = cutDepth part ls` the depth limit is safe (`RangeSafe.safe_cutDepth`, Cor-Safe (b))
and at most `D` (`RangeSafe.cutDepth_le_of_atDepth`: the labels have depth `D`), so the conclusions of
`thm_exact_records_mbar` hold with no hypothesis on `delta`. -/
theorem thm_exact_range {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {ls : List Label} (hls : ls.Pairwise IsStrictLeftOf)
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔
      y ∈ driverAtoms (RangeSafe.cutDepth part ls) (localEmitted (RangeSafe.cutDepth part ls) cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted (RangeSafe.cutDepth part ls) cap part c L p,
      cnt (raiseD (RangeSafe.cutDepth part ls) (localEmitted (RangeSafe.cutDepth part ls) cap part c L p) e) =
        mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
        records c {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
      search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs) := by
  sorry

/-- **Thm-Exact (iv) with Thm-Certified** (the CertifiedSearch selection plugged in). The hypotheses of
`thm_exact_records_mbar`; `search` returns the estimate and `errOf` is its `L1` error. Let the hypotheses of
`CertifiedSearch.thm_certified` hold on the sequential run: along the path (`err`, the step lengths `d`, its end `Lp`),
the scores of the scored states `U` are lower bounds on their errors up to `Δbar`, every gap is settled, and the
sequential estimate meets Thm-Oracle over `U` (`horacle`). Then the DISTRIBUTED estimate's error is at most
`3 (1 + ξ) err t + 3 ε0 + 4 Δbar` at every state `t` of the path. -/
theorem thm_exact_certified {β : Type*} {mbar : ℕ} (hc : AtDepth D c) (hG : CondG D cap c)
    (hm : D * (total c / (cap + 1)) < mbar)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localEmitted δ cap part c L p,
      cnt (raiseD δ (localEmitted δ cap part c L p) e) = mass (localCounts part p c) e)
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap mbar c k S)
    (hstop : ¬ ∃ S', SEBStep D cap mbar c S S')
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) (errOf : β → ℝ)
    (err d score : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i) (herr : ∀ t, 0 ≤ err t)
    (ξ ε0 Δbar : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0) (Lp : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : Lp ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
          max (ξ * (score s + score s' - 2 * Δbar - ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0)
    (horacle : ∀ s ∈ U,
      errOf (search (records c {u | u ∈ leavesOf S ∧ 0 < mass c u}) (seqCount cells f recs)) ≤
        3 * err s + 4 * Δbar) :
    ∀ t ≤ Lp,
      errOf (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
          (distCount cells f parts)) ≤ 3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ThmExact
