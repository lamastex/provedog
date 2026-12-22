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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Lem-Depth, the depth chosen by (G) does not change the estimate: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Depth. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, for `gDepth`
and `seqHist`, and those of Exact, DSSC, ThresholdPaving, CountMap and Labels) and Mathlib, never a proof module, and it
is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are exactly the
proof module's (which imports no tactic file), so that each statement elaborates with the same instances on both sides.

Split from ProveDog's v4.32 development module `L1MDE.Depth`, after the proofs. The names move from the namespace
`ProveDog.L1MDE.Depth` to `ProveDog.DecisionTheory.L1MDE.Depth`, and the namespaces opened from the v4.32 development
modules `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.Exact` and `L1MDE.DSSC` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.Exact` and `ProveDog.DecisionTheory.L1MDE.DSSC`; the statements are otherwise unchanged.
`ancOrSelf_truncate_iff` is this module's own (Raise has a different lemma of the same name, in its own namespace, which
this module neither imports nor opens).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Depth

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.DSSC

/-! ### Counts at a coarser depth -/

/-- Coarsening to depth `d` keeps the count of every node of depth at most `d`. -/
theorem mass_coarsen (d : ℕ) (c : CountMap) {u : Label} (hu : u.length ≤ d) :
    mass (coarsen d c) u = mass c u := by
  sorry

/-- (G) at depth `d`, on the depth-`d` counts, is the bound `#(u) <= cap` for every node of depth `d`. -/
theorem condG_coarsen_iff {cap : ℕ} (d : ℕ) (c : CountMap) :
    CondG d cap (coarsen d c) ↔ ∀ u : Label, u.length = d → mass c u ≤ cap := by
  sorry

/-- **(G) is monotone in the depth** (Lem-Threshold (iii)). With no assumption of (G) anywhere: (G) at `D'`, on the
depth-`D'` counts, implies (G) at every `D >= D'`, on the depth-`D` counts. A depth-`D` node holds at most the points of
its depth-`D'` ancestor (`mass_le_mass_truncate`). This is the monotonicity step 3 of the two-pass count uses when (G)
fails at `D_0`. -/
theorem condG_mono {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D' D : ℕ} (hD : D' ≤ D)
    (h : CondG D' cap (coarsen D' c)) : CondG D cap (coarsen D c) := by
  sorry

/-! ### The (G)-depth -/

theorem le_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {u : Label} (hint : cap < mass c u)
    (hu : u.length < M) : u.length + 1 ≤ gDepth cap c M := by
  sorry

/-- The (G)-depth is at most the finest depth. -/
theorem gDepth_le {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) : gDepth cap c M ≤ M := by
  sorry

/-- **Lem-Depth (i).** Under (G) at the finest depth `M`, (G) holds at `D <= M` exactly when `D` is at least the
(G)-depth. -/
theorem condG_iff_gDepth_le {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) {D : ℕ}
    (hDM : D ≤ M) : CondG D cap (coarsen D c) ↔ gDepth cap c M ≤ D := by
  sorry

/-- (G) holds at the (G)-depth. -/
theorem condG_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) :
    CondG (gDepth cap c M) cap (coarsen (gDepth cap c M) c) := by
  sorry

/-- The (G)-depth is `0` exactly when the root holds at most `cap` points. -/
theorem gDepth_eq_zero_iff {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) :
    gDepth cap c M = 0 ↔ mass c [] ≤ cap := by
  sorry

/-! ### The paving does not depend on the depth past the (G)-depth -/

/-- **Lem-Depth (ii), the internal nodes.** For `gDepth <= D <= M`, the internal nodes of the threshold paving
computed from the depth-`D` counts are those computed from the depth-`M` counts. -/
theorem internalSet_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (hDM : D ≤ M) : internalSet cap (coarsen D c) D = internalSet cap c M := by
  sorry

/-- **Lem-Depth (ii).** For `gDepth <= D <= M`, the threshold paving computed at depth `D` is the one computed at
depth `M`: `s*_D = s*`. -/
theorem leafSet_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (hDM : D ≤ M) : leafSet D cap (coarsen D c) = leafSet M cap c := by
  sorry

/-- Every leaf of `s*` has depth at most the (G)-depth. -/
theorem leaf_length_le_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {u : Label}
    (hu : u ∈ leafSet M cap c) : u.length ≤ gDepth cap c M := by
  sorry

/-- **The deepest leaves of `s*` have depth exactly the (G)-depth** (Lem-Depth (i)-(ii)). Some leaf of `s*` has depth
`gDepth`: the root when no node of depth `< M` is over-full (`gDepth = 0`), and otherwise a child of a deepest over-full
node `v` of depth `< M` (`gDepth = |v| + 1`), which is not in `S_#` since it is deeper than `v`. With
`leaf_length_le_gDepth`, `gDepth` is the largest leaf depth. -/
theorem exists_leaf_length_eq_gDepth {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) :
    ∃ u ∈ leafSet M cap c, u.length = gDepth cap c M := by
  sorry

/-! ### The counts do not depend on the depth past the (G)-depth -/

/-- **Lem-Depth (iii), the leaf of a point.** For a node `l` of depth at most `D`, a label lies below `l` exactly when
its depth-`D` label does. With `l` a leaf of `s*` (depth at most `gDepth <= D`), a point's leaf is the same whether it
is labelled at `D` or at any deeper depth. -/
theorem ancOrSelf_truncate_iff {D : ℕ} {l x : Label} (hl : l.length ≤ D) :
    AncOrSelf l (truncate D x) ↔ AncOrSelf l x := by
  sorry

/-- **Lem-Depth (iii), the counts.** Every leaf of `s*` holds the same number of points (training or validation)
counted at every depth `D` with `gDepth <= D <= M`: the leaf counts `kappa*` are the same (the round counts are
`roundCounts_truncate`'s, under every cell a node of `s*`). -/
theorem leaf_mass_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hgD : gDepth cap c M ≤ D)
    (v : CountMap) {u : Label} (hu : u ∈ leafSet M cap c) : mass (coarsen D v) u = mass v u := by
  sorry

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
  sorry

/-- **Lem-Depth (iii), the merged histogram.** For `gDepth <= D <= M`, the sequential merged histogram computed from
the depth-`D` counts, its point-holding leaves and every leaf count, is the one computed from the depth-`M` counts. -/
theorem seqHist_coarsen {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) (hG : CondG M cap c) {D : ℕ}
    (hgD : gDepth cap c M ≤ D) (hDM : D ≤ M) {mD mM kD kM : ℕ} {SD SM : Finset Label}
    (hmD : D * (total c / (cap + 1)) < mD) (hmM : M * (total c / (cap + 1)) < mM)
    (hrD : ReachIn D cap mD (coarsen D c) kD SD) (hstopD : ¬ ∃ S', SEBStep D cap mD (coarsen D c) SD S')
    (hrM : ReachIn M cap mM c kM SM) (hstopM : ¬ ∃ S', SEBStep M cap mM c SM S') :
    seqHist (coarsen D c) SD = seqHist c SM := by
  sorry

/-- **Lem-Depth (iii), a validation point's set.** When every cell has depth at most `D`, a record lies in the
Yatracos set `A_{θ,ϑ}` (below a cell where `f_θ` exceeds `f_ϑ`) exactly when its depth-`D` label does. -/
theorem inSet_truncate {ι : Type*} {cells : List Label} {D : ℕ} (hcells : ∀ x ∈ cells, x.length ≤ D)
    (f : ι → Label → ℝ) (θ ϑ : ι) (v : Label) :
    InSet cells f θ ϑ (truncate D v) ↔ InSet cells f θ ϑ v := by
  sorry

/-- **Lem-Depth (iii), the counts.** When every cell has depth at most `D`, labelling the validation records at depth
`D` (truncating their labels) leaves every count `N_{θ,ϑ}` unchanged. -/
theorem yCount_truncate {ι : Type*} {cells : List Label} {D : ℕ} (hcells : ∀ x ∈ cells, x.length ≤ D)
    (f : ι → Label → ℝ) (θ ϑ : ι) (recs : List (Label × ℕ)) :
    yCount cells f θ ϑ (recs.map fun r => (truncate D r.1, r.2)) = yCount cells f θ ϑ recs := by
  sorry

/-- **Lem-Depth (iii), every round count.** For `gDepth <= D`, when every cell of every round is a node of `s*` (at or
above one of its leaves), the count oracle over the validation records labelled at depth `D` is the one over the
records labelled at the finest depth. -/
theorem roundCounts_truncate {R ι : Type*} {cap M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ}
    (hgD : gDepth cap c M ≤ D) (cells : R → List Label) (f : R → ι → Label → ℝ) (recs : List (Label × ℕ))
    (hcell : ∀ Θ, ∀ x ∈ cells Θ, ∃ u ∈ leafSet M cap c, AncOrSelf x u) :
    (fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ (recs.map fun r => (truncate D r.1, r.2))) =
      fun Θ θ ϑ => yCount (cells Θ) (f Θ) θ ϑ recs := by
  sorry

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
  sorry

/-! ### Rmk-GDepth (b): the occupied cells -/

/-- The number of occupied depth-`D` cells is non-decreasing in `D`. -/
theorem card_support_coarsen_mono (c : CountMap) {D D' : ℕ} (h : D ≤ D') :
    (coarsen D c).support.card ≤ (coarsen D' c).support.card := by
  sorry

/-- Every occupied cell holds at least one point: at most `n'` occupied cells. -/
theorem card_support_le_total (c : CountMap) : c.support.card ≤ total c := by
  sorry

/-- At most `2^D` cells of depth `D`. -/
theorem card_support_le_pow {D : ℕ} {c : CountMap} (hc : AtDepth D c) : c.support.card ≤ 2 ^ D := by
  sorry

/-- **Rmk-GDepth (b).** The occupied depth-`D` cells number at most `min(n', 2^D)`. -/
theorem card_occupied_le {M : ℕ} {c : CountMap} (hc : AtDepth M c) {D : ℕ} (hDM : D ≤ M) :
    (coarsen D c).support.card ≤ min (total c) (2 ^ D) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Depth
