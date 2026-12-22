/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBInfinite
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GDepthFinite
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB with no depth cap: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only Defs layers (this module's, for `CountCritInf` and `SEBTerminalInf`; Consistency's,
for `SEBTerminal`; SEB's, for `CountCrit` and `psiD`; GDepthFinite's, for `cmap` and `nodeCount`; PQThreshold's, for
`SplitRun` and `IsMaxLeaf`; ThresholdPaving's, for `AncClosed`, `leavesOf`, `internalSet`, `CondG` and `Internal`;
CountMap's, for `CountMap`, `AtDepth`, `mass` and `total`; Labels', for `Label`) and Mathlib, never a proof module, and
it is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not
a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof
module's, less its tactic file (`Finset`, its empty set and `Finset.card`, and the linear order on `ℤ` at which
`SplitRun` and `IsMaxLeaf` read the priority `psiD`), so that each statement elaborates with the same instances on both
sides. The `section` / `variable` scaffolding and the `open` lines are part of the statements and are kept.

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite` (already at its
home; the namespace `ProveDog.DecisionTheory.L1MDE.SEBInfinite` is unchanged), after the proofs. No theorem sits in the
Defs layer (no definition's body uses one), so all 16 are here. The statements' text is the source's, unchanged: none
writes a declaration of the closure in full. The namespaces opened move from `L1MDE.Labels`, `L1MDE.CountMap` and
`L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and
`ProveDog.RegularPaving.ThresholdPaving`, and the selective open of PQThreshold's old namespace
`ProveDog.L1MDE.PQThreshold` (where its definitions have no alias) to `ProveDog.DecisionTheory.L1MDE.PQThreshold`. The
selective opens name definitions only: the theorems the source also opened (PQThreshold's `splitRun_inv`,
Consistency's `exists_sebTerminal`, SEBLemma's `lem_seb_fin`, GDepthFinite's `atDepth_cmap`, `total_cmap`,
`mass_cmap`, `nodeCount_le_truncate`, `mem_internalSet_cmap` and `lem_threshold_ii`) live in proof modules, which this
layer never imports, and no statement names them; SEBLemma has no Defs layer, so it is neither imported nor opened here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBInfinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun IsMaxLeaf)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)
open ProveDog.DecisionTheory.L1MDE.GDepthFinite (cmap nodeCount)

/-! ### Every leaf a run meets is shallower than the leaf cap -/

/-- A node of an ancestor-closed set `S` has depth below `|S|`: its ancestors at the depths `0, ..., |v|` all lie in
`S`, and they have distinct depths. -/
theorem length_lt_card_of_ancClosed {S : Finset Label} (hI : AncClosed (· ∈ S)) {v : Label} (hv : v ∈ S) :
    v.length < S.card := by
  sorry

/-- A leaf of the tree of an ancestor-closed split set `S` has depth at most `|S|`: it is the root, or a child of a node
of `S`. -/
theorem length_le_card_of_leaf {S : Finset Label} (hI : AncClosed (· ∈ S)) {v : Label} (hv : v ∈ leavesOf S) :
    v.length ≤ S.card := by
  sorry

/-- **The leaf cap bounds the splits.** A run of a splitting queue from the root (any priority) whose every split is
made with fewer than `mbar` leaves makes at most `mbar - 1` splits: each split adds one leaf. -/
theorem splitRun_lt_mbar {α : Type*} [LinearOrder α] {ψ : Label → α} {k mbar : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun ψ ∅ k θ x) (hmbar : 0 < mbar)
    (hlt : ∀ j < k, (leavesOf (θ j)).card < mbar) : k < mbar := by
  sorry

/-- **Every leaf a run meets has depth below the leaf cap.** Along a run from the root of at most `k < mbar` splits,
the state after `j <= k` splits has `j` ancestor-closed split nodes, so its leaves have depth `<= j < mbar`. -/
theorem splitRun_leaf_length_lt {α : Type*} [LinearOrder α] {ψ : Label → α} {k mbar : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun ψ ∅ k θ x) (hk : k < mbar) {j : ℕ} (hj : j ≤ k)
    {v : Label} (hv : v ∈ leavesOf (θ j)) : v.length < mbar := by
  sorry

/-! ### A depth cap `D >= mbar` never binds -/

section Generic

variable {N : Label → ℕ} {D cap mbar : ℕ} {c : CountMap}

/-- `ψ_D` is the count at a node of depth `< D`. -/
theorem psiD_eq_of_lt {v : Label} (hv : v.length < D) : psiD D c v = (mass c v : ℤ) := by
  sorry

/-- On a paving whose leaves have depth `< mbar <= D`, where `mass c` agrees with `N`, a leaf of largest `ψ_D` is a leaf
of largest count, and conversely. -/
theorem isMaxLeaf_psiD_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} (hS : ∀ v ∈ leavesOf S, v.length < mbar) {u : Label} :
    IsMaxLeaf (psiD D c) S u ↔ IsMaxLeaf N S u := by
  sorry

/-- On a paving whose leaves have depth `< mbar <= D`, where `mass c` agrees with `N`, Dfn-SEB's count criterion at the
depth cap `D` is the count criterion with no depth cap. -/
theorem countCrit_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} (hS : ∀ v ∈ leavesOf S, v.length < mbar) :
    CountCrit D cap c S ↔ CountCritInf N cap S := by
  sorry

/-- **The runs of at most `k < mbar` splits are the same with or without the depth cap `D >= mbar`**: the splitting
queue of `ψ_D` and the splitting queue of the counts `N` have the same runs (any tie-breaking on both sides). -/
theorem splitRun_psiD_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label} (hk : k < mbar) :
    SplitRun (psiD D c) ∅ k θ x ↔ SplitRun N ∅ k θ x := by
  sorry

/-- The leaves of a terminal state with no depth cap (leaf cap `mbar >= 1`) have depth `< mbar`. -/
theorem sebTerminalInf_leaf_length_lt (hmbar : 0 < mbar) {S : Finset Label} (h : SEBTerminalInf N cap mbar S) :
    ∀ v ∈ leavesOf S, v.length < mbar := by
  sorry

/-- **No depth cap is the depth cap `D >= mbar`** (any count map `c` whose `mass` agrees with the all-depth counts `N`
below depth `mbar`). With leaf cap `mbar >= 1`, the terminal states of SEBTreeMC with no depth cap are exactly the
terminal states of the `ψ_D` queue on `c` (Consistency's `SEBTerminal`), whatever the tie-breaking. -/
theorem sebTerminalInf_iff (hmbar : 0 < mbar) (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} : SEBTerminalInf N cap mbar S ↔ SEBTerminal D cap mbar c S := by
  sorry

end Generic

/-! ### The sample: counts at every depth from labelled points -/

section Points

variable {d : ℕ} [NeZero d] {xlo w0 : Fin d → ℝ} {xs : List (Fin d → ℝ)} {cap mbar : ℕ}

/-- **The corollary for ConsistencyDinf.** For the points `xs` (any list, duplicates allowed) and leaf cap `mbar >= 1`,
a terminal state of SEBTreeMC with no depth cap is a terminal state of the capped queue on the count map at every depth
`D >= mbar`, and conversely. -/
theorem sebTerminalInf_iff_cmap (hmbar : 0 < mbar) {D : ℕ} (hD : mbar ≤ D) {S : Finset Label} :
    SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S ↔ SEBTerminal D cap mbar (cmap xlo w0 xs D) S := by
  sorry

/-- **"A node of depth `>= mbar` in `S_cap` brings `mbar` ancestors into `S_{cap,mbar}`."** If some node of depth
`>= mbar` holds more than `cap` points, then `|S_{cap,mbar}| >= mbar`: its depth-`(mbar - 1)` ancestor holds at least as
many points, so it lies in `S_{cap,mbar}`, which is ancestor-closed. -/
theorem le_card_internalSet_of_deep {u : Label} (hu : cap < nodeCount xlo w0 xs u) (hlen : mbar ≤ u.length) :
    mbar ≤ (internalSet cap (cmap xlo w0 xs mbar) mbar).card := by
  sorry

/-- When `|S_{cap,mbar}| < mbar`, `S_{cap,mbar}` is all of `S_cap`: no node of depth `>= mbar` holds more than `cap`
points. -/
theorem mem_internalSet_iff_of_card_lt (h : (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar) (u : Label) :
    u ∈ internalSet cap (cmap xlo w0 xs mbar) mbar ↔ cap < nodeCount xlo w0 xs u := by
  sorry

/-- **`|S_cap| < mbar` iff `|S_{cap,mbar}| < mbar`** (the route's bridge): `S_cap` is a finite set of fewer than `mbar`
nodes exactly when `S_{cap,mbar}` has fewer than `mbar` nodes, and then the two are equal. -/
theorem exists_internalInf_iff :
    (∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ↔
      (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar := by
  sorry

/-- **Lem-SEB with no depth cap (`D = ∞`)** (SEBTreeMC reaches the threshold paving), for any sample `xs` and leaf cap
`mbar ≥ 1`, whatever the tie-breaking. A terminal state exists; every run makes at most `mbar - 1` splits and meets only
leaves of depth `< mbar`; `|S_cap| < mbar` iff `|S_{cap,mbar}| < mbar`. Every terminal state `S` stops by its count
criterion exactly when `mbar > |S_cap|` (`S_cap` a finite set of fewer than `mbar` nodes), and is then `s*_∞` (its split
nodes are exactly the nodes holding more than `cap` points); in particular this happens when
`mbar > ∞ · floor(n / (cap + 1))`, that is when `floor(n / (cap + 1)) = 0`; and under (G) at a depth `D` with
`mbar > D floor(n / (cap + 1))`, it stops by its count criterion at the threshold paving `s* = s*_D`. -/
theorem lem_seb_inf (hmbar : 0 < mbar) :
    (∃ S : Finset Label, SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (nodeCount xlo w0 xs) ∅ k θ x →
        (∀ j < k, (leavesOf (θ j)).card < mbar) →
          k < mbar ∧ ∀ j ≤ k, ∀ v ∈ leavesOf (θ j), v.length < mbar) ∧
      ((∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ↔
        (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar) ∧
      ∀ S : Finset Label, SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S →
        (CountCritInf (nodeCount xlo w0 xs) cap S ↔
          ∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ∧
        (CountCritInf (nodeCount xlo w0 xs) cap S → ∀ u : Label, u ∈ S ↔ cap < nodeCount xlo w0 xs u) ∧
        (xs.length / (cap + 1) = 0 →
          CountCritInf (nodeCount xlo w0 xs) cap S ∧ ∀ u : Label, u ∈ S ↔ cap < nodeCount xlo w0 xs u) ∧
        (∀ D : ℕ, CondG D cap (cmap xlo w0 xs D) → D * (xs.length / (cap + 1)) < mbar →
          CountCritInf (nodeCount xlo w0 xs) cap S ∧ S = internalSet cap (cmap xlo w0 xs D) D) := by
  sorry

/-- **Lem-SEB, as written: every depth cap `D ∈ {1, 2, ...} ∪ {∞}`** (the composite). For a finite depth cap, on the
count map at that depth, SEBLemma's `lem_seb_fin` verbatim; for no depth cap, on the counts of any sample `xs`,
`lem_seb_inf` verbatim. Leaf cap `mbar ≥ 1`, any tie-breaking. -/
theorem lem_seb_book (hmbar : 0 < mbar) :
    (∀ (D : ℕ) (c : CountMap), AtDepth D c →
      (∃ S : Finset Label, SEBTerminal D cap mbar c S) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) ∅ k θ x →
        (∀ j < k, ¬ CountCrit D cap c (θ j)) → k ≤ (internalSet cap c D).card) ∧
      ∀ S : Finset Label, SEBTerminal D cap mbar c S →
        (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
        (CountCrit D cap c S → S = internalSet cap c D) ∧
        (D * (total c / (cap + 1)) < mbar → CountCrit D cap c S ∧ S = internalSet cap c D) ∧
        (CondG D cap c → D * (total c / (cap + 1)) < mbar → ∀ u : Label, u ∈ S ↔ Internal cap c u)) ∧
    ((∃ S : Finset Label, SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (nodeCount xlo w0 xs) ∅ k θ x →
        (∀ j < k, (leavesOf (θ j)).card < mbar) →
          k < mbar ∧ ∀ j ≤ k, ∀ v ∈ leavesOf (θ j), v.length < mbar) ∧
      ((∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ↔
        (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar) ∧
      ∀ S : Finset Label, SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S →
        (CountCritInf (nodeCount xlo w0 xs) cap S ↔
          ∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ∧
        (CountCritInf (nodeCount xlo w0 xs) cap S → ∀ u : Label, u ∈ S ↔ cap < nodeCount xlo w0 xs u) ∧
        (xs.length / (cap + 1) = 0 →
          CountCritInf (nodeCount xlo w0 xs) cap S ∧ ∀ u : Label, u ∈ S ↔ cap < nodeCount xlo w0 xs u) ∧
        (∀ D : ℕ, CondG D cap (cmap xlo w0 xs D) → D * (xs.length / (cap + 1)) < mbar →
          CountCritInf (nodeCount xlo w0 xs) cap S ∧ S = internalSet cap (cmap xlo w0 xs D) D)) := by
  sorry

end Points

end ProveDog.DecisionTheory.L1MDE.SEBInfinite
