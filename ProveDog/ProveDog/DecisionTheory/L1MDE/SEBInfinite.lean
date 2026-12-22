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
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB with no depth cap: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`CountCritInf`, `SEBTerminalInf`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBInfinite`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements
layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBInfinite`, which this module never imports. It imports the
Defs layers the Statements layer imports (SEBInfinite; Consistency, for `SEBTerminal`; SEB, for `CountCrit` and
`psiD`; GDepthFinite, for `cmap` and `nodeCount`; PQThreshold, for `SplitRun` and `IsMaxLeaf`; ThresholdPaving,
CountMap and Labels) with Union's; the proof modules of SEBLemma (for `lem_seb_fin`), GDepthFinite (for
`atDepth_cmap`, `total_cmap`, `mass_cmap`, `nodeCount_le_truncate`, `mem_internalSet_cmap`, `lem_threshold_ii`),
PQThreshold (for `splitRun_inv`), ThresholdPaving (for `mem_leavesOf`, `card_leavesOf`, `ancClosed_internalSet`,
`card_internalSet_le`), Union (for `ancClosed_empty`) and Labels (for `truncate_length`), all cited under their frozen
Statements names, never re-proved, and SEB's proof module (the source's own import; no SEB theorem is cited here);
and the Statements layer's Mathlib files (`Finset`, its empty set, `Finset.card` with `Finset.image` and
`Finset.range`, and the linear order on `ℤ` at which `IsMaxLeaf` reads `psiD`). No tactic file: every tactic used is
Lean core's.

THE MODEL of "no depth cap" (the v4.32 module's, kept unchanged). The counts at every depth are GDepthFinite's: the
sample is ANY list `xs` of points of `R^d` (duplicates allowed, no distinctness, no root-box hypothesis); `#(u)` is
`nodeCount xlo w0 xs u`, defined at EVERY depth, and on GDepthFinite's count map `cmap xlo w0 xs M` at a depth `M`,
`mass` is `#` up to depth `M` (`mass_cmap`). With `D = ∞` every leaf is splittable, the priority is the count itself,
and Dfn-SEB's count criterion is "every leaf holds at most `cap` points" (`CountCritInf`); SEBTreeMC with no depth cap
is PQThreshold's splitting queue of the counts from the root (any tie-breaking), stopped by the count criterion or the
leaf cap (`SEBTerminalInf N cap mbar S`, the lemma taking `N = nodeCount xlo w0 xs`). `S_cap = {u : #(u) > cap}` may be
infinite; "`|S_cap| < mbar`" is "`S_cap` is a finite set `T` with `|T| < mbar`", and "the terminal state is `s*_∞`" is
"its split nodes are exactly `S_cap`".

THE ROUTE. Each split adds one leaf, so a run with leaf cap `mbar >= 1` makes at most `mbar - 1` splits
(`splitRun_lt_mbar`), and an ancestor-closed split set of `j` nodes has its leaves at depth `<= j`
(`length_lt_card_of_ancClosed`, `length_le_card_of_leaf`): every leaf a run meets has depth `< mbar`
(`splitRun_leaf_length_lt`). So a depth cap `D >= mbar` never binds (`isMaxLeaf_psiD_iff_inf`, `countCrit_iff_inf`,
`splitRun_psiD_iff_inf`, `sebTerminalInf_iff`, `sebTerminalInf_iff_cmap`). At `D = mbar`, a node of `S_cap` of depth
`>= mbar` puts its depth-`(mbar - 1)` ancestor into `S_{cap,mbar}` (`le_card_internalSet_of_deep`); hence
`|S_cap| < mbar` iff `|S_{cap,mbar}| < mbar`, and then `S_cap = S_{cap,mbar}` (`exists_internalInf_iff`,
`mem_internalSet_iff_of_card_lt`). SEBLemma's `lem_seb_fin` at `D = mbar` gives the rest.

DEPARTURES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged): (1) the model above (`#` from
labelled points; any points; "finite" as a `Finset`); (2) at `D = ∞` the bound `D floor(n / (cap + 1))` is
`∞ · floor(n / (cap + 1))`; with `0 · ∞ = 0` and `mbar` finite, `mbar` exceeds it exactly when
`floor(n / (cap + 1)) = 0`, the form stated (`xs.length / (cap + 1) = 0`); (3) "(G) at `D`" with `D = ∞` is read as (G)
at some finite depth `D` (then `s* = s*_D`, and `S_cap` is finite), and "then" as under `mbar > D floor(n / (cap + 1))`
at that `D`; the conclusion is `S = s*_D = s*`; (4) the first three conjuncts of `lem_seb_inf` are not in the
statement's words (they make "its terminal state" non-vacuous, bound every run, and give the route's bridge); (5) the
proof's leaf-cap clause is in the proof, not the statement, and is not restated. Nothing is assumed beyond the
statement: `0 < mbar` is Dfn-SEB's `mbar >= 1`. Not modelled: the law of the ties.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/SEBInfinite.lean` (namespace `ProveDog.DecisionTheory.L1MDE.SEBInfinite`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`,
`ProveDog.L1MDE.PQThreshold` and `ProveDog.L1MDE.Union` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.PQThreshold` and `ProveDog.RegularPaving.Union`. The source's two definitions
(`CountCritInf`, `SEBTerminalInf`) are the Defs layer's; this module defines nothing and has no private helper. The
statements are unchanged and in the Statements layer's order. Every hypothesis is the statement's own. Where a proof
departs from the source's:
- OPEN: this module keeps the Statements' exact `open` lines, and ADDS three selective `open` lines (not in the
  Statements) for the theorems the source's own `open` lines also named, so that they are cited unqualified as in the
  source: PQThreshold's `splitRun_inv`, SEBLemma's `lem_seb_fin`, and GDepthFinite's `atDepth_cmap`, `total_cmap`,
  `mass_cmap`, `nodeCount_le_truncate`, `mem_internalSet_cmap` and `lem_threshold_ii` (as the green GDepthFinite port
  added its `open` of GDepthBound). Consistency's `exists_sebTerminal`, which the source also opened, is not used.
- `lem_seb_inf`, its existence conjunct: the source cites Consistency's `exists_sebTerminal` at the depth `mbar`.
  Consistency's proof module is ported in parallel in this wave, so it is not imported; the same statement,
  `∃ S, SEBTerminal mbar cap mbar (cmap xlo w0 xs mbar) S`, is the first conjunct of SEBLemma's `lem_seb_fin` at the
  depth `mbar` (green in the release), which is cited instead: `(lem_seb_fin (cap := cap) hc hmbar).1`.
- `splitRun_lt_mbar`, `splitRun_leaf_length_lt`: the source's `ProveDog.L1MDE.Union.ancClosed_empty` is cited as
  `ProveDog.RegularPaving.Union.ancClosed_empty`, by its full name; the source's `rw [Finset.card_empty] at hcard`
  becomes a `have` of `(∅ : Finset Label).card = 0` used by `omega` (as the green SEB port's `sebRun_inv`); in
  `splitRun_lt_mbar` the two `(by omega)` arguments are given their types (`show k - 1 ≤ k`, `show k - 1 < k`).
- `psiD_eq_of_lt`: the source's `unfold psiD` with `rw [if_pos hv]` (the deprecated `if_pos`) goes LAST in a `first`,
  behind `unfold psiD` with `simp [hv]` and `unfold psiD` with `split`, exactly the green SEB port's
  `seb_psiD_of_lt_aux`.
- `isMaxLeaf_psiD_iff_inf`: the priority comparisons are stated on `psiD` before the rewrites (a typed `have h1` and a
  `show`, as the green SEB port's `isMaxLeaf_psiD_iff` does), and each `exact_mod_cast` is kept first in a `first`
  with `omega` on the casts second.
- Order lemmas on `ℕ`: `lt_of_lt_of_le` (`isMaxLeaf_psiD_iff_inf`, `countCrit_iff_inf`, `le_card_internalSet_of_deep`)
  becomes `Nat.lt_of_lt_of_le`; `le_of_lt` (`splitRun_psiD_iff_inf`, `sebTerminalInf_iff_cmap`, `lem_seb_inf`) becomes
  `Nat.le_of_lt`; `le_trans` (`sebTerminalInf_iff_cmap`) becomes `Nat.le_trans`; `le_rfl`
  (`sebTerminalInf_leaf_length_lt`, `sebTerminalInf_iff`, `lem_seb_inf`) becomes `Nat.le_refl _`; the
  `(hcc j (by omega))` steps of `sebTerminalInf_iff` become `(hcc j (Nat.le_of_lt hj))`.
- `mem_internalSet_iff_of_card_lt`: `by_contra` with `not_lt.1` (`by_contra` needs a tactic file this module does not
  import) becomes a case split on `Nat.lt_or_ge`, the deep case closed by `omega` against
  `le_card_internalSet_of_deep` (as the green GDepthFinite port's `length_lt_of_condG`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `splitRun_lt_mbar` and `splitRun_leaf_length_lt` (`Finset.card_empty` against `rfl`) and `isMaxLeaf_psiD_iff_inf`
  (`exact_mod_cast` against `omega`, twice); and, the source's step last, `psiD_eq_of_lt` (above).
- Every other proof step is the source's own, read against the release SEBLemma / GDepthFinite / PQThreshold /
  ThresholdPaving / Union / Labels proof modules' confirmed signatures (their namespaces unchanged by the move).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBInfinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun IsMaxLeaf)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)
open ProveDog.DecisionTheory.L1MDE.GDepthFinite (cmap nodeCount)

open ProveDog.DecisionTheory.L1MDE.PQThreshold (splitRun_inv)
open ProveDog.DecisionTheory.L1MDE.SEBLemma (lem_seb_fin)
open ProveDog.DecisionTheory.L1MDE.GDepthFinite (atDepth_cmap total_cmap mass_cmap nodeCount_le_truncate
  mem_internalSet_cmap lem_threshold_ii)

/-! ### Every leaf a run meets is shallower than the leaf cap -/

/-- A node of an ancestor-closed set `S` has depth below `|S|`: its ancestors at the depths `0, ..., |v|` all lie in
`S`, and they have distinct depths. -/
theorem length_lt_card_of_ancClosed {S : Finset Label} (hI : AncClosed (· ∈ S)) {v : Label} (hv : v ∈ S) :
    v.length < S.card := by
  have hsub : Finset.range (v.length + 1) ⊆ S.image List.length := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_image]
    refine ⟨truncate i v, hI i v hv, ?_⟩
    rw [truncate_length]
    omega
  have h1 := Finset.card_le_card hsub
  have h2 : (S.image List.length).card ≤ S.card := Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

/-- A leaf of the tree of an ancestor-closed split set `S` has depth at most `|S|`: it is the root, or a child of a node
of `S`. -/
theorem length_le_card_of_leaf {S : Finset Label} (hI : AncClosed (· ∈ S)) {v : Label} (hv : v ∈ leavesOf S) :
    v.length ≤ S.card := by
  have hleaf := (mem_leavesOf hI).1 hv
  cases v with
  | nil => exact Nat.zero_le _
  | cons b w =>
    rcases hleaf.2 with h0 | hp
    · exact absurd h0 (List.cons_ne_nil b w)
    · change w ∈ S at hp
      have h1 := length_lt_card_of_ancClosed hI hp
      show w.length + 1 ≤ S.card
      omega

/-- **The leaf cap bounds the splits.** A run of a splitting queue from the root (any priority) whose every split is
made with fewer than `mbar` leaves makes at most `mbar - 1` splits: each split adds one leaf. -/
theorem splitRun_lt_mbar {α : Type*} [LinearOrder α] {ψ : Label → α} {k mbar : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun ψ ∅ k θ x) (hmbar : 0 < mbar)
    (hlt : ∀ j < k, (leavesOf (θ j)).card < mbar) : k < mbar := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  · obtain ⟨hI, hcard, -⟩ :=
      splitRun_inv ProveDog.RegularPaving.Union.ancClosed_empty hrun (k - 1) (show k - 1 ≤ k by omega)
    have hL := card_leavesOf hI
    have h1 := hlt (k - 1) (show k - 1 < k by omega)
    have he : (∅ : Finset Label).card = 0 := by
      first
      | exact Finset.card_empty
      | rfl
    omega

/-- **Every leaf a run meets has depth below the leaf cap.** Along a run from the root of at most `k < mbar` splits,
the state after `j <= k` splits has `j` ancestor-closed split nodes, so its leaves have depth `<= j < mbar`. -/
theorem splitRun_leaf_length_lt {α : Type*} [LinearOrder α] {ψ : Label → α} {k mbar : ℕ}
    {θ : ℕ → Finset Label} {x : ℕ → Label} (hrun : SplitRun ψ ∅ k θ x) (hk : k < mbar) {j : ℕ} (hj : j ≤ k)
    {v : Label} (hv : v ∈ leavesOf (θ j)) : v.length < mbar := by
  obtain ⟨hI, hcard, -⟩ := splitRun_inv ProveDog.RegularPaving.Union.ancClosed_empty hrun j hj
  have h1 := length_le_card_of_leaf hI hv
  have he : (∅ : Finset Label).card = 0 := by
    first
    | exact Finset.card_empty
    | rfl
  omega

/-! ### A depth cap `D >= mbar` never binds -/

section Generic

variable {N : Label → ℕ} {D cap mbar : ℕ} {c : CountMap}

/-- `ψ_D` is the count at a node of depth `< D`. -/
theorem psiD_eq_of_lt {v : Label} (hv : v.length < D) : psiD D c v = (mass c v : ℤ) := by
  first
  | (unfold psiD
     simp [hv]
     done)
  | (unfold psiD
     split <;> (first | rfl | contradiction))
  | (show (if v.length < D then (mass c v : ℤ) else -1) = (mass c v : ℤ)
     rw [if_pos hv])

/-- On a paving whose leaves have depth `< mbar <= D`, where `mass c` agrees with `N`, a leaf of largest `ψ_D` is a leaf
of largest count, and conversely. -/
theorem isMaxLeaf_psiD_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} (hS : ∀ v ∈ leavesOf S, v.length < mbar) {u : Label} :
    IsMaxLeaf (psiD D c) S u ↔ IsMaxLeaf N S u := by
  have hag : ∀ v ∈ leavesOf S, psiD D c v = (N v : ℤ) := by
    intro v hv
    rw [psiD_eq_of_lt (c := c) (Nat.lt_of_lt_of_le (hS v hv) hD), hN v (hS v hv)]
  constructor
  · rintro ⟨hu, hmax⟩
    refine ⟨hu, fun v hv => ?_⟩
    have h1 : psiD D c v ≤ psiD D c u := hmax v hv
    rw [hag v hv, hag u hu] at h1
    first
    | exact_mod_cast h1
    | omega
  · rintro ⟨hu, hmax⟩
    refine ⟨hu, fun v hv => ?_⟩
    show psiD D c v ≤ psiD D c u
    rw [hag v hv, hag u hu]
    first
    | exact_mod_cast hmax v hv
    | (have h2 : N v ≤ N u := hmax v hv
       omega)

/-- On a paving whose leaves have depth `< mbar <= D`, where `mass c` agrees with `N`, Dfn-SEB's count criterion at the
depth cap `D` is the count criterion with no depth cap. -/
theorem countCrit_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} (hS : ∀ v ∈ leavesOf S, v.length < mbar) :
    CountCrit D cap c S ↔ CountCritInf N cap S := by
  constructor
  · intro h v hv
    rw [← hN v (hS v hv)]
    exact h v hv (Nat.lt_of_lt_of_le (hS v hv) hD)
  · intro h v hv _
    rw [hN v (hS v hv)]
    exact h v hv

/-- **The runs of at most `k < mbar` splits are the same with or without the depth cap `D >= mbar`**: the splitting
queue of `ψ_D` and the splitting queue of the counts `N` have the same runs (any tie-breaking on both sides). -/
theorem splitRun_psiD_iff_inf (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label} (hk : k < mbar) :
    SplitRun (psiD D c) ∅ k θ x ↔ SplitRun N ∅ k θ x := by
  constructor
  · intro hrun
    refine ⟨hrun.1, fun j hj => ⟨?_, (hrun.2 j hj).2⟩⟩
    exact (isMaxLeaf_psiD_iff_inf hD hN
      (fun v hv => splitRun_leaf_length_lt hrun hk (Nat.le_of_lt hj) hv)).1 (hrun.2 j hj).1
  · intro hrun
    refine ⟨hrun.1, fun j hj => ⟨?_, (hrun.2 j hj).2⟩⟩
    exact (isMaxLeaf_psiD_iff_inf hD hN
      (fun v hv => splitRun_leaf_length_lt hrun hk (Nat.le_of_lt hj) hv)).2 (hrun.2 j hj).1

/-- The leaves of a terminal state with no depth cap (leaf cap `mbar >= 1`) have depth `< mbar`. -/
theorem sebTerminalInf_leaf_length_lt (hmbar : 0 < mbar) {S : Finset Label} (h : SEBTerminalInf N cap mbar S) :
    ∀ v ∈ leavesOf S, v.length < mbar := by
  obtain ⟨k, θ, x, hrun, hgo, -, rfl⟩ := h
  exact fun v hv =>
    splitRun_leaf_length_lt hrun (splitRun_lt_mbar hrun hmbar (fun j hj => (hgo j hj).2)) (Nat.le_refl _) hv

/-- **No depth cap is the depth cap `D >= mbar`** (any count map `c` whose `mass` agrees with the all-depth counts `N`
below depth `mbar`). With leaf cap `mbar >= 1`, the terminal states of SEBTreeMC with no depth cap are exactly the
terminal states of the `ψ_D` queue on `c` (Consistency's `SEBTerminal`), whatever the tie-breaking. -/
theorem sebTerminalInf_iff (hmbar : 0 < mbar) (hD : mbar ≤ D) (hN : ∀ u : Label, u.length < mbar → mass c u = N u)
    {S : Finset Label} : SEBTerminalInf N cap mbar S ↔ SEBTerminal D cap mbar c S := by
  constructor
  · rintro ⟨k, θ, x, hrun, hgo, hstop, rfl⟩
    have hk : k < mbar := splitRun_lt_mbar hrun hmbar (fun j hj => (hgo j hj).2)
    have hcc : ∀ j ≤ k, (CountCrit D cap c (θ j) ↔ CountCritInf N cap (θ j)) := fun j hj =>
      countCrit_iff_inf hD hN (fun v hv => splitRun_leaf_length_lt hrun hk hj hv)
    refine ⟨k, θ, x, (splitRun_psiD_iff_inf hD hN hk).2 hrun, fun j hj => ⟨?_, (hgo j hj).2⟩, ?_, rfl⟩
    · exact fun h => (hgo j hj).1 ((hcc j (Nat.le_of_lt hj)).1 h)
    · rcases hstop with h | h
      · exact Or.inl ((hcc k (Nat.le_refl _)).2 h)
      · exact Or.inr h
  · rintro ⟨k, θ, x, hrun, hgo, hstop, rfl⟩
    have hk : k < mbar := splitRun_lt_mbar hrun hmbar (fun j hj => (hgo j hj).2)
    have hcc : ∀ j ≤ k, (CountCrit D cap c (θ j) ↔ CountCritInf N cap (θ j)) := fun j hj =>
      countCrit_iff_inf hD hN (fun v hv => splitRun_leaf_length_lt hrun hk hj hv)
    refine ⟨k, θ, x, (splitRun_psiD_iff_inf hD hN hk).1 hrun, fun j hj => ⟨?_, (hgo j hj).2⟩, ?_, rfl⟩
    · exact fun h => (hgo j hj).1 ((hcc j (Nat.le_of_lt hj)).2 h)
    · rcases hstop with h | h
      · exact Or.inl ((hcc k (Nat.le_refl _)).1 h)
      · exact Or.inr h

end Generic

/-! ### The sample: counts at every depth from labelled points -/

section Points

variable {d : ℕ} [NeZero d] {xlo w0 : Fin d → ℝ} {xs : List (Fin d → ℝ)} {cap mbar : ℕ}

/-- **The corollary for ConsistencyDinf.** For the points `xs` (any list, duplicates allowed) and leaf cap `mbar >= 1`,
a terminal state of SEBTreeMC with no depth cap is a terminal state of the capped queue on the count map at every depth
`D >= mbar`, and conversely. -/
theorem sebTerminalInf_iff_cmap (hmbar : 0 < mbar) {D : ℕ} (hD : mbar ≤ D) {S : Finset Label} :
    SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S ↔ SEBTerminal D cap mbar (cmap xlo w0 xs D) S := by
  have hN : ∀ u : Label, u.length < mbar → mass (cmap xlo w0 xs D) u = nodeCount xlo w0 xs u :=
    fun u hu => mass_cmap (Nat.le_trans (Nat.le_of_lt hu) hD)
  exact sebTerminalInf_iff hmbar hD hN

/-- **"A node of depth `>= mbar` in `S_cap` brings `mbar` ancestors into `S_{cap,mbar}`."** If some node of depth
`>= mbar` holds more than `cap` points, then `|S_{cap,mbar}| >= mbar`: its depth-`(mbar - 1)` ancestor holds at least as
many points, so it lies in `S_{cap,mbar}`, which is ancestor-closed. -/
theorem le_card_internalSet_of_deep {u : Label} (hu : cap < nodeCount xlo w0 xs u) (hlen : mbar ≤ u.length) :
    mbar ≤ (internalSet cap (cmap xlo w0 xs mbar) mbar).card := by
  have hc : AtDepth mbar (cmap xlo w0 xs mbar) := atDepth_cmap
  have hw : (truncate (mbar - 1) u).length = mbar - 1 := by
    rw [truncate_length]
    omega
  have hcnt : cap < nodeCount xlo w0 xs (truncate (mbar - 1) u) :=
    Nat.lt_of_lt_of_le hu (nodeCount_le_truncate (mbar - 1) u)
  rcases Nat.eq_zero_or_pos mbar with h0 | hpos
  · omega
  · have hmem : truncate (mbar - 1) u ∈ internalSet cap (cmap xlo w0 xs mbar) mbar :=
      mem_internalSet_cmap.2 ⟨hcnt, by omega⟩
    have h1 := length_lt_card_of_ancClosed (ancClosed_internalSet (cap := cap) hc) hmem
    omega

/-- When `|S_{cap,mbar}| < mbar`, `S_{cap,mbar}` is all of `S_cap`: no node of depth `>= mbar` holds more than `cap`
points. -/
theorem mem_internalSet_iff_of_card_lt (h : (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar) (u : Label) :
    u ∈ internalSet cap (cmap xlo w0 xs mbar) mbar ↔ cap < nodeCount xlo w0 xs u := by
  rw [mem_internalSet_cmap]
  constructor
  · intro h'
    exact h'.1
  · intro h'
    refine ⟨h', ?_⟩
    rcases Nat.lt_or_ge u.length mbar with hlt | hge
    · exact hlt
    · have h2 := le_card_internalSet_of_deep h' (show mbar ≤ u.length by omega)
      omega

/-- **`|S_cap| < mbar` iff `|S_{cap,mbar}| < mbar`** (the route's bridge): `S_cap` is a finite set of fewer than `mbar`
nodes exactly when `S_{cap,mbar}` has fewer than `mbar` nodes, and then the two are equal. -/
theorem exists_internalInf_iff :
    (∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar) ↔
      (internalSet cap (cmap xlo w0 xs mbar) mbar).card < mbar := by
  constructor
  · rintro ⟨T, hT, hTc⟩
    have hsub : internalSet cap (cmap xlo w0 xs mbar) mbar ⊆ T := by
      intro u hu
      exact (hT u).2 (mem_internalSet_cmap.1 hu).1
    have h1 := Finset.card_le_card hsub
    omega
  · intro h
    exact ⟨internalSet cap (cmap xlo w0 xs mbar) mbar, mem_internalSet_iff_of_card_lt h, h⟩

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
  have hc : AtDepth mbar (cmap xlo w0 xs mbar) := atDepth_cmap
  have htr : ∀ S : Finset Label, SEBTerminalInf (nodeCount xlo w0 xs) cap mbar S ↔
      SEBTerminal mbar cap mbar (cmap xlo w0 xs mbar) S := fun S =>
    sebTerminalInf_iff_cmap hmbar (Nat.le_refl _)
  refine ⟨?_, fun k θ x hrun hlt => ?_, exists_internalInf_iff, fun S hS => ?_⟩
  · obtain ⟨S, hS⟩ := (lem_seb_fin (cap := cap) hc hmbar).1
    exact ⟨S, (htr S).2 hS⟩
  · have hk := splitRun_lt_mbar hrun hmbar hlt
    exact ⟨hk, fun j hj v hv => splitRun_leaf_length_lt hrun hk hj hv⟩
  · have hS' := (htr S).1 hS
    obtain ⟨h1, h2, h3, -⟩ := (lem_seb_fin (cap := cap) hc hmbar).2.2 S hS'
    have hN : ∀ u : Label, u.length < mbar → mass (cmap xlo w0 xs mbar) u = nodeCount xlo w0 xs u :=
      fun u hu => mass_cmap (Nat.le_of_lt hu)
    have hcc : CountCrit mbar cap (cmap xlo w0 xs mbar) S ↔ CountCritInf (nodeCount xlo w0 xs) cap S :=
      countCrit_iff_inf (Nat.le_refl _) hN (sebTerminalInf_leaf_length_lt hmbar hS)
    have hC1 : CountCritInf (nodeCount xlo w0 xs) cap S ↔
        ∃ T : Finset Label, (∀ u : Label, u ∈ T ↔ cap < nodeCount xlo w0 xs u) ∧ T.card < mbar :=
      hcc.symm.trans (h1.trans exists_internalInf_iff.symm)
    have hC2 : CountCritInf (nodeCount xlo w0 xs) cap S →
        ∀ u : Label, u ∈ S ↔ cap < nodeCount xlo w0 xs u := by
      intro hS0 u
      have hcc0 := hcc.2 hS0
      rw [h2 hcc0]
      exact mem_internalSet_iff_of_card_lt (h1.1 hcc0) u
    refine ⟨hC1, hC2, fun h0 => ?_, fun D hG hm => ?_⟩
    · have hm : mbar * (total (cmap xlo w0 xs mbar) / (cap + 1)) < mbar := by
        rw [total_cmap, h0]
        omega
      have hS0 := hcc.1 (h3 hm).1
      exact ⟨hS0, hC2 hS0⟩
    · have hii := (lem_threshold_ii hG).1
      have h5 := card_internalSet_le cap (cmap xlo w0 xs D) D
      rw [total_cmap] at h5
      have hS0 : CountCritInf (nodeCount xlo w0 xs) cap S :=
        hC1.2 ⟨internalSet cap (cmap xlo w0 xs D) D, hii, by omega⟩
      exact ⟨hS0, Finset.ext fun u => (hC2 hS0 u).trans (hii u).symm⟩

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
          CountCritInf (nodeCount xlo w0 xs) cap S ∧ S = internalSet cap (cmap xlo w0 xs D) D)) :=
  ⟨fun _ _ hc => lem_seb_fin (cap := cap) hc hmbar, lem_seb_inf hmbar⟩

end Points

end ProveDog.DecisionTheory.L1MDE.SEBInfinite

#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.length_lt_card_of_ancClosed
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.length_le_card_of_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.splitRun_lt_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.splitRun_leaf_length_lt
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.psiD_eq_of_lt
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.isMaxLeaf_psiD_iff_inf
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.countCrit_iff_inf
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.splitRun_psiD_iff_inf
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.sebTerminalInf_leaf_length_lt
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.sebTerminalInf_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.sebTerminalInf_iff_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.le_card_internalSet_of_deep
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.mem_internalSet_iff_of_card_lt
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.exists_internalInf_iff
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.lem_seb_inf
#print axioms ProveDog.DecisionTheory.L1MDE.SEBInfinite.lem_seb_book
