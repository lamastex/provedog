/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.BottomUp
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Finset.Max

/-!
# The merge queue reaches the threshold paving: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`completeSet`, `MergeQueue`, `Stopped`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.BottomUp`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.BottomUp`, which this module never imports. It imports the Defs layers
of BottomUp, PQThreshold, MergeWalk, ThresholdPaving, CountMap and Labels; the proof modules of PQThreshold, MergeWalk,
ThresholdPaving and Labels, for their frozen theorems (PQThreshold's `pruneRun_inv` and `prune_reach`, MergeWalk's
`mass_mono`, ThresholdPaving's `mem_internalSet_iff` and `exists_cherry_below`, Labels' `truncate_length`), cited,
never re-proved; and exactly the Statements' two Mathlib files (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/BottomUp.lean` (namespace `ProveDog.DecisionTheory.L1MDE.BottomUp`, unchanged).
The proofs are moved to Lean v4.36.0 with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap` and
`IasCert.L1MDE.ThresholdPaving` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`
and `ProveDog.RegularPaving.ThresholdPaving`; `IasCert.L1MDE.Exact`'s `IsCherry` and `exists_cherry_below` read as
ThresholdPaving's (its Defs layer and its proof module); `IasCert.L1MDE.MergeWalk`'s `mass_mono` read as
`ProveDog.DecisionTheory.L1MDE.MergeWalk.mass_mono`; and `ProveDog.L1MDE.PQThreshold` read as
`ProveDog.DecisionTheory.L1MDE.PQThreshold`. The selective `open` of PQThreshold names the Statements' three
definitions and the two theorems the proofs cite. Every hypothesis is the statement's own. Where a proof differs from
the source's:
- `by_contra` (outside the imports) is replaced: by a `by_cases` on the membership (`internalSet_subset_state`), and by
  a case split on `Nat.lt_or_ge` (`stopped_iff_no_step`; `mergeQueue_exists`, twice: `hup` and the last step); with it
  the source's `not_lt.1` (`stopped_iff_no_step`) and `not_le.1` (`mergeQueue_exists`) go, the split giving the
  inequality directly.
- Order lemmas on `ℕ`: `le_rfl` becomes `Nat.le_refl` (`mergeQueue_card`, `mergeQueue_exists`, `lem_bottomUp`,
  `merged_iff_of_stopped`); `lt_of_lt_of_le` becomes `Nat.lt_of_lt_of_le` over typed `have`s
  (`state_subset_internalSet`, `mergeQueue_exists`); `le_trans` becomes a typed `have` closed by `omega`
  (`stopped_iff_no_step`).
- The `j` of `pruneRun_inv` in `mergeQueue_exists`'s last step is given explicitly, not left to `le_rfl`.
- Several steps are stated as `have`s before use (`hPS`, `hend'` in `mergeQueue_exists`; `hrefl`, `h1`, `h2` in
  `lem_bottomUp`), so that each can carry a `first`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `mem_completeSet` (`Set.Finite.mem_toFinset` against `simp`); `mergeQueue_exists` (`Finset.sdiff_subset` against
  `Finset.mem_sdiff`; `Finset.sdiff_sdiff_eq_self` against `ext`); `lem_bottomUp` (`Finset.Subset.refl` against
  `fun _ h => h`; `Finset.Subset.antisymm` against `ext`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.BottomUp

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (PrioMonoOn IsMinCherry PruneRun pruneRun_inv prune_reach)
open ProveDog.DecisionTheory.L1MDE.MergeWalk (mass_mono)

/-! ### The complete tree of depth `D` -/

/-- A label is an internal node of `s^c_D` exactly when its length is `< D`. -/
theorem mem_completeSet (D : ℕ) (u : Label) : u ∈ completeSet D ↔ u.length < D := by
  unfold completeSet
  -- `u ∈ {l | l.length < D}` is `u.length < D` by definition (`Set.mem_setOf_eq` is `rfl`)
  first
  | exact Set.Finite.mem_toFinset _
  | (simp; done)

/-- `s^c_D` is a paving: its internal-node set is closed under taking ancestors. -/
theorem ancClosed_completeSet (D : ℕ) : AncClosed (· ∈ completeSet D) := by
  intro k u hu
  change u ∈ completeSet D at hu
  show truncate k u ∈ completeSet D
  rw [mem_completeSet] at hu ⊢
  rw [truncate_length]
  omega

variable {D cap : ℕ} {c : CountMap}

/-- `S_{cap,D}` lies inside `s^c_D`: its nodes have depth `< D`. -/
theorem internalSet_subset_completeSet (hc : AtDepth D c) : internalSet cap c D ⊆ completeSet D :=
  fun v hv => (mem_completeSet D v).2 ((mem_internalSet_iff hc).1 hv).2

/-- The count is a monotone priority on every set of nodes (PQThreshold's `PrioMonoOn`): a node holds at most the
points of each of its ancestors. -/
theorem prioMonoOn_mass (hc : AtDepth D c) (N : Finset Label) : PrioMonoOn N (mass c) :=
  fun _ _ _ _ huv => mass_mono hc huv

/-! ### The merge queue -/

/-- `Stopped` is the queue's stop rule: no cherry of least count holds at most `cap` points, so no step is possible. -/
theorem stopped_iff_no_step {S : Finset Label} :
    Stopped cap c S ↔ ¬ ∃ v, IsMinCherry (mass c) S v ∧ mass c v ≤ cap := by
  classical
  constructor
  · rintro hs ⟨v, hv, hle⟩
    have h1 : cap < mass c v := hs v hv.1
    omega
  · intro h v hv
    rcases Nat.lt_or_ge cap (mass c v) with hlt | hle
    · exact hlt
    · exfalso
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (S.filter (IsCherry S)) (mass c)
        ⟨v, Finset.mem_filter.2 ⟨hv.1, hv⟩⟩
      rw [Finset.mem_filter] at hu
      have h2 : mass c u ≤ mass c v := hmin v (Finset.mem_filter.2 ⟨hv.1, hv⟩)
      exact h ⟨u, ⟨hu.2, fun w hw => hmin w (Finset.mem_filter.2 ⟨hw.1, hw⟩)⟩, by omega⟩

/-- Along the merge queue, `|θ k| + k = |s^c_D|`: one node is merged per step. -/
theorem mergeQueue_card (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) : (θ k).card + k = (completeSet D).card :=
  (pruneRun_inv (ancClosed_completeSet D) (prioMonoOn_mass hc _) hq.1 k (Nat.le_refl k)).2.2.1

/-- **Lem-BottomUp's proof, "every merged node lies in `N`".** A merged cherry holds at most `cap` points, so no node of
`S_{cap,D}` is ever merged: every state of the queue contains `S_{cap,D}`. -/
theorem internalSet_subset_state (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) : ∀ j ≤ k, internalSet cap c D ⊆ θ j := by
  intro j hj v hv
  by_cases hvθ : v ∈ θ j
  · exact hvθ
  · exfalso
    obtain ⟨-, -, -, -, hgen, -⟩ := pruneRun_inv (ancClosed_completeSet D) (prioMonoOn_mass hc _) hq.1 j hj
    obtain ⟨i, hi, rfl⟩ := hgen v (internalSet_subset_completeSet hc hv) hvθ
    have hint : cap < mass c (x i) := ((mem_internalSet_iff hc).1 hv).1
    have hle : mass c (x i) ≤ cap := hq.2 i (by omega)
    omega

/-- **Lem-BottomUp's proof, "the queue stops only when all of `N` is merged".** If every cherry of `S ⊆ s^c_D` holds
more than `cap` points, so does every node of `S`, since a cherry lies at or below it and counts decrease down the
tree: `S` lies inside `S_{cap,D}`. -/
theorem state_subset_internalSet (hc : AtDepth D c) {S : Finset Label} (hST : S ⊆ completeSet D)
    (hS : Stopped cap c S) : S ⊆ internalSet cap c D := by
  intro v hv
  obtain ⟨y, hy, hvy⟩ := exists_cherry_below hv
  have h1 : cap < mass c y := hS y hy
  have h2 : mass c y ≤ mass c v := mass_mono hc hvy
  have hint : cap < mass c v := Nat.lt_of_lt_of_le h1 h2
  exact (mem_internalSet_iff hc).2 ⟨hint, (mem_completeSet D v).1 (hST hv)⟩

/-- Every subset of `S_{cap,D}` is stopped; in particular `s*_D` is. -/
theorem stopped_of_subset_internalSet (hc : AtDepth D c) {S : Finset Label} (hS : S ⊆ internalSet cap c D) :
    Stopped cap c S :=
  fun v hv => ((mem_internalSet_iff hc).1 (hS hv.1)).1

/-- **A run of the merge queue to `s*_D` exists**: prune the nodes of `N = s^c_D \ S_{cap,D}` by PQThreshold's
`prune_reach` at the threshold `cap` (`N` holds every node of `s^c_D` with count `< cap`, only nodes with count
`<= cap`, and every node of `s^c_D` below each of its elements). -/
theorem mergeQueue_exists (hc : AtDepth D c) :
    ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x ∧ θ k = internalSet cap c D := by
  have hsub := internalSet_subset_completeSet (cap := cap) hc
  have hPS : completeSet D \ internalSet cap c D ⊆ completeSet D := by
    first
    | exact Finset.sdiff_subset
    | exact fun v hv => (Finset.mem_sdiff.1 hv).1
  have hcl : ∀ p ∈ completeSet D \ internalSet cap c D, ∀ v ∈ completeSet D, AncOrSelf p v →
      v ∈ completeSet D \ internalSet cap c D := by
    intro p hp v hv hpv
    rw [Finset.mem_sdiff] at hp ⊢
    refine ⟨hv, fun hvS => hp.2 ?_⟩
    have h1 : cap < mass c v := ((mem_internalSet_iff hc).1 hvS).1
    have h2 : mass c v ≤ mass c p := mass_mono hc hpv
    have hint : cap < mass c p := Nat.lt_of_lt_of_le h1 h2
    exact (mem_internalSet_iff hc).2 ⟨hint, (mem_completeSet D p).1 hp.1⟩
  have hlow : ∀ v ∈ completeSet D, mass c v < cap → v ∈ completeSet D \ internalSet cap c D := by
    intro v hv hlt
    refine Finset.mem_sdiff.2 ⟨hv, fun hvS => ?_⟩
    have hint : cap < mass c v := ((mem_internalSet_iff hc).1 hvS).1
    omega
  have hup : ∀ v ∈ completeSet D \ internalSet cap c D, mass c v ≤ cap := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rcases Nat.lt_or_ge cap (mass c v) with hgt | hle
    · exact absurd ((mem_internalSet_iff hc).2 ⟨hgt, (mem_completeSet D v).1 hv.1⟩) hv.2
    · exact hle
  obtain ⟨θ, x, hrun, hend⟩ := prune_reach (ψ := mass c) cap (completeSet D \ internalSet cap c D).card
    (completeSet D) (completeSet D \ internalSet cap c D) rfl hPS (prioMonoOn_mass hc _)
    hcl hlow hup
  have hend' : θ (completeSet D \ internalSet cap c D).card = internalSet cap c D := by
    rw [hend]
    first
    | exact Finset.sdiff_sdiff_eq_self hsub
    | (ext v
       rw [Finset.mem_sdiff, Finset.mem_sdiff]
       constructor
       · rintro ⟨hvT, hv⟩
         by_cases hvS : v ∈ internalSet cap c D
         · exact hvS
         · exact (hv ⟨hvT, hvS⟩).elim
       · intro hvS
         exact ⟨hsub hvS, fun h => h.2 hvS⟩)
  refine ⟨(completeSet D \ internalSet cap c D).card, θ, x, ⟨hrun, fun j hj => ?_⟩, hend'⟩
  obtain ⟨-, -, -, hpr, -, -⟩ := pruneRun_inv (ancClosed_completeSet D) (prioMonoOn_mass hc _) hrun
    (completeSet D \ internalSet cap c D).card (Nat.le_refl _)
  obtain ⟨hxT, hxθ⟩ := hpr j hj
  rw [hend'] at hxθ
  rcases Nat.lt_or_ge cap (mass c (x j)) with hgt | hle
  · exact absurd ((mem_internalSet_iff hc).2 ⟨hgt, (mem_completeSet D (x j)).1 hxT⟩) hxθ
  · exact hle

/-- **Lem-BottomUp.** Fix a count map `c` at depth `D` and a count limit `cap`. Start from `s^c_D` and repeatedly merge
a cherry of least count, ties broken in any way, while that count is at most `cap`. Then a run that stops exists, every
run makes at most `|s^c_D|` merges, and the state of a run is stopped exactly when it is `s*_D`, the paving whose
internal nodes are `S_{cap,D}`: the queue stops at `s*_D`, whatever the ties. No (G). -/
theorem lem_bottomUp (hc : AtDepth D c) :
    (∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x ∧ Stopped cap c (θ k)) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x →
        k ≤ (completeSet D).card) ∧
      ∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), MergeQueue D cap c k θ x →
        (Stopped cap c (θ k) ↔ θ k = internalSet cap c D) := by
  have hrefl : internalSet cap c D ⊆ internalSet cap c D := by
    first
    | exact Finset.Subset.refl _
    | exact fun _ h => h
  refine ⟨?_, fun k θ x hq => ?_, fun k θ x hq => ?_⟩
  · obtain ⟨k, θ, x, hq, hend⟩ := mergeQueue_exists (cap := cap) hc
    refine ⟨k, θ, x, hq, ?_⟩
    rw [hend]
    exact stopped_of_subset_internalSet hc hrefl
  · have h1 := mergeQueue_card hc hq
    omega
  · obtain ⟨-, hsub, -, -, -, -⟩ :=
      pruneRun_inv (ancClosed_completeSet D) (prioMonoOn_mass hc _) hq.1 k (Nat.le_refl k)
    constructor
    · intro hs
      have h1 : θ k ⊆ internalSet cap c D := state_subset_internalSet hc hsub hs
      have h2 : internalSet cap c D ⊆ θ k := internalSet_subset_state hc hq k (Nat.le_refl k)
      first
      | exact Finset.Subset.antisymm h1 h2
      | (ext v
         exact ⟨fun h => h1 h, fun h => h2 h⟩)
    · intro heq
      rw [heq]
      exact stopped_of_subset_internalSet hc hrefl

/-- **Lem-BottomUp, the number of merges.** A stopped run makes exactly `|s^c_D| - |S_{cap,D}|` merges, one for each
node of `N`. -/
theorem lem_bottomUp_card (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) (hs : Stopped cap c (θ k)) :
    k + (internalSet cap c D).card = (completeSet D).card := by
  have h1 := mergeQueue_card hc hq
  have heq : θ k = internalSet cap c D := ((lem_bottomUp (cap := cap) hc).2.2 k θ x hq).1 hs
  rw [heq] at h1
  omega

/-- **Lem-BottomUp's proof, "the queue stops exactly when all of `N` has been merged".** The merged nodes of a stopped
run are exactly the nodes of `N = {u : |u| < D, #(u) <= cap}`. -/
theorem merged_iff_of_stopped (hc : AtDepth D c) {k : ℕ} {θ : ℕ → Finset Label} {x : ℕ → Label}
    (hq : MergeQueue D cap c k θ x) (hs : Stopped cap c (θ k)) (v : Label) :
    (∃ i < k, x i = v) ↔ v ∈ completeSet D ∧ mass c v ≤ cap := by
  obtain ⟨-, -, -, hpr, hgen, -⟩ :=
    pruneRun_inv (ancClosed_completeSet D) (prioMonoOn_mass hc _) hq.1 k (Nat.le_refl k)
  have heq : θ k = internalSet cap c D := ((lem_bottomUp (cap := cap) hc).2.2 k θ x hq).1 hs
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(hpr i hi).1, hq.2 i hi⟩
  · rintro ⟨hvT, hle⟩
    refine hgen v hvT (fun hvθ => ?_)
    rw [heq] at hvθ
    have hint : cap < mass c v := ((mem_internalSet_iff hc).1 hvθ).1
    omega

end ProveDog.DecisionTheory.L1MDE.BottomUp

#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.mem_completeSet
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.ancClosed_completeSet
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.internalSet_subset_completeSet
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.prioMonoOn_mass
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.stopped_iff_no_step
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.mergeQueue_card
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.internalSet_subset_state
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.state_subset_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.stopped_of_subset_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.mergeQueue_exists
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.lem_bottomUp
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.lem_bottomUp_card
#print axioms ProveDog.DecisionTheory.L1MDE.BottomUp.merged_iff_of_stopped
