/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Union
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB, for a finite depth cap: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no
definition, so it has no Defs layer of its own. Its one theorem, `lem_seb_fin`, is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBLemma`,
which this module never imports. It imports the Defs layers the Statements layer imports (Consistency, for
`SEBTerminal`; SEB, for `CountCrit` and `psiD`; PQThreshold, for `SplitRun` and `IsMaxLeaf`; ThresholdPaving, CountMap
and Labels), the proof modules of SEB (for its frozen `exists_of_not_countCrit`, `maxLeaf_mem_internalSet`,
`sebRun_card_le`, `lem_seb_noG`, `lem_seb_noG_bound` and `lem_seb_noG_threshold_bound`), Exact (for
`ancClosed_insert_leaf`), ThresholdPaving (for `mem_leavesOf`) and Union (for `ancClosed_empty`), with the Defs layers
of Exact and Union, all cited, never re-proved; and the Statements layer's Mathlib files with `Mathlib.Data.Finset.Max`
(for `Finset.exists_max_image`; no tactic file: every tactic used is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/SEBLemma.lean` (namespace `ProveDog.DecisionTheory.L1MDE.SEBLemma`, unchanged),
with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact`,
`ProveDog.L1MDE.PQThreshold` and `ProveDog.L1MDE.Union` read as the release's `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.PQThreshold` and `ProveDog.RegularPaving.Union`. The statement is unchanged, and the
proof is still the source's composition of the cited theorems. Every hypothesis is the statement's own. Where the proof
departs from the source's:
- The source cites Consistency's `exists_sebTerminal`. Consistency's proof module is not ported in this stage (it also
  holds the measure-theoretic `thm_consistency`, which needs a large unported trunk), so this module does not import it.
  In its place, three private helpers, `exists_maxLeaf_psiD`, `sebRun_exists_aux` and `exists_sebTerminal`, are a
  private copy of Consistency's `section Run` (the v4.32 source `ProveDog/ProveDog/DecisionTheory/L1MDE/Consistency.lean`,
  l.228-302), with the names and the statements frozen in `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Consistency`
  (which write PQThreshold's `IsMaxLeaf` in full by its release name). They cite only frozen names of modules already
  proved at v4.36: SEB's `exists_of_not_countCrit` and `maxLeaf_mem_internalSet`, Exact's `ancClosed_insert_leaf`,
  ThresholdPaving's `mem_leavesOf` and Union's `ancClosed_empty`. They are kept here only until Consistency's proof
  module is ported; then they are retired and `lem_seb_fin` cites Consistency's `exists_sebTerminal` again.
- The opens are the Statements layer's, which name definitions only, so SEB's `sebRun_card_le`, `lem_seb_noG`,
  `lem_seb_noG_bound` and `lem_seb_noG_threshold_bound` (opened by the source) are named in full (`lem_seb_fin`).
- In the helpers, against Consistency's source: `not_le.1` (`sebRun_exists_aux`) becomes `omega` on the negated bound;
  `IasCert.L1MDE.Exact.ancClosed_insert_leaf`, `ProveDog.L1MDE.Union.ancClosed_empty` and
  `ProveDog.L1MDE.PQThreshold.IsMaxLeaf` (in `exists_maxLeaf_psiD` and the `show`s of `sebRun_exists_aux`) are named by
  their release names; `exists_sebTerminal` states its empty-subset step as a `have`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `sebRun_exists_aux` (`Finset.insert_subset_iff`, in both cases of the induction, against a direct subset proof through
  `Finset.mem_insert`) and `exists_sebTerminal` (`Finset.empty_subset` against an `intro` with `Finset.notMem_empty`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBLemma

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)

variable {D cap mbar : ℕ} {c : CountMap}

/-! ### Helpers (private to this proof module): a copy of Consistency's `section Run`, until its port -/

/-- **SEBTreeMC can always take a step while the count criterion fails**: the leaves form a nonempty finite set, so a
leaf of largest `ψ_D` exists (any of the tied ones), and it lies in `S_{cap,D}` (SEB's `maxLeaf_mem_internalSet`).
A private copy of Consistency's `exists_maxLeaf_psiD`. -/
private theorem exists_maxLeaf_psiD (hc : AtDepth D c) {S : Finset Label} (hcc : ¬ CountCrit D cap c S) :
    ∃ u, ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u ∧ u ∈ internalSet cap c D := by
  obtain ⟨w, hwL, -, -⟩ := ProveDog.DecisionTheory.L1MDE.SEB.exists_of_not_countCrit hcc
  obtain ⟨u, huL, hmax⟩ := Finset.exists_max_image (leavesOf S) (psiD D c) ⟨w, hwL⟩
  have hu : ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u := ⟨huL, hmax⟩
  exact ⟨u, hu, ProveDog.DecisionTheory.L1MDE.SEB.maxLeaf_mem_internalSet hc hu hcc⟩

/-- **A run of SEBTreeMC can always be continued to a stop.** From an ancestor-closed state `S ⊆ S_{cap,D}` with
`|S_{cap,D}| <= |S| + m`, the `ψ_D` queue has a run that splits a leaf of largest `ψ_D` while the count criterion fails
and the paving has fewer than `mbar` leaves, and that stops, by the count criterion or by the leaf cap, within `m`
splits: each split adds a new node of `S_{cap,D}` (`exists_maxLeaf_psiD`, as in SEB's `sebRun_card_le`), so the
splits cannot outrun `|S_{cap,D}|`. A private copy of Consistency's `sebRun_exists_aux`. -/
private theorem sebRun_exists_aux (hc : AtDepth D c) (m : ℕ) :
    ∀ S : Finset Label, (internalSet cap c D).card ≤ S.card + m → S ⊆ internalSet cap c D →
      AncClosed (· ∈ S) →
      ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) S k θ x ∧
        (∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) ∧
        (CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) := by
  induction m with
  | zero =>
    intro S hm hsub hS
    by_cases hstop : CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card
    · exact ⟨0, fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
        fun j hj => absurd hj (Nat.not_lt_zero j), hstop⟩
    · obtain ⟨hcc, -⟩ := not_or.1 hstop
      obtain ⟨u, hu, huT⟩ := exists_maxLeaf_psiD hc hcc
      have hnot : u ∉ S := ((mem_leavesOf hS).1 hu.1).1
      have hcard := Finset.card_insert_of_notMem hnot
      have hsub' : insert u S ⊆ internalSet cap c D := by
        first
        | exact Finset.insert_subset_iff.2 ⟨huT, hsub⟩
        | (intro w hw
           rcases Finset.mem_insert.1 hw with h | h
           · rw [h]
             exact huT
           · exact hsub h)
      have h1 := Finset.card_le_card hsub'
      exfalso
      omega
  | succ m ih =>
    intro S hm hsub hS
    by_cases hstop : CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card
    · exact ⟨0, fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
        fun j hj => absurd hj (Nat.not_lt_zero j), hstop⟩
    · obtain ⟨hcc, hle⟩ := not_or.1 hstop
      have hlt : (leavesOf S).card < mbar := by omega
      obtain ⟨u, hu, huT⟩ := exists_maxLeaf_psiD hc hcc
      have hnot : u ∉ S := ((mem_leavesOf hS).1 hu.1).1
      have hcard := Finset.card_insert_of_notMem hnot
      have hsub' : insert u S ⊆ internalSet cap c D := by
        first
        | exact Finset.insert_subset_iff.2 ⟨huT, hsub⟩
        | (intro w hw
           rcases Finset.mem_insert.1 hw with h | h
           · rw [h]
             exact huT
           · exact hsub h)
      obtain ⟨k, θ, x, ⟨h0, hrun⟩, hgo, hend⟩ := ih (insert u S) (by omega) hsub'
        (ProveDog.DecisionTheory.L1MDE.Exact.ancClosed_insert_leaf hS hu.1)
      refine ⟨k + 1, (fun i => match i with
        | 0 => S
        | r + 1 => θ r), (fun i => match i with
        | 0 => u
        | r + 1 => x r), ⟨rfl, fun i hi => ?_⟩, fun j hj => ?_, hend⟩
      · cases i with
        | zero =>
          show ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u ∧ θ 0 = insert u S
          exact ⟨hu, h0⟩
        | succ r =>
          show ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) (θ r) (x r) ∧
            θ (r + 1) = insert (x r) (θ r)
          exact hrun r (by omega)
      · cases j with
        | zero =>
          show ¬ CountCrit D cap c S ∧ (leavesOf S).card < mbar
          exact ⟨hcc, hlt⟩
        | succ r =>
          show ¬ CountCrit D cap c (θ r) ∧ (leavesOf (θ r)).card < mbar
          exact hgo r (by omega)

/-- **A terminal state of SEBTreeMC exists** (the non-vacuity of `thm_consistency`'s `hT`): from the root, split a leaf
of largest `ψ_D` while the count criterion fails and the paving has fewer than `mbar` leaves; the run stops, by one of
the two rules, after at most `|S_{cap,D}|` splits (`sebRun_exists_aux` from `S = ∅`). Which run (the law of the ties)
is not chosen here. A private copy of Consistency's `exists_sebTerminal`. -/
private theorem exists_sebTerminal (hc : AtDepth D c) : ∃ S, SEBTerminal D cap mbar c S := by
  have hE : (∅ : Finset Label) ⊆ internalSet cap c D := by
    first
    | exact Finset.empty_subset _
    | (intro v hv
       exact absurd hv (Finset.notMem_empty v))
  obtain ⟨k, θ, x, hrun, hgo, hstop⟩ := sebRun_exists_aux (cap := cap) (mbar := mbar) hc
    (internalSet cap c D).card ∅ (by omega) hE ProveDog.RegularPaving.Union.ancClosed_empty
  exact ⟨θ k, k, θ, x, hrun, hgo, hstop, rfl⟩

/-! ### Lem-SEB, for a finite depth cap -/

/-- **Lem-SEB, for a finite depth cap `D`** (SEBTreeMC reaches the threshold paving). With the count map at the depth
cap and leaf cap `mbar ≥ 1`: a run of SEBTreeMC stops (a terminal state exists), and every run makes at most
`|S_{cap,D}|` splits. Every terminal state `S`, whatever the tie-breaking, stops by its count criterion exactly when
`mbar > |S_{cap,D}|`, and is then `s*_D`; in particular this happens when `mbar > D * floor(n / (cap + 1))`, and under
(G) at `D` the terminal state is then the threshold paving `s*`. -/
theorem lem_seb_fin (hc : AtDepth D c) (hmbar : 0 < mbar) :
    (∃ S : Finset Label, SEBTerminal D cap mbar c S) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) ∅ k θ x →
        (∀ j < k, ¬ CountCrit D cap c (θ j)) → k ≤ (internalSet cap c D).card) ∧
      ∀ S : Finset Label, SEBTerminal D cap mbar c S →
        (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
        (CountCrit D cap c S → S = internalSet cap c D) ∧
        (D * (total c / (cap + 1)) < mbar → CountCrit D cap c S ∧ S = internalSet cap c D) ∧
        (CondG D cap c → D * (total c / (cap + 1)) < mbar → ∀ u : Label, u ∈ S ↔ Internal cap c u) := by
  refine ⟨exists_sebTerminal hc,
    fun k θ x hrun hgo => ProveDog.DecisionTheory.L1MDE.SEB.sebRun_card_le hc hrun hgo, ?_⟩
  intro S hS
  obtain ⟨k, θ, x, hrun, hgo, hstop, rfl⟩ := hS
  obtain ⟨h1, h2, -, -⟩ := ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG hc hmbar hrun hgo hstop
  exact ⟨h1, h2, fun hm => ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG_bound hc hm hrun hgo hstop,
    fun hG hm u => ProveDog.DecisionTheory.L1MDE.SEB.lem_seb_noG_threshold_bound hc hG hm hrun hgo hstop u⟩

end ProveDog.DecisionTheory.L1MDE.SEBLemma

#print axioms ProveDog.DecisionTheory.L1MDE.SEBLemma.lem_seb_fin
