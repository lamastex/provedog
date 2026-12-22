/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Max

/-!
# Lem-Backtrack, as written: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack. Of the three layers (definitions, statements,
proofs), this is the proof layer. The module has no definition, so it has no Defs layer of its own; each theorem below
is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Backtrack`, which this module never imports. It imports the
Statements layer's Defs layers (Exact's, for `SEBStep`, `ReachIn`, `BackStep` and `BackFrom`; OneDelta's, for `OnPath`;
ThresholdPaving's, for `CondG`, `internalSet`, `AncClosed` and `IsCherry`; CountMap's and Labels'); the proof modules of
Pipeline (`mbar_bound`), OneDelta (`onPath_start`, `onPath_iterate`), Exact (`back_inv`, `back_step_is_seb`,
`reach_of_back`, `seb_no_step_at_threshold`) and ThresholdPaving (`exists_cherry_below`), for their frozen theorems,
cited, never re-proved; and exactly the Statements' five Mathlib files (no tactic file: every tactic used here is Lean
core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/Backtrack.lean`
(namespace `IasCert.L1MDE.Backtrack`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact`, `IasCert.L1MDE.OneDelta` and `IasCert.L1MDE.Pipeline` read as
the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.OneDelta` and `ProveDog.DecisionTheory.L1MDE.Pipeline`. The six theorems are in
the namespace `ProveDog.DecisionTheory.L1MDE.Backtrack`, with the Statements' `open` and `variable` lines. Every
hypothesis is the statement's own. Where a proof departs from the source's:
- The source's open of `IasCert.L1MDE.MergeWalk` is not here (as in the Statements): no proof names a MergeWalk
  declaration. `exists_cherry_below` (`exists_next`), the source's `Exact.exists_cherry_below`, is ThresholdPaving's.
- `mbar_bound` (`lem_backtrack_mbar`) is cited by its full release name,
  `ProveDog.DecisionTheory.L1MDE.Pipeline.mbar_bound`, in place of the source's `Pipeline.mbar_bound`.
- The source's six `#print axioms` lines (inside the namespace) are after `end`, fully qualified.
- Order lemmas: `le_rfl` (`restart_onPath`) becomes `Nat.le_refl r`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `backT_from` (the zero case's `exact BackFrom.start`, through `next^[0] s = s` by definition, against
  `Function.iterate_zero_apply`; the successor case's split on `Finset.eq_empty_or_nonempty` against `by_cases` on
  `Finset.Nonempty`, the empty state by `Finset.ext` and `Finset.notMem_empty`); `restart_onPath`, both cases (`rw`
  with `h0` / `hj` against `Eq.mpr` of `congrArg`, as OneDelta's `candidates_onPath`); `exists_next` (the step's
  `simp only [dif_pos hne]` against a `show` of the unfolded step and core's `split`; the root's `simp` against the
  same `show` and `split`, the impossible branch by `Finset.not_nonempty_empty` against `Finset.notMem_empty`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Backtrack

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.Exact ProveDog.DecisionTheory.L1MDE.OneDelta

variable {D cap mbar : ℕ} {c : CountMap}

/-- Every state backtracked to from `s*` reaches `s*` by steps of SEBTreeMC: each backtrack step, reversed, is one. -/
theorem back_reaches_top (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar)
    {S : Finset Label} (hb : BackFrom (internalSet cap c D) c S) :
    Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D) := by
  induction hb with
  | start => exact Relation.ReflTransGen.refl
  | @step S S' hb' hstep ih => exact Relation.ReflTransGen.head (back_step_is_seb hc hG hm hb' hstep) ih

/-- Under (T), with `next` the tie-broken backtrack step (a backtrack step from every nonempty state backtracked to,
the root fixed), every iterate of `s*` is a state backtracked to from `s*`. -/
theorem backT_from (next : Finset Label → Finset Label)
    (hnext : ∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S))
    (hroot : next ∅ = ∅) :
    ∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D)) := by
  intro k
  induction k with
  | zero =>
    first
    | exact BackFrom.start
    | (rw [Function.iterate_zero_apply]
       all_goals exact BackFrom.start)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    first
    | (rcases (next^[k] (internalSet cap c D)).eq_empty_or_nonempty with h0 | hne
       · rw [h0, hroot]
         rw [h0] at ih
         exact ih
       · exact BackFrom.step ih (hnext _ ih hne))
    | (by_cases hne : (next^[k] (internalSet cap c D)).Nonempty
       · exact BackFrom.step ih (hnext _ ih hne)
       · have h0 : next^[k] (internalSet cap c D) = ∅ :=
           Finset.ext fun x => ⟨fun hx => (hne ⟨x, hx⟩).elim, fun hx => absurd hx (Finset.notMem_empty x)⟩
         rw [h0, hroot]
         rw [h0] at ih
         exact ih)

/-- **Restarts from earlier states stay on the path.** Round `r` starts at `start r`, the first at `s0`, and each round
`r + 1` restarts from an iterate of the start of SOME earlier round `i ≤ r` (a state an earlier call scored); then every
state any round scores, an iterate of its start, is an iterate of `s0`. `OneDelta.candidates_onPath` is the case
`i = r`. -/
theorem restart_onPath {S : Type*} (next : S → S) (s0 : S) (start : ℕ → S) (h0 : start 0 = s0)
    (hstep : ∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) :
    ∀ r j, OnPath next s0 (next^[j] (start r)) := by
  have hstart : ∀ r, ∀ m ≤ r, OnPath next s0 (start m) := by
    intro r
    induction r with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := by omega
      first
      | (rw [h0]
         exact onPath_start next s0)
      | exact (congrArg (OnPath next s0) h0).mpr (onPath_start next s0)
    | succ r ih =>
      intro m hm
      rcases Nat.lt_or_ge m (r + 1) with hlt | hge
      · exact ih m (by omega)
      · obtain rfl : m = r + 1 := by omega
        obtain ⟨i, hi, j, hj⟩ := hstep r
        first
        | (rw [hj]
           exact onPath_iterate (ih i hi) j)
        | exact (congrArg (OnPath next s0) hj).mpr (onPath_iterate (ih i hi) j)
  intro r j
  exact onPath_iterate (hstart r r (Nat.le_refl r)) j

/-- **(ii)'s hypothesis is not vacuous**: a tie-broken step exists, taking a least-count cherry of every nonempty state
(`ThresholdPaving.exists_cherry_below`, then a least count among the cherries) and fixing the root. -/
theorem exists_next (D cap : ℕ) (c : CountMap) :
    ∃ next : Finset Label → Finset Label,
      (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) ∧ next ∅ = ∅ := by
  classical
  have hex : ∀ S : Finset Label, S.Nonempty → ∃ S', BackStep c S S' := by
    intro S hS
    obtain ⟨v0, hv0⟩ := hS
    obtain ⟨x0, hx0, -⟩ := exists_cherry_below hv0
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (S.filter (IsCherry S)) (mass c)
      ⟨x0, Finset.mem_filter.2 ⟨hx0.1, hx0⟩⟩
    rw [Finset.mem_filter] at hu
    exact ⟨S.erase u, u, hu.2, fun v hv => hmin v (Finset.mem_filter.2 ⟨hv.1, hv⟩), rfl⟩
  refine ⟨fun S => if h : S.Nonempty then Classical.choose (hex S h) else ∅, fun S _ hne => ?_, ?_⟩
  · first
    | (simp only [dif_pos hne]
       exact Classical.choose_spec (hex S hne))
    | (show BackStep c S (if h : S.Nonempty then Classical.choose (hex S h) else ∅)
       split
       · exact Classical.choose_spec (hex S hne)
       · rename_i h
         exact absurd hne h)
  · first
    | (simp; done)
    | (show (if h : (∅ : Finset Label).Nonempty then Classical.choose (hex ∅ h) else ∅) = ∅
       split
       · rename_i h
         first
         | exact absurd h Finset.not_nonempty_empty
         | (obtain ⟨x, hx⟩ := h
            exact absurd hx (Finset.notMem_empty x))
       · rfl)

/-- **Lem-Backtrack**, as written. Assume (G) and `mbar > D * floor(n / (cap + 1))`, and backtrack from `s*` by
merging a cherry of least count at each step, ties broken in any way.
(i) Every state `S` backtracked to keeps the merge order (its split set is ancestor-closed inside `s*`, and every
merged node holds at most as many points as every node still split), is reached from the root by SEBTreeMC in `|S|`
steps, and reaches `s*` by SEBTreeMC steps; at `s*` SEBTreeMC stops. So every such state is a state of an SEBTreeMC
path that ends at `s*`.
(ii) Under (T), with `next` the tie-broken step (any deterministic tie-break): every state of the path `P` (an iterate
of `s*`) is a state backtracked to, so (i) holds for it; and a search whose round `r` starts at `start r`, the first at
`s*` and each later one at an iterate of the start of some earlier round (a restart from an earlier scored state),
scores only states of `P`, each one backtracked to. -/
theorem lem_backtrack (hc : AtDepth D c) (hG : CondG D cap c) (hm : D * (total c / (cap + 1)) < mbar) :
    (∀ S : Finset Label, BackFrom (internalSet cap c D) c S →
        (AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
          ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v) ∧
        ReachIn D cap mbar c S.card S ∧
        Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D)) ∧
      (¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S') ∧
      (∀ next : Finset Label → Finset Label,
        (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) → next ∅ = ∅ →
          (∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D))) ∧
          ∀ start : ℕ → Finset Label, start 0 = internalSet cap c D →
            (∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) →
              ∀ r j, OnPath next (internalSet cap c D) (next^[j] (start r)) ∧
                BackFrom (internalSet cap c D) c (next^[j] (start r))) := by
  refine ⟨fun S hb => ⟨back_inv hc hb, reach_of_back hc hG hm S.card S rfl hb, back_reaches_top hc hG hm hb⟩,
    seb_no_step_at_threshold hc hG, fun next hnext hroot => ⟨backT_from next hnext hroot, ?_⟩⟩
  intro start h0 hstart r j
  have hP := restart_onPath next (internalSet cap c D) start h0 hstart r j
  refine ⟨hP, ?_⟩
  obtain ⟨k, hk⟩ := hP
  rw [← hk]
  exact backT_from next hnext hroot k

/-- Lem-Backtrack (i)'s two runs at the leaf cap `mbar = 1 + ceil(D n / cap)`, `cap >= 1` (`Pipeline.mbar_bound`). -/
theorem lem_backtrack_mbar (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap) {S : Finset Label}
    (hb : BackFrom (internalSet cap c D) c S) :
    ReachIn D cap (1 + (D * total c + cap - 1) / cap) c S.card S ∧
      Relation.ReflTransGen (SEBStep D cap (1 + (D * total c + cap - 1) / cap) c) S (internalSet cap c D) :=
  ⟨reach_of_back hc hG (ProveDog.DecisionTheory.L1MDE.Pipeline.mbar_bound hcap D (total c)) S.card S rfl hb,
    back_reaches_top hc hG (ProveDog.DecisionTheory.L1MDE.Pipeline.mbar_bound hcap D (total c)) hb⟩

end ProveDog.DecisionTheory.L1MDE.Backtrack

#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.back_reaches_top
#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.backT_from
#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.restart_onPath
#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.exists_next
#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack
#print axioms ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack_mbar
