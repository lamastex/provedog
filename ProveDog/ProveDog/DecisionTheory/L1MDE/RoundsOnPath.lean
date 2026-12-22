/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.LemRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-!
# Lem-Rounds (b) on the book's path `P`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`stepLen`, `maxStep`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RoundsOnPath`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements
layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RoundsOnPath`, which this module never imports. It imports the
Statements' own Defs layers (RoundsOnPath, LemRounds, GapRounds, CertifiedSearch, ArcPath, Exact, ThresholdPaving,
CountMap, Labels) and Mathlib files; the proof modules of RoundsLemma (ported in parallel; for `lem_rounds_book`,
`path_card`, `path_card_iterate`), Backtrack (for `backT_from`), CertifiedSearch (for `total_arc_le`), ArcPath (the
source's own import; no ArcPath theorem is cited, only the Defs layer's `arcLen`), ThresholdPaving (for
`mem_internalSet_iff`) and CountMap (for `mass_children`, `total_coarsen`), cited under their frozen Statements names,
never re-proved; and one tactic file, `Mathlib.Tactic.Linarith` (the source's, for `sum_arcLen_le`).

THE PATH. As in RoundsLemma: under (T), `next` is the tie-broken backtrack step (a least-count cherry merged at every
nonempty state backtracked to, the root fixed), `θ_t = next^[t] I(s*)` with `I(s*) = internalSet cap c D`, and
`H = |I(s*)|` (RoundsLemma's `path_card`: `θ_H` is the root, reached first there). `d i = stepLen D cap c next i`
(Lem-Arc (i)) and `σ = maxStep D cap c next`, the largest of `d 0, ..., d H`.

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
1. `d i` is Lem-Arc (i)'s value `|#(uL) - #(uR)|/n'` for the node the step merges, not the integral `∫|f_i - f_{i+1}|`:
   the path model here (count maps on labels) has no densities. That the integral equals this value is
   CertifiedSearch's `cherry_step` (real arithmetic on the cherry's halves), not composed here.
2. `σ` is the book's first description, the largest arc length of one step of `P` (`maxStep`, attained). Its second
   description, the largest `|#(uL) - #(uR)|/n'` over the internal nodes of `s*`, is the same number (each node is
   merged once, `arc_stepLen`), but that equality is not proved here; no clause needs it.
3. `d` and `σ` enter `lem_rounds_onP` as the definitions `hdP : d = stepLen D cap c next`, `hσP : σ = maxStep D cap c
   next` (substituted in the proof), so its (b) conjuncts read exactly as `lem_rounds_book`'s.
4. Lem-Arc (ii) needs neither (G) nor `cap >= 1` here: only `AtDepth D c`, already a premise of `lem_rounds_book`. The
   remaining premises are `lem_rounds_book`'s own: (T) (`next`, `hnext`, `hroot`), `k >= 2`, `ξ >= 0` (GapRounds' `hξ`)
   and the run `S`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/RoundsOnPath.lean` (namespace `ProveDog.DecisionTheory.L1MDE.RoundsOnPath`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`,
`IasCert.L1MDE.Exact`, `IasCert.L1MDE.Backtrack`, `IasCert.L1MDE.CertifiedSearch`, `ProveDog.L1MDE.GapRounds` and
`ProveDog.L1MDE.ArcPath` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.Backtrack`, `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`,
`ProveDog.DecisionTheory.L1MDE.GapRounds` and `ProveDog.DecisionTheory.L1MDE.ArcPath`. The source's two definitions
are in the Defs layer; this module defines nothing. The thirteen statements are the Statements layer's, in its order
(`lem_rounds_onP` writes LemRounds' and GapRounds' `Run` at their release homes, as the Statements do). Every
hypothesis is the statement's own. Where a proof departs from the source's:
- OPEN: this module keeps the Statements' seven selective `open` lines exactly (`IsCherry` from ThresholdPaving, where
  it now sits, not Exact), and ADDS five selective `open` lines (not in the Statements) naming the cited theorems,
  exactly as the source's own `open` lines did: CountMap's `mass_children`, `total_coarsen`; ThresholdPaving's
  `mem_internalSet_iff`; Backtrack's `backT_from`; CertifiedSearch's `total_arc_le`; RoundsLemma's `path_card`,
  `path_card_iterate`, `lem_rounds_book`.
- Two private helpers, never in Defs:
  - `roundsOnPath_sum_sdiff_aux` stands behind `sum_steps`' `Finset.sum_sdiff` step (the source's step first; then a
    split of the larger set by `Finset.sum_filter_add_sum_filter_not`, with `Finset.mem_filter`, `Finset.mem_sdiff`
    and `add_comm`);
  - `roundsOnPath_div_mul_cancel_aux` stands behind `sum_arcLen_le`'s `div_mul_cancel₀` step (the source's step first;
    then `div_eq_mul_inv`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_one`, as the green HistogramDev port's
    `histDev_div_mul_cancel_aux`; then `simp`).
- `stepLen_le_maxStep`: the source's `(by omega)` arguments of `Finset.mem_range.2` are given their types
  (`show _ < _ by omega`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `sum_steps` (the zero case's `simp` against `Finset.sum_range_zero`, `zero_add` and `all_goals rfl`);
  `stepLen_of_le` (`Finset.empty_sdiff`, `Finset.sum_empty` against `simp`); `maxStep_attained`
  (`Finset.nonempty_range_add_one` against the witness `0`); `stepLen_merge` (`Finset.sdiff_erase_self` against `ext`
  with `Finset.mem_sdiff`, `Finset.mem_erase`, `Finset.mem_singleton`; `Finset.sum_singleton` against `simp`);
  `level_mass_le` (the `rfl` step to `total` against `unfold total Finsupp.sum`); `sum_arcLen_le` (`div_zero` against
  `simp`; `Nat.cast_sum` against `exact_mod_cast`); `arc_stepLen` (`Nat.Ico_zero_eq_range` against `ext` with
  `Finset.mem_Ico`, `Finset.mem_range`); `lem_rounds_onP` (`Finset.nonempty_iff_ne_empty` against
  `Finset.eq_empty_or_nonempty` with `Or.resolve_left`, stated as a `have`).
- The source's thirteen `#print axioms` lines follow `end`, fully qualified, in the Statements' order.
- Every other proof step is the source's own, read against the release RoundsLemma / Backtrack / CertifiedSearch /
  ThresholdPaving / CountMap Statements' signatures (argument order unchanged by the move).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.RoundsOnPath

open ProveDog.RegularPaving.Labels (Label)
open ProveDog.RegularPaving.CountMap (CountMap AtDepth total mass coarsen)
open ProveDog.RegularPaving.ThresholdPaving (internalSet leafSet IsCherry)
open ProveDog.DecisionTheory.L1MDE.Exact (BackStep BackFrom)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)
open ProveDog.DecisionTheory.L1MDE.GapRounds (Consec Settled)
open ProveDog.DecisionTheory.L1MDE.ArcPath (arcLen)

open ProveDog.RegularPaving.CountMap (mass_children total_coarsen)
open ProveDog.RegularPaving.ThresholdPaving (mem_internalSet_iff)
open ProveDog.DecisionTheory.L1MDE.Backtrack (backT_from)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (total_arc_le)
open ProveDog.DecisionTheory.L1MDE.RoundsLemma (path_card path_card_iterate lem_rounds_book)

/-! ### Helpers (private to this proof module) -/

/-- `∑_{s₂ \ s₁} f + ∑_{s₁} f = ∑_{s₂} f` for `s₁ ⊆ s₂` (the source's `Finset.sum_sdiff` step of `sum_steps`, then a
split of `s₂` by membership in `s₁`). -/
private theorem roundsOnPath_sum_sdiff_aux {s₁ s₂ : Finset Label} (h : s₁ ⊆ s₂) (f : Label → ℝ) :
    ∑ x ∈ s₂ \ s₁, f x + ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x := by
  first
  | exact Finset.sum_sdiff h
  | (rw [← Finset.sum_filter_add_sum_filter_not s₂ (fun x => x ∈ s₁) f]
     have e1 : s₂.filter (fun x => x ∈ s₁) = s₁ := by
       ext x
       rw [Finset.mem_filter]
       exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
     have e2 : s₂.filter (fun x => ¬ x ∈ s₁) = s₂ \ s₁ := by
       ext x
       rw [Finset.mem_filter, Finset.mem_sdiff]
       all_goals exact Iff.rfl
     rw [e1, e2, add_comm])

/-- `a / t * t = a` for `t ≠ 0` (the source's `div_mul_cancel₀` step of `sum_arcLen_le`). -/
private theorem roundsOnPath_div_mul_cancel_aux (a : ℝ) {t : ℝ} (ht : t ≠ 0) : a / t * t = a := by
  first
  | exact div_mul_cancel₀ a ht
  | (rw [div_eq_mul_inv, mul_assoc, mul_comm t⁻¹ t, mul_inv_cancel₀ ht, mul_one])
  | (simp [ht]; done)

/-! ### `d` and `σ` on the path `P` -/

/-- A step's `|#(uL) - #(uR)|` is nonnegative. -/
theorem arcLen_nonneg (c : CountMap) (u : Label) : 0 ≤ arcLen c u := by
  unfold arcLen
  exact abs_nonneg _

/-- Telescoping along decreasing sets: the nodes dropped at the steps `0, ..., t - 1` and the nodes still in
`next^[t] S` make up `S`, so `Σ_{i<t} Σ_{θ_i \ θ_{i+1}} f + Σ_{θ_t} f = Σ_S f`. -/
theorem sum_steps (next : Finset Label → Finset Label) (S : Finset Label)
    (hsub : ∀ t, next^[t + 1] S ⊆ next^[t] S) (f : Label → ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, ∑ u ∈ next^[i] S \ next^[i + 1] S, f u) + ∑ u ∈ next^[t] S, f u = ∑ u ∈ S, f u := by
  induction t with
  | zero =>
    first
    | (simp; done)
    | (rw [Finset.sum_range_zero, zero_add]
       all_goals rfl)
  | succ t ih =>
    rw [Finset.sum_range_succ, add_assoc, roundsOnPath_sum_sdiff_aux (hsub t) f]
    exact ih

variable {D cap : ℕ} {c : CountMap}

/-- The states of `P` decrease, `θ_{t+1} ⊆ θ_t`: a backtrack step erases one node (at every state backtracked to,
Backtrack's `backT_from`), and the root is fixed. -/
theorem path_sub (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : next^[t + 1] (internalSet cap c D) ⊆ next^[t] (internalSet cap c D) := by
  rw [Function.iterate_succ_apply']
  rcases (next^[t] (internalSet cap c D)).eq_empty_or_nonempty with h0 | hne
  · have e : next (next^[t] (internalSet cap c D)) = ∅ := by rw [h0, hroot]
    rw [e]
    exact Finset.empty_subset _
  · obtain ⟨u, -, -, he⟩ := hnext _ (backT_from next hnext hroot t) hne
    rw [he]
    exact Finset.erase_subset u _

/-- **Lem-Rounds (b)'s `0 <= d`:** every step length of `P` is nonnegative. -/
theorem stepLen_nonneg (next : Finset Label → Finset Label) (i : ℕ) : 0 ≤ stepLen D cap c next i := by
  unfold stepLen
  exact Finset.sum_nonneg fun u _ => div_nonneg (arcLen_nonneg c u) (Nat.cast_nonneg _)

/-- No step past the root: `d i = 0` for `i >= H = |I(s*)|` (`θ_i = ∅`, RoundsLemma's `path_card_iterate`). -/
theorem stepLen_of_le (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {i : ℕ} (hi : (internalSet cap c D).card ≤ i) : stepLen D cap c next i = 0 := by
  have h0 : next^[i] (internalSet cap c D) = ∅ := by
    apply Finset.card_eq_zero.1
    rw [path_card_iterate next hnext hroot i]
    omega
  unfold stepLen
  rw [h0]
  first
  | (rw [Finset.empty_sdiff, Finset.sum_empty]; done)
  | (simp; done)

/-- **Lem-Rounds (b)'s `d <= σ`:** every step of `P` is at most the largest one. -/
theorem stepLen_le_maxStep (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (i : ℕ) : stepLen D cap c next i ≤ maxStep D cap c next := by
  unfold maxStep
  by_cases hi : i ≤ (internalSet cap c D).card
  · exact Finset.le_sup' (stepLen D cap c next)
      (Finset.mem_range.2 (show i < (internalSet cap c D).card + 1 by omega))
  · rw [stepLen_of_le next hnext hroot (show (internalSet cap c D).card ≤ i by omega)]
    exact le_trans (stepLen_nonneg next 0)
      (Finset.le_sup' (stepLen D cap c next)
        (Finset.mem_range.2 (show 0 < (internalSet cap c D).card + 1 by omega)))

/-- **`σ` is the largest step, not only a bound:** `σ = d i` for some `i <= H`. -/
theorem maxStep_attained (next : Finset Label → Finset Label) :
    ∃ i ≤ (internalSet cap c D).card, maxStep D cap c next = stepLen D cap c next i := by
  unfold maxStep
  have hne : (Finset.range ((internalSet cap c D).card + 1)).Nonempty := by
    first
    | exact Finset.nonempty_range_add_one
    | exact ⟨0, Finset.mem_range.2 (show 0 < (internalSet cap c D).card + 1 by omega)⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hne (stepLen D cap c next)
  have hi' := Finset.mem_range.1 hi
  exact ⟨i, by omega, he⟩

/-- **Lem-Arc (i) on `P`.** While `θ_t` is not the root, step `t` merges a least-count cherry `u` of `θ_t` (the
backtrack step under (T)), `θ_{t+1} = θ_t \ {u}`, and its arc length is `d t = |#(uL) - #(uR)|/n'`. -/
theorem stepLen_merge (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {t : ℕ} (hne : (next^[t] (internalSet cap c D)).Nonempty) :
    ∃ u, IsCherry (next^[t] (internalSet cap c D)) u ∧
      (∀ v, IsCherry (next^[t] (internalSet cap c D)) v → mass c u ≤ mass c v) ∧
      next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u ∧
      stepLen D cap c next t = arcLen c u / (total c : ℝ) := by
  obtain ⟨u, hu, hmin, he⟩ := hnext _ (backT_from next hnext hroot t) hne
  have he' : next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u := by
    rw [Function.iterate_succ_apply']
    exact he
  refine ⟨u, hu, hmin, he', ?_⟩
  have hsd : next^[t] (internalSet cap c D) \ (next^[t] (internalSet cap c D)).erase u = {u} := by
    first
    | exact Finset.sdiff_erase_self hu.1
    | (ext x
       rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
       constructor
       · intro hx
         by_cases hxu : x = u
         · exact hxu
         · exact (hx.2 ⟨hxu, hx.1⟩).elim
       · intro hx
         rw [hx]
         exact ⟨hu.1, fun h => h.1 rfl⟩)
  unfold stepLen
  rw [he', hsd]
  first
  | (rw [Finset.sum_singleton]; done)
  | (simp; done)

/-! ### Lem-Arc (ii) on `P`: `A = arc(0, H) <= D` -/

/-- **Lem-Arc (ii)'s count at one depth.** The internal nodes of `s*` at depth `k` are distinct cells of the depth-`k`
coarsening, each holding `#(u) > cap` of its points, so their counts sum to at most `n'`. -/
theorem level_mass_le (hc : AtDepth D c) (k : ℕ) :
    ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), mass c u ≤ total c := by
  calc ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), mass c u
      = ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), coarsen k c u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_filter] at hu
        unfold mass
        rw [hu.2]
    _ ≤ ∑ u ∈ (coarsen k c).support, coarsen k c u := by
        refine Finset.sum_le_sum_of_subset ?_
        intro u hu
        rw [Finset.mem_filter] at hu
        have hint : cap < mass c u := ((mem_internalSet_iff hc).1 hu.1).1
        have hm : mass c u = coarsen k c u := by
          unfold mass
          rw [hu.2]
        rw [Finsupp.mem_support_iff]
        omega
    _ = total (coarsen k c) := by
        first
        | exact rfl
        | (unfold total Finsupp.sum; rfl)
    _ = total c := total_coarsen k c

/-- **Lem-Arc (ii), the total, over the nodes:** `Σ_{u ∈ I(s*)} |#(uL) - #(uR)|/n' <= D`, by CertifiedSearch's
`total_arc_le`: every internal node has depth `< D`, `|#(uL) - #(uR)| <= #(uL) + #(uR) = #(u)` (CountMap's
`mass_children`), and the counts at one depth sum to at most `n'` (`level_mass_le`). At `n' = 0` every term is `0`. -/
theorem sum_arcLen_le (hc : AtDepth D c) :
    ∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ) ≤ D := by
  rcases Nat.eq_zero_or_pos (total c) with h0 | hpos
  · have hz : ∀ u, arcLen c u / (total c : ℝ) = 0 := fun u => by
      first
      | (rw [h0, Nat.cast_zero, div_zero]; done)
      | (simp [h0]; done)
    have hs : ∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ) = 0 :=
      Finset.sum_eq_zero fun u _ => hz u
    rw [hs]
    exact Nat.cast_nonneg D
  · have hn : (0 : ℝ) < (total c : ℝ) := by exact_mod_cast hpos
    have hlen : ∀ u ∈ internalSet cap c D,
        (total c : ℝ) * (arcLen c u / (total c : ℝ)) ≤ (mass c u : ℝ) := by
      intro u hu
      have hm : mass c u = mass c (false :: u) + mass c (true :: u) :=
        mass_children hc ((mem_internalSet_iff hc).1 hu).2
      have hm' : (mass c u : ℝ) = (mass c (false :: u) : ℝ) + (mass c (true :: u) : ℝ) := by
        exact_mod_cast hm
      have ha : (0 : ℝ) ≤ (mass c (false :: u) : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ (mass c (true :: u) : ℝ) := Nat.cast_nonneg _
      rw [mul_comm (total c : ℝ) (arcLen c u / (total c : ℝ)),
        roundsOnPath_div_mul_cancel_aux (arcLen c u) hn.ne', hm']
      unfold arcLen
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlevel : ∀ k < D,
        ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), (mass c u : ℝ) ≤ (total c : ℝ) := by
      intro k _
      have h : ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), mass c u ≤ total c :=
        level_mass_le hc k
      first
      | (have h' : ((∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), mass c u : ℕ) : ℝ) ≤
            (total c : ℝ) := Nat.cast_le.2 h
         rw [Nat.cast_sum] at h'
         exact h')
      | exact_mod_cast h
    exact total_arc_le (internalSet cap c D) List.length D (fun u => arcLen c u / (total c : ℝ))
      (fun u => (mass c u : ℝ)) (total c : ℝ) hn (fun u hu => ((mem_internalSet_iff hc).1 hu).2) hlen hlevel

/-- **Each internal node of `s*` is merged once along `P`:** `arc(0, H) = Σ_{u ∈ I(s*)} |#(uL) - #(uR)|/n'`
(`sum_steps` over the decreasing states, `path_sub`, with `θ_H = ∅`, RoundsLemma's `path_card`). -/
theorem arc_stepLen (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    arc (stepLen D cap c next) 0 (internalSet cap c D).card =
      ∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ) := by
  have h := sum_steps next (internalSet cap c D) (path_sub next hnext hroot)
    (fun u => arcLen c u / (total c : ℝ)) (internalSet cap c D).card
  rw [(path_card hc next hnext hroot).1, Finset.sum_empty, add_zero] at h
  have hIco : Finset.Ico 0 (internalSet cap c D).card = Finset.range (internalSet cap c D).card := by
    first
    | exact Nat.Ico_zero_eq_range
    | (ext x
       rw [Finset.mem_Ico, Finset.mem_range]
       exact ⟨fun hx => hx.2, fun hx => ⟨Nat.zero_le x, hx⟩⟩)
  unfold arc
  rw [hIco]
  exact h

/-- **Lem-Arc (ii) on `P`: `A = arc(0, H) <= D`** (`arc_stepLen`, `sum_arcLen_le`). -/
theorem arc_stepLen_le (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    arc (stepLen D cap c next) 0 (internalSet cap c D).card ≤ D := by
  rw [arc_stepLen hc next hnext hroot]
  exact sum_arcLen_le hc

/-! ### Lem-Rounds (b) on `P` -/

/-- **Lem-Rounds on the book's path `P`**, with no premise `A <= D`: (a) as RoundsLemma's
`lem_rounds_book` states it (the zoom's round count in log form, at most `2k - 2` candidates, the `k = 3` run), and
(b) as follows. Under (T) (`next`), with
`d` the arc lengths of the steps of `P` (`hdP`, Lem-Arc (i)) and `σ` the largest of them (`hσP`), and the gap search's
run `S` on `P` (`H = |I(s*)|`, `k >= 2`, `ξ >= 0`):
- `d` and `σ`: step `t < H` merges a least-count cherry `u` of `θ_t` and `d t = |#(uL) - #(uR)|/n'` (`stepLen_merge`);
  `d i = 0` past the root (`stepLen_of_le`); `0 <= d` (`stepLen_nonneg`); `d <= σ` (`stepLen_le_maxStep`) with `σ`
  attained (`maxStep_attained`); `A = arc(0, H) = Σ_{u ∈ I(s*)} |#(uL) - #(uR)|/n'` (`arc_stepLen`) and, Lem-Arc (ii),
  `A <= D` (`arc_stepLen_le`);
- the path `P`, (b)(i), (b)(ii) and (b)(iii), exactly as RoundsLemma's `lem_rounds_book` states them, at this `d` and
  `σ`, its premise `hAD` discharged by `arc_stepLen_le`. -/
theorem lem_rounds_onP (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {d : ℕ → ℝ} (hdP : d = stepLen D cap c next) {σ : ℝ} (hσP : σ = maxStep D cap c next)
    {k : ℕ} {ξ ε0 Δbar : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k (internalSet cap c D).card d ξ ε0 Δbar) (hk : 2 ≤ k)
    (hξ : 0 ≤ ξ) :
    -- (a), the zoom, for every `k >= 4` and `L₃ >= k` (RoundsLemma's `lem_rounds_book` (a), unchanged)
    (∀ (k L3 : ℕ), 4 ≤ k → k ≤ L3 → ∀ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3,
      (∃ N : ℕ, ¬ R.Runs N ∧ (∀ j < N, R.Runs j) ∧
        ((N + 1 : ℕ) : ℤ) ≤
          2 + max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉) ∧
      (∀ r, R.Runs r → R.h r ≤ 2 * k - 2) ∧
      (∀ r, R.Runs r → ¬ R.Runs (r + 1) → 2 * R.sd r + 1 ≤ 2 * k - 2)) ∧
    -- (a), `k = 3`: the zoom need not stop
    (∃ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run 3 5, (∀ r, R.Runs r) ∧
      ∀ r, R.sd r = R.s r ∧ R.X (r + 1) = R.X r ∧ R.s (r + 1) = R.s r) ∧
    -- `d` and `σ` on `P`: Lem-Arc (i), no step past the root, `0 <= d <= σ`, `σ` attained, Lem-Arc (ii)
    ((∀ t < (internalSet cap c D).card, ∃ u, IsCherry (next^[t] (internalSet cap c D)) u ∧
        (∀ v, IsCherry (next^[t] (internalSet cap c D)) v → mass c u ≤ mass c v) ∧
        next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u ∧
        d t = arcLen c u / (total c : ℝ)) ∧
      (∀ i, (internalSet cap c D).card ≤ i → d i = 0) ∧ (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ σ) ∧
      (∃ i ≤ (internalSet cap c D).card, σ = d i) ∧
      arc d 0 (internalSet cap c D).card = (∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ)) ∧
      arc d 0 (internalSet cap c D).card ≤ D) ∧
    -- (b), the path `P`: `θ_H` is the root at `H = |I(s*)|`, and `|P| = H + 1 = |L(s*)|`
    (next^[(internalSet cap c D).card] (internalSet cap c D) = ∅ ∧
      (∀ t < (internalSet cap c D).card, next^[t] (internalSet cap c D) ≠ ∅) ∧
      (∀ t, ∃ t' ≤ (internalSet cap c D).card,
        next^[t] (internalSet cap c D) = next^[t'] (internalSet cap c D)) ∧
      ((Finset.range ((internalSet cap c D).card + 1)).image
        fun t => next^[t] (internalSet cap c D)).card = (leafSet D cap c).card) ∧
    -- (b)(i)
    ((∀ r, S.U (r + 1) = S.U r ↔ ∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u') ∧
      S.U (S.stopRound + 1) = S.U S.stopRound ∧ (∀ j < S.stopRound, S.U (j + 1) ≠ S.U j) ∧
      S.stopRound + 1 ≤ (leafSet D cap c).card - (S.U 0).card + 1 ∧
      (∀ r, (S.U r).card ≤ (leafSet D cap c).card) ∧
      (leafSet D cap c).card = (internalSet cap c D).card + 1 ∧
      (leafSet D cap c).card ≤ 1 + D * (total c / (cap + 1))) ∧
    -- (b)(ii)
    ((∀ u u', Consec (S.U 0) u u' → arc d u u' ≤ arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) ∧
      (∀ r u u', Consec (S.U r) u u' → ¬ Settled d ξ ε0 Δbar (S.sc r) u u' →
        arc d u (S.mid r u u') ≤ arc d u u' / 2 + σ ∧ arc d (S.mid r u u') u' ≤ arc d u u' / 2 + σ) ∧
      (∀ g : ℕ → ℝ, g 0 ≤ arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ →
        (∀ j, g (j + 1) ≤ g j / 2 + σ) →
          ∀ r, g r ≤ (arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) / 2 ^ r + 2 * σ) ∧
      (∀ r u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' ∨
        arc d u u' ≤ (arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) / 2 ^ r + 2 * σ)) ∧
    -- (b)(iii)
    (σ < ε0 →
      (∃ r : ℕ, (r : ℤ) =
        max 0 ⌈Real.logb 2 ((arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) / (2 * (ε0 - σ)))⌉) ∧
      ∀ r : ℕ, (r : ℤ) =
          max 0 ⌈Real.logb 2 ((arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) / (2 * (ε0 - σ)))⌉ →
        (∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u') ∧
        S.U (r + 1) = S.U r ∧ S.stopRound ≤ r ∧
        ((S.U S.stopRound).card : ℝ) ≤
          k + (arc d 0 (internalSet cap c D).card + ((k : ℝ) - 1) * σ) / (ε0 - σ) ∧
        (0 < σ → ((S.U S.stopRound).card : ℝ) <
          k + (arc d 0 (internalSet cap c D).card + ((k : ℝ) - 1) * σ) / (ε0 - σ)) ∧
        ((S.U S.stopRound).card : ℝ) < k + (D + ((k : ℝ) - 1) * σ) / (ε0 - σ)) := by
  subst hdP
  subst hσP
  obtain ⟨ha, hk3, hP, hb1, hb2, hb3⟩ := lem_rounds_book hc next hnext hroot S hk (stepLen_nonneg next)
    (stepLen_le_maxStep next hnext hroot) hξ (arc_stepLen_le hc next hnext hroot)
  have hne : ∀ t < (internalSet cap c D).card, (next^[t] (internalSet cap c D)).Nonempty := by
    intro t ht
    first
    | exact Finset.nonempty_iff_ne_empty.2 (hP.2.1 t ht)
    | exact ((next^[t] (internalSet cap c D)).eq_empty_or_nonempty).resolve_left (hP.2.1 t ht)
  exact ⟨ha, hk3, ⟨fun t ht => stepLen_merge next hnext hroot (hne t ht),
      fun i hi => stepLen_of_le next hnext hroot hi, stepLen_nonneg next, stepLen_le_maxStep next hnext hroot,
      maxStep_attained next, arc_stepLen hc next hnext hroot, arc_stepLen_le hc next hnext hroot⟩,
    hP, hb1, hb2, hb3⟩

end ProveDog.DecisionTheory.L1MDE.RoundsOnPath

#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.arcLen_nonneg
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.sum_steps
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.path_sub
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.stepLen_nonneg
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.stepLen_of_le
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.stepLen_le_maxStep
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.maxStep_attained
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.stepLen_merge
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.level_mass_le
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.sum_arcLen_le
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.arc_stepLen
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.arc_stepLen_le
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsOnPath.lem_rounds_onP
