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

/-!
# Lem-Rounds (b) on the book's path `P`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. It imports only Defs layers (this module's, for `stepLen` and `maxStep`; LemRounds' (`Run`,
`Run.Runs`); GapRounds' (`Run`, `Consec`, `Settled`, `Run.stopRound`); CertifiedSearch's (`arc`); ArcPath's
(`arcLen`); Exact's (`BackStep`, `BackFrom`); ThresholdPaving's (`internalSet`, `leafSet`, `IsCherry`); CountMap's
(`CountMap`, `AtDepth`, `total`, `mass`, `coarsen`) and Labels' (`Label`)) and Mathlib, never a proof module, and it is
never imported together with the proof module. RoundsLemma, whose `lem_rounds_book` the proof module cites, has no
Defs layer, so it is not imported here. This file is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof
module's, less the tactic files, so that each statement (`Real.logb`, the ceiling `⌈·⌉` on `ℝ`, the iterate `f^[n]`,
`Finset.image`, the casts from `ℕ` to `ℝ`) elaborates with the same instances on both sides. The `variable` line and
the `open` lines are part of the statements and are kept.

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath` (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.RoundsOnPath`). No theorem sits in a Defs layer, so all thirteen are here.
The statements are the v4.32 development's, but for the names that moved with their modules, in `lem_rounds_onP`
only: LemRounds' `Run` (twice, in clause (a)) is written in full at its new home,
`ProveDog.DecisionTheory.L1MDE.LemRounds.Run` (the source wrote it in the v4.32 development's `L1MDE.LemRounds`), and
GapRounds' `Run` (the binder `S`) at its new home, `ProveDog.DecisionTheory.L1MDE.GapRounds.Run` (the source wrote it
in GapRounds' old namespace `ProveDog.L1MDE.GapRounds`); the same constants RoundsLemma's `lem_rounds_book` names. The
binder line of `S` is wrapped after `(hk : 2 ≤ k)` to keep 120 characters (whitespace only). The namespaces opened
move from the v4.32 development's `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.Exact` and
`L1MDE.CertifiedSearch` and from the old namespaces of GapRounds and ArcPath to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch`, `ProveDog.DecisionTheory.L1MDE.GapRounds` and
`ProveDog.DecisionTheory.L1MDE.ArcPath`, and each selective `open` names only the definitions among the source's
names (`Label`; `CountMap`, `AtDepth`, `total`, `mass`, `coarsen`; `internalSet`, `leafSet`, `IsCherry`; `BackStep`,
`BackFrom`; `arc`; `Consec`, `Settled`; `arcLen`). `IsCherry`, which the source took from Exact, now sits in
ThresholdPaving's Defs layer, so it is opened from there. The theorems the source also opened
(CountMap's `mass_children`, `total_coarsen`; ThresholdPaving's `mem_internalSet_iff`; Backtrack's `backT_from`;
CertifiedSearch's `total_arc_le`; RoundsLemma's `path_card`, `path_card_iterate`, `lem_rounds_book`) live in proof
modules, which this layer never imports, and no statement names them. `lem_rounds_onP` names GapRounds'
`Run.stopRound`, now the GapRounds Defs layer's `sInf` form; its statement text is unchanged.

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

/-! ### `d` and `σ` on the path `P` -/

/-- A step's `|#(uL) - #(uR)|` is nonnegative. -/
theorem arcLen_nonneg (c : CountMap) (u : Label) : 0 ≤ arcLen c u := by
  sorry

/-- Telescoping along decreasing sets: the nodes dropped at the steps `0, ..., t - 1` and the nodes still in
`next^[t] S` make up `S`, so `Σ_{i<t} Σ_{θ_i \ θ_{i+1}} f + Σ_{θ_t} f = Σ_S f`. -/
theorem sum_steps (next : Finset Label → Finset Label) (S : Finset Label)
    (hsub : ∀ t, next^[t + 1] S ⊆ next^[t] S) (f : Label → ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, ∑ u ∈ next^[i] S \ next^[i + 1] S, f u) + ∑ u ∈ next^[t] S, f u = ∑ u ∈ S, f u := by
  sorry

variable {D cap : ℕ} {c : CountMap}

/-- The states of `P` decrease, `θ_{t+1} ⊆ θ_t`: a backtrack step erases one node (at every state backtracked to,
Backtrack's `backT_from`), and the root is fixed. -/
theorem path_sub (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : next^[t + 1] (internalSet cap c D) ⊆ next^[t] (internalSet cap c D) := by
  sorry

/-- **Lem-Rounds (b)'s `0 <= d`:** every step length of `P` is nonnegative. -/
theorem stepLen_nonneg (next : Finset Label → Finset Label) (i : ℕ) : 0 ≤ stepLen D cap c next i := by
  sorry

/-- No step past the root: `d i = 0` for `i >= H = |I(s*)|` (`θ_i = ∅`, RoundsLemma's `path_card_iterate`). -/
theorem stepLen_of_le (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {i : ℕ} (hi : (internalSet cap c D).card ≤ i) : stepLen D cap c next i = 0 := by
  sorry

/-- **Lem-Rounds (b)'s `d <= σ`:** every step of `P` is at most the largest one. -/
theorem stepLen_le_maxStep (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (i : ℕ) : stepLen D cap c next i ≤ maxStep D cap c next := by
  sorry

/-- **`σ` is the largest step, not only a bound:** `σ = d i` for some `i <= H`. -/
theorem maxStep_attained (next : Finset Label → Finset Label) :
    ∃ i ≤ (internalSet cap c D).card, maxStep D cap c next = stepLen D cap c next i := by
  sorry

/-- **Lem-Arc (i) on `P`.** While `θ_t` is not the root, step `t` merges a least-count cherry `u` of `θ_t` (the
backtrack step under (T)), `θ_{t+1} = θ_t \ {u}`, and its arc length is `d t = |#(uL) - #(uR)|/n'`. -/
theorem stepLen_merge (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {t : ℕ} (hne : (next^[t] (internalSet cap c D)).Nonempty) :
    ∃ u, IsCherry (next^[t] (internalSet cap c D)) u ∧
      (∀ v, IsCherry (next^[t] (internalSet cap c D)) v → mass c u ≤ mass c v) ∧
      next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u ∧
      stepLen D cap c next t = arcLen c u / (total c : ℝ) := by
  sorry

/-! ### Lem-Arc (ii) on `P`: `A = arc(0, H) <= D` -/

/-- **Lem-Arc (ii)'s count at one depth.** The internal nodes of `s*` at depth `k` are distinct cells of the depth-`k`
coarsening, each holding `#(u) > cap` of its points, so their counts sum to at most `n'`. -/
theorem level_mass_le (hc : AtDepth D c) (k : ℕ) :
    ∑ u ∈ (internalSet cap c D).filter (fun u => u.length = k), mass c u ≤ total c := by
  sorry

/-- **Lem-Arc (ii), the total, over the nodes:** `Σ_{u ∈ I(s*)} |#(uL) - #(uR)|/n' <= D`, by CertifiedSearch's
`total_arc_le`: every internal node has depth `< D`, `|#(uL) - #(uR)| <= #(uL) + #(uR) = #(u)` (CountMap's
`mass_children`), and the counts at one depth sum to at most `n'` (`level_mass_le`). At `n' = 0` every term is `0`. -/
theorem sum_arcLen_le (hc : AtDepth D c) :
    ∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ) ≤ D := by
  sorry

/-- **Each internal node of `s*` is merged once along `P`:** `arc(0, H) = Σ_{u ∈ I(s*)} |#(uL) - #(uR)|/n'`
(`sum_steps` over the decreasing states, `path_sub`, with `θ_H = ∅`, RoundsLemma's `path_card`). -/
theorem arc_stepLen (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    arc (stepLen D cap c next) 0 (internalSet cap c D).card =
      ∑ u ∈ internalSet cap c D, arcLen c u / (total c : ℝ) := by
  sorry

/-- **Lem-Arc (ii) on `P`: `A = arc(0, H) <= D`** (`arc_stepLen`, `sum_arcLen_le`). -/
theorem arc_stepLen_le (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    arc (stepLen D cap c next) 0 (internalSet cap c D).card ≤ D := by
  sorry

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
  sorry

end ProveDog.DecisionTheory.L1MDE.RoundsOnPath
