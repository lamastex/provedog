/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.LemRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate

/-!
# Lem-Rounds, as written: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. The module has no definition, so it has no Defs layer of its own: this file imports only the Defs
layers of LemRounds (`Run`, `Run.Runs`), GapRounds (`Run`, `Consec`, `Settled`, `Run.stopRound`), CertifiedSearch
(`arc`), Exact (`BackStep`, `BackFrom`), ThresholdPaving (`internalSet`, `leafSet`), CountMap (`CountMap`, `AtDepth`,
`total`) and Labels (`Label`), and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's, less the tactic files, so that
each statement (`Real.logb`, the ceiling `⌈·⌉` on `ℝ`, the iterate `f^[n]`, `Finset.image`) elaborates with the same
instances on both sides. The `variable` line and the `open` lines are part of the statements and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma` of ProveDog's v4.32 development
(namespace unchanged, `ProveDog.DecisionTheory.L1MDE.RoundsLemma`). No theorem sits in a Defs layer, so all fifteen
are here. The statements are the v4.32 statements, but for the names that moved with their modules: LemRounds' `Run`
(in the statements of `pow_lt_of_runs`, `round_le_log`, `numRounds_le_log`, `k3_forever` and `lem_rounds_book`) is
written in full at its new home, `ProveDog.DecisionTheory.L1MDE.LemRounds.Run` (the source wrote it in the v4.32
development's `L1MDE.LemRounds`), and GapRounds' `Run` (in the statements of `strict_D_all`, `gap_run` and
`lem_rounds_book`) at its new home, `ProveDog.DecisionTheory.L1MDE.GapRounds.Run` (the source wrote it in GapRounds'
old namespace `ProveDog.L1MDE.GapRounds`). Two binder lists are wrapped at a binder boundary to keep the lines at 120
characters (`pow_lt_of_runs`, `gap_run`; whitespace only). The namespaces opened move from the v4.32 development's
`L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.Exact` and `L1MDE.CertifiedSearch` and from
GapRounds' old namespace to `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch` and `ProveDog.DecisionTheory.L1MDE.GapRounds`, and each selective
`open` names only the definitions among the source's names (`Label`; `CountMap`, `AtDepth`, `total`; `internalSet`,
`leafSet`; `BackStep`, `BackFrom`; `arc`; `Consec`, `Settled`): the theorems the source also opened
(ThresholdPaving's `card_leafSet` and `card_leafSet_le`, Backtrack's `backT_from`) live in proof modules, which this
layer never imports, and no statement names them. `lem_rounds_book` names GapRounds' `Run.stopRound`, now the
GapRounds Defs layer's `sInf` form; its statement text is unchanged.
`round_le_log`, proved by equations on `r`, keeps its statement with a `sorry` body.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.RoundsLemma

open ProveDog.RegularPaving.Labels (Label)
open ProveDog.RegularPaving.CountMap (CountMap AtDepth total)
open ProveDog.RegularPaving.ThresholdPaving (internalSet leafSet)
open ProveDog.DecisionTheory.L1MDE.Exact (BackStep BackFrom)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)
open ProveDog.DecisionTheory.L1MDE.GapRounds (Consec Settled)

/-! ### (a) The code's zoom: the round count in log form, and `k = 3` -/

/-- **Lem-Rounds (a), Counting.** For `k >= 4` and `L₃ >= k`: if round `r + 1` runs (rounds counted from `0`), then
`((k-1)/2)^r < 2(L₃-1)/(k(k-1))`, LemRounds' `rounds` (`k (k-1)^(r+1) < 2^(r+1) (L₃-1)`) divided out. -/
theorem pow_lt_of_runs {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3)
    {r : ℕ} (hr : R.Runs (r + 1)) :
    (((k : ℝ) - 1) / 2) ^ r < 2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  sorry

/-- **Lem-Rounds (a), Counting, the log form.** For `k >= 4` and `L₃ >= k`, every running round `r` (counted from `0`)
has `r <= ⌈log_{(k-1)/2} (2(L₃-1)/(k(k-1)))⌉⁺`: round `0` trivially, round `s + 1` since
`((k-1)/2)^s < 2(L₃-1)/(k(k-1))` (`pow_lt_of_runs`) gives `s < log_{(k-1)/2}(...)`. -/
theorem round_le_log {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) :
    ∀ r : ℕ, R.Runs r →
      (r : ℤ) ≤ max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉ := by
  sorry

/-- **Lem-Rounds (a), the round count** (`numRounds_le_log`). For `k >= 4` and `L₃ >= k` the zoom stops: with `N` the
number of loop rounds (the least round that does not run, `Nat.find` on LemRounds' `stops`; rounds `0, ..., N - 1`
run), the search runs `R = N + 1` rounds with the final one, and `R <= 2 + ⌈log_{(k-1)/2} (2(L₃-1)/(k(k-1)))⌉⁺`. -/
theorem numRounds_le_log {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) :
    ∃ N : ℕ, ¬ R.Runs N ∧ (∀ j < N, R.Runs j) ∧
      ((N + 1 : ℕ) : ℤ) ≤
        2 + max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉ := by
  sorry

/-- **Lem-Rounds (a), `k = 3`: the zoom need not stop.** A run with `k = 3` and `L₃ = 5 >= k` (LemRounds' `runK3`) in
which every round runs (`k3_runs_forever`), each round's size difference equals its step (each backtrack step between
the candidates removes a stored leaf), and every round repeats the first (the same span and step). -/
theorem k3_forever :
    ∃ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run 3 5, (∀ r, R.Runs r) ∧
      ∀ r, R.sd r = R.s r ∧ R.X (r + 1) = R.X r ∧ R.s (r + 1) = R.s r := by
  sorry

/-! ### (b) The gap search: the path `P`, `r*` and the division forms -/

variable {D cap : ℕ} {c : CountMap}

/-- Along the backtrack path from `s*` each state has one split node fewer than the one before, until the root:
the `t`-th state has `|I(s*)| - t` split nodes (each `BackStep` erases one node, at every state backtracked to,
Backtrack's `backT_from`; the root is fixed). -/
theorem path_card_iterate (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    ∀ t : ℕ, (next^[t] (internalSet cap c D)).card = (internalSet cap c D).card - t := by
  sorry

/-- **The path `P` of Lem-Rounds (b)(i): `|P| = |L(s*)|`** (`path_card`). Under (T), with `next` the tie-broken
backtrack step: the root (no split node) is the state `θ_H` at `H = |I(s*)|` and at no earlier state; every state of
`P` is one of `θ_0, ..., θ_H`; these are distinct, so `|P| = H + 1 = |L(s*)|` (`card_leafSet`), and
`|L(s*)| <= 1 + D floor(n'/(cap+1))` (`card_leafSet_le`, Lem-Threshold (i)). -/
theorem path_card (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    next^[(internalSet cap c D).card] (internalSet cap c D) = ∅ ∧
      (∀ t < (internalSet cap c D).card, next^[t] (internalSet cap c D) ≠ ∅) ∧
      (∀ t, ∃ t' ≤ (internalSet cap c D).card,
        next^[t] (internalSet cap c D) = next^[t'] (internalSet cap c D)) ∧
      ((Finset.range ((internalSet cap c D).card + 1)).image
        fun t => next^[t] (internalSet cap c D)).card = (leafSet D cap c).card ∧
      (leafSet D cap c).card = (internalSet cap c D).card + 1 ∧
      (leafSet D cap c).card ≤ 1 + D * (total c / (cap + 1)) := by
  sorry

/-- **Lem-Rounds (b)(iii), the `D`-form strict, for every `D`.** On the path from `s*` (`H = |I(s*)|`), for every `r`
with GapRounds' `hmin`, `(|U| - k)(ε0 - σ) < D + (k - 1)σ`, `D = 0` included: for `D >= 1` this is GapRounds'
`lem_rounds_b_iii_strict_D`; at `D = 0`, `|P| = |L(s*)| <= 1 < k` (`card_leafSet_le`), so `|U| < k` (the book's
"at `D = 0`, `|P| = 1 < k`"). -/
theorem strict_D_all (hc : AtDepth D c) {k : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k (internalSet cap c D).card d ξ ε0 Δbar) (hk : 2 ≤ k)
    (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hAD : arc d 0 (internalSet cap c D).card ≤ D) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ := by
  sorry

/-- For `G >= 0` and `ε0 > σ`: `G <= 2^j 2(ε0 - σ)` exactly when `⌈log₂ (G/(2(ε0 - σ)))⌉ <= j` (at `G = 0` both hold:
Mathlib's `logb 2 0 = 0`). -/
theorem rstar_key {G ε0 σ : ℝ} (hG : 0 ≤ G) (hε : σ < ε0) (j : ℕ) :
    G ≤ 2 ^ j * (2 * (ε0 - σ)) ↔ ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ ≤ (j : ℤ) := by
  sorry

/-- **Lem-Rounds (b)(iii), `r*` as a ceiling** (`rstar_eq_ceil_log`). For `G >= 0` and `ε0 > σ`, `r` is the least
natural number with `G <= 2^r 2(ε0 - σ)` (GapRounds' `hr` and `hmin`) exactly when
`r = ⌈log₂ (G/(2(ε0 - σ)))⌉⁺`; with `G = A/(k-1) + σ` this is the book's `r*`. -/
theorem rstar_eq_ceil_log {G ε0 σ : ℝ} (hG : 0 ≤ G) (hε : σ < ε0) (r : ℕ) :
    (G ≤ 2 ^ r * (2 * (ε0 - σ)) ∧ ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < G) ↔
      (r : ℤ) = max 0 ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ := by
  sorry

/-- From the division-free form to the book's: `2^r g <= G + 2^r 2σ` gives `g <= G 2^{-r} + 2σ`. -/
theorem halves_divForm {g G σ : ℝ} (r : ℕ) (h : 2 ^ r * g ≤ G + 2 ^ r * (2 * σ)) : g ≤ G / 2 ^ r + 2 * σ := by
  sorry

/-- **Lem-Rounds (b)(ii), the chain, in the book's form** (`gap_chain`). If a gap's arc length is `g 0 <= G` and each
bisection gives `g (j + 1) <= g j / 2 + σ`, a gap made by `r` bisections has `g r <= G 2^{-r} + 2σ` (GapRounds'
`iterate_halves`, divided out). -/
theorem gap_chain {g : ℕ → ℝ} {G σ : ℝ} (hσ0 : 0 ≤ σ) (h0 : g 0 ≤ G) (hs : ∀ j, g (j + 1) ≤ g j / 2 + σ) (r : ℕ) :
    g r ≤ G / 2 ^ r + 2 * σ := by
  sorry

/-- **Lem-Rounds (b)(ii) on the run, in the book's form.** After round `r` every gap of `U r` is settled or (still to
be bisected, so made by `r` bisections) has arc length at most `(A/(k-1) + σ) 2^{-r} + 2σ` (GapRounds' `gap_inv`,
divided out). -/
theorem gap_run {k H : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k H d ξ ε0 Δbar)
    (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hξ : 0 ≤ ξ) (r u u' : ℕ) (hc : Consec (S.U r) u u') :
    Settled d ξ ε0 Δbar (S.sc r) u u' ∨ arc d u u' ≤ (arc d 0 H / ((k : ℝ) - 1) + σ) / 2 ^ r + 2 * σ := by
  sorry

/-- The book's division form of a count: `(u - k) e <= X` with `e > 0` gives `u <= k + X / e`. -/
theorem divForm_le {u kk e X : ℝ} (he : 0 < e) (h : (u - kk) * e ≤ X) : u ≤ kk + X / e := by
  sorry

/-- The book's strict division form of a count: `(u - k) e < X` with `e > 0` gives `u < k + X / e`. -/
theorem divForm_lt {u kk e X : ℝ} (he : 0 < e) (h : (u - kk) * e < X) : u < kk + X / e := by
  sorry

/-! ### Lem-Rounds, as written -/

/-- **Lem-Rounds, as written**, claim by claim (nothing re-proved).
(a) The code's zoom (LemRounds' `Run k L3`, rounds counted from `0`), for every `k >= 4` and `L₃ >= k`: the zoom stops,
after `R = N + 1 <= 2 + ⌈log_{(k-1)/2} (2(L₃-1)/(k(k-1)))⌉⁺` rounds, `N` the number of loop rounds
(`numRounds_le_log`); every running round scores at most `2k - 2` candidates (`cands_le`), and so does the final round
(`final_after_loop`). For `k = 3` the zoom need not stop: a run that repeats the same round forever, each backtrack step
between the candidates removing a stored leaf (`k3_forever`).
(b) The gap search, on the backtrack path `P` from `s*` under (T) (Backtrack's `next`; the run's `H` is `|I(s*)|`): with
`k >= 2`, `A = arc(0, H) <= D` (`hAD`), every step at most `σ`, the first round's states nearest to `jA/(k-1)`, each
bisection's state nearest to the gap's midpoint, and scores never lowered (GapRounds' `Run`):
- the path: `θ_H` is the root, first reached at `H = |I(s*)|`, and `|P| = H + 1 = |L(s*)|` (`path_card`);
- (i) a round adds nothing exactly when every gap is settled (`adds_iff`); every round after the first adds a state
  except the last, which adds none, so the search stops after at most `|P| - |U_1| + 1` rounds after the first
  (`stopRound_spec`); `|U| <= |P| = |L(s*)| <= 1 + D floor(n'/(cap+1))` (`card_le`, `path_card`);
- (ii) every first-round gap has arc length at most `A/(k-1) + σ` (`first_gap`); a bisection splits a gap of arc length
  `g` into two of arc length at most `g/2 + σ` (`bisect_halves`); so a gap made by `r` bisections has arc length at most
  `(A/(k-1) + σ) 2^{-r} + 2σ` (`gap_chain` for any chain, `gap_run` on the run);
- (iii) if `ε0 > σ`: `r* = ⌈log₂((A/(k-1) + σ)/(2(ε0 - σ)))⌉⁺` exists (`exists_rstar`, `rstar_eq_ceil_log`), every gap
  after round `r*` is settled (`settled_after`), round `r* + 1` adds nothing and the search stops after at most
  `r* + 1` rounds after the first (`lem_rounds_b_iii`, `lem_rounds_b_iii_stop`), and the set it stops with has
  `|U| <= k + (A + (k-1)σ)/(ε0 - σ)`, strictly when `σ > 0` (`lem_rounds_b_iii_strict`), and
  `|U| < k + (D + (k-1)σ)/(ε0 - σ)` (`strict_D_all`). -/
theorem lem_rounds_book (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    {k : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k (internalSet cap c D).card d ξ ε0 Δbar) (hk : 2 ≤ k)
    (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hξ : 0 ≤ ξ) (hAD : arc d 0 (internalSet cap c D).card ≤ D) :
    -- (a), the zoom, for every `k >= 4` and `L₃ >= k`
    (∀ (k L3 : ℕ), 4 ≤ k → k ≤ L3 → ∀ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3,
      (∃ N : ℕ, ¬ R.Runs N ∧ (∀ j < N, R.Runs j) ∧
        ((N + 1 : ℕ) : ℤ) ≤
          2 + max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉) ∧
      (∀ r, R.Runs r → R.h r ≤ 2 * k - 2) ∧
      (∀ r, R.Runs r → ¬ R.Runs (r + 1) → 2 * R.sd r + 1 ≤ 2 * k - 2)) ∧
    -- (a), `k = 3`: the zoom need not stop
    (∃ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run 3 5, (∀ r, R.Runs r) ∧
      ∀ r, R.sd r = R.s r ∧ R.X (r + 1) = R.X r ∧ R.s (r + 1) = R.s r) ∧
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

end ProveDog.DecisionTheory.L1MDE.RoundsLemma
