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
public import ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds
public import ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Lem-Rounds, as written: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma. Of the three layers (definitions, statements, proofs),
this is the proof layer. The module has no definition, so it has no Defs layer of its own; each theorem below is stated,
with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RoundsLemma`, which this module never imports. It imports the
Statements layer's Defs layers (LemRounds', for `Run` and `Run.Runs`; GapRounds', for `Run`, `Consec`, `Settled` and
`Run.stopRound`; CertifiedSearch's, for `arc`; Exact's, for `BackStep` and `BackFrom`; ThresholdPaving's, for
`internalSet` and `leafSet`; CountMap's and Labels') and its seven Mathlib files; the proof modules of LemRounds
(`Run.rounds`, `Run.stops`, `Run.cands_le`, `Run.final_after_loop`, `k3_runs_forever`), GapRounds (`arc_nonneg`,
`iterate_halves`, `exists_rstar`, `Run.adds_iff`, `Run.card_le`, `Run.stopRound_spec`, `Run.first_gap`,
`Run.bisect_halves`, `Run.gap_inv`, `Run.settled_after`, `Run.lem_rounds_b_iii`, `Run.lem_rounds_b_iii_strict`,
`Run.lem_rounds_b_iii_strict_D`, `Run.lem_rounds_b_iii_stop`), Backtrack (`backT_from`) and ThresholdPaving
(`card_leafSet`, `card_leafSet_le`), for their frozen theorems, cited, never re-proved; and the tactic files
`Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring` and `Mathlib.Tactic.NormNum`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/RoundsLemma.lean` (namespace `ProveDog.DecisionTheory.L1MDE.RoundsLemma`,
unchanged), with `IasCert.L1MDE.LemRounds`, `ProveDog.L1MDE.GapRounds`, `IasCert.L1MDE.Backtrack`,
`IasCert.L1MDE.Exact`, `IasCert.L1MDE.CertifiedSearch`, `IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.CountMap` and
`IasCert.L1MDE.Labels` read as the release's `ProveDog.DecisionTheory.L1MDE.LemRounds`,
`ProveDog.DecisionTheory.L1MDE.GapRounds`, `ProveDog.DecisionTheory.L1MDE.Backtrack`,
`ProveDog.DecisionTheory.L1MDE.Exact`, `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.Labels`. The
fifteen theorems are in the Statements layer's order, with its `open` and `variable` lines. Every hypothesis is the
statement's own. GapRounds' `Run.stopRound` is now its Defs layer's `sInf` form; no proof here unfolds it (it is reached
only through GapRounds' `Run.stopRound_spec` and `Run.lem_rounds_b_iii_stop`, whose statements are unchanged), so no
step changes for it. Where a proof departs from the source's:
- OPEN: the Statements' six selective `open` lines are kept, and two are ADDED (not in the Statements, whose layer
  imports no proof module): `open ProveDog.RegularPaving.ThresholdPaving (card_leafSet card_leafSet_le)` and
  `open ProveDog.DecisionTheory.L1MDE.Backtrack (backT_from)`, so those theorems are cited unqualified as the source's
  own `open` lines named them. GapRounds' `arc_nonneg`, `iterate_halves` and `exists_rstar` are cited by their full
  release names in place of the source's `ProveDog.L1MDE.GapRounds.*`; LemRounds' `runK3` and `k3_runs_forever` by
  `ProveDog.DecisionTheory.L1MDE.LemRounds.*` in place of `IasCert.L1MDE.LemRounds.*`.
- Private helpers, never in Defs, each keeping the source's step as its first alternative:
  - `roundsLemma_lt_of_mul_lt_mul_left_aux` (`pow_lt_of_runs`' last step): `lt_of_mul_lt_mul_left` first, then a
    `by_cases` with `mul_le_mul_of_nonneg_left` and `not_lt`;
  - `roundsLemma_le_max_zero_aux`, `roundsLemma_le_max_right_aux`, `roundsLemma_max_le_aux` (the source's
    `le_max_left`, `le_max_right`, `max_le` on `ℤ`): Mathlib's name first, then core's `Int.le_max_left`,
    `Int.le_max_right`, `Int.max_le`, then `omega`;
  - `roundsLemma_zero_le_max_aux`, `roundsLemma_succ_le_max_aux` (`round_le_log`'s `le_trans (by omega)
    (le_max_left 0 _)` and `le_trans (by omega) (le_max_right 0 _)`): the source's term, the `by omega` given its
    type, first; `omega` on the helpers above second;
  - `roundsLemma_ceil_le_iff_aux`, `roundsLemma_lt_ceil_iff_aux` (the source's `rw [Int.ceil_le, Int.cast_natCast]`
    in `rstar_key` and `rw [Int.lt_ceil, Int.cast_natCast]` in `round_le_log`, ending in `done`): then a direct proof
    from `Int.le_ceil` and `Int.ceil_lt_add_one` with `exact_mod_cast` and `omega` (and, for `<`, from the first
    helper with `not_le`);
  - `roundsLemma_logb_le_iff_aux`, `roundsLemma_lt_logb_iff_aux` (the source's
    `rw [Real.logb_le_iff_le_rpow _ hx, Real.rpow_natCast]` in `rstar_key` and
    `rw [Real.lt_logb_iff_rpow_lt hb1 hB, Real.rpow_natCast]` in `round_le_log`, ending in `done`): then the unfolded
    `logb` (`Real.log_div_log`) with `div_le_iff₀` / `lt_div_iff₀`, `Real.log_pos`, `Real.log_pow` and
    `Real.log_le_log_iff` / `Real.log_lt_log_iff`.
- `pow_lt_of_runs`: `R.rounds (by omega)` gives the argument its type, `show 2 ≤ k`; the source's `e1` step
  `rw [← mul_pow, div_mul_cancel₀ _ _]` names `h2 : (k - 1) / 2 * 2 = k - 1` (`div_mul_cancel₀` first, `ring`
  second) and rewrites with it; `e2`'s `div_mul_cancel₀` stands first in a `first` against `div_eq_iff` and against
  `div_mul_eq_mul_div`, `mul_div_assoc`, `div_self`, `mul_one`; each `rw [pow_succ]; ring` calc step ends in `done`,
  against `ring` alone; the closing `lt_of_mul_lt_mul_left hlt hM.le` is the first helper.
- `round_le_log`: its steps are the source's, the log and ceiling rewrites and the two `le_trans` closings moved
  into the helpers above (`roundsLemma_lt_logb_iff_aux`, `roundsLemma_lt_ceil_iff_aux`,
  `roundsLemma_zero_le_max_aux`, `roundsLemma_succ_le_max_aux`); the zero case keeps the source's term second.
- `numRounds_le_log`: `exact h trivial` (`R.Runs 0` is `True` by definition) stands first in a `first` against
  `True.intro` and against `unfold` of `Run.Runs`; `Nat.find_min hex (by omega) hn` gives the argument its type,
  `show M < Nat.find hex`.
- `path_card_iterate`: the zero case's `simp` (ending in `done`) stands first against a `show` of the unfolded iterate
  with `omega` and against `Function.iterate_zero_apply`; in the successor case the source's split on
  `Finset.eq_empty_or_nonempty`, each `omega` after a `rw` made `all_goals omega`, stands first against a `by_cases`
  on `Finset.Nonempty` that rewrites only hypotheses (the empty state by `Finset.not_nonempty_iff_eq_empty`, then
  `Finset.ext` with `Finset.notMem_empty`; its counts by `Finset.card_eq_zero`).
- `path_card`: `le_rfl` on `ℕ` becomes `Nat.le_refl _`; the `rw [hcard t]` / `rw [he, Finset.card_empty] at h` /
  `rw [hcard t₁, hcard t₂] at e` steps before `omega` become `have`s (`Finset.card_eq_zero.2 he` for the empty
  state) read by `omega`; `by rw [hempty t (by omega), hempty _ le_rfl]` becomes the term
  `(hempty t (by omega)).trans (hempty _ (Nat.le_refl _)).symm`; the closing rewrite ends in `done`, against the same
  three equations chained by `Eq.trans`.
- `strict_D_all`: `zero_mul` on `ℕ` becomes `Nat.zero_mul` (first), the source's `zero_mul` second, `simp` third.
- `rstar_key`: `hG.lt_or_eq` (`LE.le.lt_or_eq`) becomes a split on `lt_trichotomy`, the case `G < 0` absurd by
  `not_le`; the case `G > 0` rewrites with the helpers `roundsLemma_ceil_le_iff_aux` and `roundsLemma_logb_le_iff_aux`
  (which hold the source's rewrite chain) and `div_le_iff₀`; the case `G = 0` keeps the source's rewrite chain first,
  against `subst` with a `simp` for the ceiling.
- `rstar_eq_ceil_log`: the ceiling is generalized to `C`, and the source's `le_trans`, `le_max_left`, `le_max_right`,
  `max_le` and `le_antisymm` on `ℤ` become the `max` helpers above read by `omega`; every `(by omega)` argument is
  given its type.
- `halves_divForm`: the source's steps (`div_mul_cancel₀`, `le_of_mul_le_mul_left`) stand first in a `first` against
  `le_div_iff₀` with `linarith`.
- `lem_rounds_book`: `R.cands_le (by omega)` and `R.final_after_loop (by omega)` give the arguments their types,
  `show 2 ≤ k'` and `show 3 ≤ k'`; `(S.card_le r).trans (le_of_eq hP5.symm)` becomes `Nat.le_trans` with
  `Nat.le_of_eq`; `lt_of_lt_of_le` on `ℕ` becomes `Nat.lt_of_lt_of_le`.
- `k3_forever`, `gap_chain`, `gap_run`, `divForm_le`, `divForm_lt`: the source's proofs, read against the release
  names.
- Names confirmed only by the v4.32 source or the v4.32 Mathlib (each in a `first` whose last alternative names none of
  the source's lemma, or in a helper's fallback): `Real.lt_logb_iff_rpow_lt`, `Real.logb_le_iff_le_rpow`,
  `Real.rpow_natCast`, `Int.ceil_le`, `Int.lt_ceil`, `Int.cast_natCast`, `Int.ceil_zero`, `Int.le_ceil`,
  `Int.ceil_lt_add_one`, `Real.log_div_log`, `Real.log_pos`, `Real.log_pow`, `Real.log_le_log_iff`,
  `Real.log_lt_log_iff`, `lt_of_mul_lt_mul_left`, `le_of_mul_le_mul_left`, `div_mul_cancel₀`, `div_eq_iff`,
  `div_mul_eq_mul_div`, `mul_div_assoc`, `div_self`, `Finset.eq_empty_or_nonempty`, `Finset.not_nonempty_iff_eq_empty`,
  `Finset.notMem_empty`, `Function.iterate_zero_apply`, `Int.le_max_left`, `Int.le_max_right`, `Int.max_le`.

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

open ProveDog.RegularPaving.ThresholdPaving (card_leafSet card_leafSet_le)
open ProveDog.DecisionTheory.L1MDE.Backtrack (backT_from)

/-! ### Helpers (private to this proof module) -/

/-- A positive common left factor cancels from `<` (the source's `lt_of_mul_lt_mul_left`). -/
private theorem roundsLemma_lt_of_mul_lt_mul_left_aux {a b c : ℝ} (h : a * b < a * c) (ha : 0 < a) : b < c := by
  first
  | exact lt_of_mul_lt_mul_left h ha.le
  | (by_cases hbc : b < c
     · exact hbc
     · exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_left (not_lt.1 hbc) ha.le)))

/-- `0 ≤ max 0 C` on `ℤ` (the source's `le_max_left`). -/
private theorem roundsLemma_le_max_zero_aux (C : ℤ) : 0 ≤ max 0 C := by
  first
  | exact le_max_left 0 C
  | exact Int.le_max_left 0 C
  | omega

/-- `C ≤ max 0 C` on `ℤ` (the source's `le_max_right`). -/
private theorem roundsLemma_le_max_right_aux (C : ℤ) : C ≤ max 0 C := by
  first
  | exact le_max_right 0 C
  | exact Int.le_max_right 0 C
  | omega

/-- `max 0 C ≤ z` from `0 ≤ z` and `C ≤ z` on `ℤ` (the source's `max_le`). -/
private theorem roundsLemma_max_le_aux {C z : ℤ} (h0 : 0 ≤ z) (hC : C ≤ z) : max 0 C ≤ z := by
  first
  | exact max_le h0 hC
  | exact Int.max_le.2 ⟨h0, hC⟩
  | omega

/-- Round `0` is within `max 0 C` (the source's `le_trans (by omega) (le_max_left 0 _)`). -/
private theorem roundsLemma_zero_le_max_aux (C : ℤ) : ((0 : ℕ) : ℤ) ≤ max 0 C := by
  first
  | exact le_trans (show ((0 : ℕ) : ℤ) ≤ 0 by omega) (le_max_left 0 C)
  | (have hm := roundsLemma_le_max_zero_aux C
     omega)

/-- Round `s + 1` is within `max 0 C` when `s < C` (the source's `le_trans (by omega) (le_max_right 0 _)`). -/
private theorem roundsLemma_succ_le_max_aux {s : ℕ} {C : ℤ} (h : (s : ℤ) < C) : ((s + 1 : ℕ) : ℤ) ≤ max 0 C := by
  first
  | exact le_trans (show ((s + 1 : ℕ) : ℤ) ≤ C by omega) (le_max_right 0 C)
  | (have hm := roundsLemma_le_max_right_aux C
     omega)

/-- `⌈x⌉ ≤ j` exactly when `x ≤ j` (the source's `rw [Int.ceil_le, Int.cast_natCast]`). -/
private theorem roundsLemma_ceil_le_iff_aux (x : ℝ) (j : ℕ) : ⌈x⌉ ≤ (j : ℤ) ↔ x ≤ (j : ℝ) := by
  first
  | (rw [Int.ceil_le, Int.cast_natCast]
     done)
  | exact ⟨fun h => le_trans (Int.le_ceil x) (by exact_mod_cast h),
      fun h => by
        have h1 : ((⌈x⌉ : ℤ) : ℝ) < (j : ℝ) + 1 := lt_of_lt_of_le (Int.ceil_lt_add_one x) (by linarith)
        have h2 : ⌈x⌉ < (j : ℤ) + 1 := by exact_mod_cast h1
        omega⟩

/-- `s < ⌈x⌉` exactly when `s < x` (the source's `rw [Int.lt_ceil, Int.cast_natCast]`). -/
private theorem roundsLemma_lt_ceil_iff_aux (x : ℝ) (s : ℕ) : (s : ℤ) < ⌈x⌉ ↔ (s : ℝ) < x := by
  first
  | (rw [Int.lt_ceil, Int.cast_natCast]
     done)
  | exact ⟨fun h => not_le.1 fun h' => absurd ((roundsLemma_ceil_le_iff_aux x s).2 h') (by omega),
      fun h => by
        have h' : ¬ ⌈x⌉ ≤ (s : ℤ) := fun h'' => absurd ((roundsLemma_ceil_le_iff_aux x s).1 h'') (not_le.2 h)
        omega⟩

/-- For `x > 0`: `log₂ x ≤ j` exactly when `x ≤ 2^j` (the source's
`rw [Real.logb_le_iff_le_rpow _ hx, Real.rpow_natCast]`). -/
private theorem roundsLemma_logb_le_iff_aux {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.logb 2 x ≤ (j : ℝ) ↔ x ≤ 2 ^ j := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  first
  | (rw [Real.logb_le_iff_le_rpow h12 hx, Real.rpow_natCast]
     done)
  | (rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos h12), ← Real.log_pow]
     exact Real.log_le_log_iff hx (pow_pos two_pos j))

/-- For `b > 1` and `y > 0`: `s < log_b y` exactly when `b^s < y` (the source's
`rw [Real.lt_logb_iff_rpow_lt hb hy, Real.rpow_natCast]`). -/
private theorem roundsLemma_lt_logb_iff_aux {b y : ℝ} (hb : 1 < b) (hy : 0 < y) (s : ℕ) :
    (s : ℝ) < Real.logb b y ↔ b ^ s < y := by
  first
  | (rw [Real.lt_logb_iff_rpow_lt hb hy, Real.rpow_natCast]
     done)
  | (rw [← Real.log_div_log, lt_div_iff₀ (Real.log_pos hb), ← Real.log_pow]
     exact Real.log_lt_log_iff (pow_pos (by linarith) s) hy)

/-! ### (a) The code's zoom: the round count in log form, and `k = 3` -/

/-- **Lem-Rounds (a), Counting.** For `k >= 4` and `L₃ >= k`: if round `r + 1` runs (rounds counted from `0`), then
`((k-1)/2)^r < 2(L₃-1)/(k(k-1))`, LemRounds' `rounds` (`k (k-1)^(r+1) < 2^(r+1) (L₃-1)`) divided out. -/
theorem pow_lt_of_runs {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3)
    {r : ℕ} (hr : R.Runs (r + 1)) :
    (((k : ℝ) - 1) / 2) ^ r < 2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have h := R.rounds (show 2 ≤ k by omega) r hr
  have h' : (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (r + 1) < 2 ^ (r + 1) * ((L3 - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have e : k - 1 + 1 = k := by omega
    have e' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast e
    linarith
  have hc2 : ((L3 - 1 : ℕ) : ℝ) = (L3 : ℝ) - 1 := by
    have e : L3 - 1 + 1 = L3 := by omega
    have e' : ((L3 - 1 : ℕ) : ℝ) + 1 = (L3 : ℝ) := by exact_mod_cast e
    linarith
  rw [hc1, hc2] at h'
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hM : (0 : ℝ) < 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) := mul_pos (pow_pos two_pos r) hK
  have h2 : ((k : ℝ) - 1) / 2 * 2 = (k : ℝ) - 1 := by
    first
    | exact div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)
    | ring
  have e1 : (((k : ℝ) - 1) / 2) ^ r * 2 ^ r = ((k : ℝ) - 1) ^ r := by
    rw [← mul_pow, h2]
  have e2 : 2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) * ((k : ℝ) - 1)) = 2 * ((L3 : ℝ) - 1) := by
    first
    | exact div_mul_cancel₀ _ hK.ne'
    | exact ((div_eq_iff hK.ne').1 rfl).symm
    | rw [div_mul_eq_mul_div, mul_div_assoc, div_self hK.ne', mul_one]
  have hlhs : 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (((k : ℝ) - 1) / 2) ^ r = (k : ℝ) * ((k : ℝ) - 1) ^ (r + 1) := by
    calc 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (((k : ℝ) - 1) / 2) ^ r
        = ((((k : ℝ) - 1) / 2) ^ r * 2 ^ r) * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
      _ = ((k : ℝ) - 1) ^ r * ((k : ℝ) * ((k : ℝ) - 1)) := by rw [e1]
      _ = (k : ℝ) * ((k : ℝ) - 1) ^ (r + 1) := by
        first
        | (rw [pow_succ]
           ring
           done)
        | (ring
           done)
  have hrhs : 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))) =
      2 ^ (r + 1) * ((L3 : ℝ) - 1) := by
    calc 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))
        = 2 ^ r * (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) * ((k : ℝ) - 1))) := by ring
      _ = 2 ^ r * (2 * ((L3 : ℝ) - 1)) := by rw [e2]
      _ = 2 ^ (r + 1) * ((L3 : ℝ) - 1) := by
        first
        | (rw [pow_succ]
           ring
           done)
        | (ring
           done)
  have hlt : 2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (((k : ℝ) - 1) / 2) ^ r <
      2 ^ r * ((k : ℝ) * ((k : ℝ) - 1)) * (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))) := by
    rw [hlhs, hrhs]
    exact h'
  exact roundsLemma_lt_of_mul_lt_mul_left_aux hlt hM

/-- **Lem-Rounds (a), Counting, the log form.** For `k >= 4` and `L₃ >= k`, every running round `r` (counted from `0`)
has `r <= ⌈log_{(k-1)/2} (2(L₃-1)/(k(k-1)))⌉⁺`: round `0` trivially, round `s + 1` since
`((k-1)/2)^s < 2(L₃-1)/(k(k-1))` (`pow_lt_of_runs`) gives `s < log_{(k-1)/2}(...)`. -/
theorem round_le_log {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) :
    ∀ r : ℕ, R.Runs r →
      (r : ℤ) ≤ max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉
  | 0, _ => by
      first
      | exact roundsLemma_zero_le_max_aux _
      | exact le_trans (by omega) (le_max_left 0 _)
  | s + 1, hr => by
      have hb := pow_lt_of_runs R hk hL hr
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hL4 : (k : ℝ) ≤ L3 := by exact_mod_cast hL
      have hb1 : (1 : ℝ) < ((k : ℝ) - 1) / 2 := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hK : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      have hB : (0 : ℝ) < 2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)) := div_pos (by linarith) hK
      have hlog := (roundsLemma_lt_logb_iff_aux hb1 hB s).2 hb
      have hz := (roundsLemma_lt_ceil_iff_aux _ s).2 hlog
      exact roundsLemma_succ_le_max_aux hz

/-- **Lem-Rounds (a), the round count** (`numRounds_le_log`). For `k >= 4` and `L₃ >= k` the zoom stops: with `N` the
number of loop rounds (the least round that does not run, `Nat.find` on LemRounds' `stops`; rounds `0, ..., N - 1`
run), the search runs `R = N + 1` rounds with the final one, and `R <= 2 + ⌈log_{(k-1)/2} (2(L₃-1)/(k(k-1)))⌉⁺`. -/
theorem numRounds_le_log {k L3 : ℕ} (R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run k L3) (hk : 4 ≤ k) (hL : k ≤ L3) :
    ∃ N : ℕ, ¬ R.Runs N ∧ (∀ j < N, R.Runs j) ∧
      ((N + 1 : ℕ) : ℤ) ≤
        2 + max 0 ⌈Real.logb (((k : ℝ) - 1) / 2) (2 * ((L3 : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1)))⌉ := by
  classical
  have hex : ∃ N, ¬ R.Runs N := ⟨L3 / 2, R.stops hk hL⟩
  refine ⟨Nat.find hex, Nat.find_spec hex,
    fun j hj => Classical.byContradiction fun hn => Nat.find_min hex hj hn, ?_⟩
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    have h := Nat.find_spec hex
    rw [h0] at h
    first
    | exact h trivial
    | exact h True.intro
    | (unfold ProveDog.DecisionTheory.L1MDE.LemRounds.Run.Runs at h
       exact h trivial)
  obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hlast : R.Runs M :=
    Classical.byContradiction fun hn => Nat.find_min hex (show M < Nat.find hex by omega) hn
  have hle := round_le_log R hk hL M hlast
  omega

/-- **Lem-Rounds (a), `k = 3`: the zoom need not stop.** A run with `k = 3` and `L₃ = 5 >= k` (LemRounds' `runK3`) in
which every round runs (`k3_runs_forever`), each round's size difference equals its step (each backtrack step between
the candidates removes a stored leaf), and every round repeats the first (the same span and step). -/
theorem k3_forever :
    ∃ R : ProveDog.DecisionTheory.L1MDE.LemRounds.Run 3 5, (∀ r, R.Runs r) ∧
      ∀ r, R.sd r = R.s r ∧ R.X (r + 1) = R.X r ∧ R.s (r + 1) = R.s r :=
  ⟨ProveDog.DecisionTheory.L1MDE.LemRounds.runK3, ProveDog.DecisionTheory.L1MDE.LemRounds.k3_runs_forever,
    fun _ => ⟨rfl, rfl, rfl⟩⟩

/-! ### (b) The gap search: the path `P`, `r*` and the division forms -/

variable {D cap : ℕ} {c : CountMap}

/-- Along the backtrack path from `s*` each state has one split node fewer than the one before, until the root:
the `t`-th state has `|I(s*)| - t` split nodes (each `BackStep` erases one node, at every state backtracked to,
Backtrack's `backT_from`; the root is fixed). -/
theorem path_card_iterate (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅) :
    ∀ t : ℕ, (next^[t] (internalSet cap c D)).card = (internalSet cap c D).card - t := by
  intro t
  induction t with
  | zero =>
    first
    | (simp
       done)
    | (show (internalSet cap c D).card = (internalSet cap c D).card - 0
       omega)
    | (rw [Function.iterate_zero_apply]
       all_goals omega)
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    first
    | (rcases (next^[t] (internalSet cap c D)).eq_empty_or_nonempty with h0 | hne
       · rw [h0, hroot, Finset.card_empty]
         rw [h0, Finset.card_empty] at ih
         all_goals omega
       · obtain ⟨u, hu, -, he⟩ := hnext _ (backT_from next hnext hroot t) hne
         rw [he, Finset.card_erase_of_mem hu.1, ih]
         all_goals omega)
    | (by_cases hne : (next^[t] (internalSet cap c D)).Nonempty
       · obtain ⟨u, hu, -, he⟩ := hnext _ (backT_from next hnext hroot t) hne
         have h1 := Finset.card_erase_of_mem hu.1
         rw [← he] at h1
         omega
       · have h0 : next^[t] (internalSet cap c D) = ∅ := by
           first
           | exact Finset.not_nonempty_iff_eq_empty.1 hne
           | exact Finset.ext fun x => ⟨fun hx => (hne ⟨x, hx⟩).elim, fun hx => absurd hx (Finset.notMem_empty x)⟩
         have hc0 : (next^[t] (internalSet cap c D)).card = 0 := Finset.card_eq_zero.2 h0
         have hc1 : (next (next^[t] (internalSet cap c D))).card = 0 := by
           apply Finset.card_eq_zero.2
           rw [h0]
           exact hroot
         omega)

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
  have hcard := path_card_iterate next hnext hroot
  have hempty : ∀ t, (internalSet cap c D).card ≤ t → next^[t] (internalSet cap c D) = ∅ := by
    intro t ht
    apply Finset.card_eq_zero.1
    have h := hcard t
    omega
  refine ⟨hempty _ (Nat.le_refl _), fun t ht he => ?_, fun t => ?_, ?_, card_leafSet hc, card_leafSet_le hc⟩
  · have h := hcard t
    have h0 : (next^[t] (internalSet cap c D)).card = 0 := Finset.card_eq_zero.2 he
    omega
  · by_cases ht : t ≤ (internalSet cap c D).card
    · exact ⟨t, ht, rfl⟩
    · exact ⟨(internalSet cap c D).card, Nat.le_refl _,
        (hempty t (show (internalSet cap c D).card ≤ t by omega)).trans (hempty _ (Nat.le_refl _)).symm⟩
  · have hinj : Set.InjOn (fun t => next^[t] (internalSet cap c D))
        ((Finset.range ((internalSet cap c D).card + 1) : Finset ℕ) : Set ℕ) := by
      intro t₁ h₁ t₂ h₂ he
      have h1 := Finset.mem_range.1 (Finset.mem_coe.1 h₁)
      have h2 := Finset.mem_range.1 (Finset.mem_coe.1 h₂)
      have e : (next^[t₁] (internalSet cap c D)).card = (next^[t₂] (internalSet cap c D)).card :=
        congrArg Finset.card he
      have e1 := hcard t₁
      have e2 := hcard t₂
      omega
    first
    | (rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_leafSet (cap := cap) hc]
       done)
    | exact (Finset.card_image_of_injOn hinj).trans
        ((Finset.card_range _).trans (card_leafSet (cap := cap) hc).symm)

/-- **Lem-Rounds (b)(iii), the `D`-form strict, for every `D`.** On the path from `s*` (`H = |I(s*)|`), for every `r`
with GapRounds' `hmin`, `(|U| - k)(ε0 - σ) < D + (k - 1)σ`, `D = 0` included: for `D >= 1` this is GapRounds'
`lem_rounds_b_iii_strict_D`; at `D = 0`, `|P| = |L(s*)| <= 1 < k` (`card_leafSet_le`), so `|U| < k` (the book's
"at `D = 0`, `|P| = 1 < k`"). -/
theorem strict_D_all (hc : AtDepth D c) {k : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k (internalSet cap c D).card d ξ ε0 Δbar) (hk : 2 ≤ k)
    (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hAD : arc d 0 (internalSet cap c D).card ≤ D) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have h1 : (leafSet D cap c).card ≤ 1 + D * (total c / (cap + 1)) := card_leafSet_le hc
    have h2 : (leafSet D cap c).card = (internalSet cap c D).card + 1 := card_leafSet hc
    have hz : D * (total c / (cap + 1)) = 0 := by
      first
      | rw [hD0, Nat.zero_mul]
      | rw [hD0, zero_mul]
      | simp [hD0]
    rw [hz] at h1
    have hU : (S.U r).card ≤ (internalSet cap c D).card + 1 := S.card_le r
    have hU1 : ((S.U r).card : ℝ) ≤ 1 := by exact_mod_cast (show (S.U r).card ≤ 1 by omega)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
    have hpos : (0 : ℝ) < ε0 - σ := by linarith
    have h3 : (((S.U r).card : ℝ) - k) * (ε0 - σ) ≤ (-1) * (ε0 - σ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have h4 : 0 ≤ ((k : ℝ) - 1) * σ := mul_nonneg (by linarith) hσ0
    have h5 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  · exact S.lem_rounds_b_iii_strict_D hk hd hσ hAD hDpos hε hmin

/-- For `G >= 0` and `ε0 > σ`: `G <= 2^j 2(ε0 - σ)` exactly when `⌈log₂ (G/(2(ε0 - σ)))⌉ <= j` (at `G = 0` both hold:
Mathlib's `logb 2 0 = 0`). -/
theorem rstar_key {G ε0 σ : ℝ} (hG : 0 ≤ G) (hε : σ < ε0) (j : ℕ) :
    G ≤ 2 ^ j * (2 * (ε0 - σ)) ↔ ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ ≤ (j : ℤ) := by
  have hc : (0 : ℝ) < 2 * (ε0 - σ) := by linarith
  rcases lt_trichotomy (0 : ℝ) G with hGpos | hG0 | hGneg
  · have hx : 0 < G / (2 * (ε0 - σ)) := div_pos hGpos hc
    rw [roundsLemma_ceil_le_iff_aux, roundsLemma_logb_le_iff_aux hx, div_le_iff₀ hc]
  · first
    | (rw [← hG0, zero_div, Real.logb_zero, Int.ceil_zero]
       constructor
       · intro _
         omega
       · intro _
         exact (mul_pos (pow_pos two_pos j) hc).le)
    | (subst hG0
       have hz : ⌈Real.logb 2 (0 / (2 * (ε0 - σ)))⌉ = 0 := by simp
       rw [hz]
       exact ⟨fun _ => by omega, fun _ => (mul_pos (pow_pos two_pos j) hc).le⟩)
  · exact absurd hG (not_le.2 hGneg)

/-- **Lem-Rounds (b)(iii), `r*` as a ceiling** (`rstar_eq_ceil_log`). For `G >= 0` and `ε0 > σ`, `r` is the least
natural number with `G <= 2^r 2(ε0 - σ)` (GapRounds' `hr` and `hmin`) exactly when
`r = ⌈log₂ (G/(2(ε0 - σ)))⌉⁺`; with `G = A/(k-1) + σ` this is the book's `r*`. -/
theorem rstar_eq_ceil_log {G ε0 σ : ℝ} (hG : 0 ≤ G) (hε : σ < ε0) (r : ℕ) :
    (G ≤ 2 ^ r * (2 * (ε0 - σ)) ∧ ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < G) ↔
      (r : ℤ) = max 0 ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ := by
  have key : ∀ j : ℕ, G ≤ 2 ^ j * (2 * (ε0 - σ)) ↔ ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ ≤ (j : ℤ) :=
    fun j => rstar_key hG hε j
  generalize ⌈Real.logb 2 (G / (2 * (ε0 - σ)))⌉ = C at key ⊢
  have hM0 : 0 ≤ max 0 C := roundsLemma_le_max_zero_aux C
  have hMC : C ≤ max 0 C := roundsLemma_le_max_right_aux C
  constructor
  · rintro ⟨hr, hmin⟩
    have h1 : C ≤ (r : ℤ) := (key r).1 hr
    have hM : max 0 C ≤ (r : ℤ) := roundsLemma_max_le_aux (show (0 : ℤ) ≤ (r : ℤ) by omega) h1
    have h2 : (r : ℤ) ≤ max 0 C := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · omega
      · have h3 : ¬ (C ≤ ((r - 1 : ℕ) : ℤ)) := fun h =>
          absurd ((key (r - 1)).2 h) (not_le.2 (hmin (r - 1) (show r - 1 < r by omega)))
        omega
    omega
  · intro h
    refine ⟨(key r).2 (show C ≤ (r : ℤ) by omega), fun j hj => ?_⟩
    refine not_le.1 fun hle => ?_
    have hz : C ≤ (j : ℤ) := (key j).1 hle
    have hm : max 0 C ≤ (j : ℤ) := roundsLemma_max_le_aux (show (0 : ℤ) ≤ (j : ℤ) by omega) hz
    omega

/-- From the division-free form to the book's: `2^r g <= G + 2^r 2σ` gives `g <= G 2^{-r} + 2σ`. -/
theorem halves_divForm {g G σ : ℝ} (r : ℕ) (h : 2 ^ r * g ≤ G + 2 ^ r * (2 * σ)) : g ≤ G / 2 ^ r + 2 * σ := by
  have hp : (0 : ℝ) < 2 ^ r := pow_pos two_pos r
  first
  | (have e : 2 ^ r * (G / 2 ^ r + 2 * σ) = G + 2 ^ r * (2 * σ) := by
       rw [mul_add, mul_comm (2 ^ r : ℝ) (G / 2 ^ r), div_mul_cancel₀ G hp.ne']
     exact le_of_mul_le_mul_left (by rw [e]; exact h) hp)
  | (have h' : g - 2 * σ ≤ G / 2 ^ r := by
       rw [le_div_iff₀ hp]
       linarith
     linarith)

/-- **Lem-Rounds (b)(ii), the chain, in the book's form** (`gap_chain`). If a gap's arc length is `g 0 <= G` and each
bisection gives `g (j + 1) <= g j / 2 + σ`, a gap made by `r` bisections has `g r <= G 2^{-r} + 2σ` (GapRounds'
`iterate_halves`, divided out). -/
theorem gap_chain {g : ℕ → ℝ} {G σ : ℝ} (hσ0 : 0 ≤ σ) (h0 : g 0 ≤ G) (hs : ∀ j, g (j + 1) ≤ g j / 2 + σ) (r : ℕ) :
    g r ≤ G / 2 ^ r + 2 * σ :=
  halves_divForm r (ProveDog.DecisionTheory.L1MDE.GapRounds.iterate_halves hσ0 h0 hs r)

/-- **Lem-Rounds (b)(ii) on the run, in the book's form.** After round `r` every gap of `U r` is settled or (still to
be bisected, so made by `r` bisections) has arc length at most `(A/(k-1) + σ) 2^{-r} + 2σ` (GapRounds' `gap_inv`,
divided out). -/
theorem gap_run {k H : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}
    (S : ProveDog.DecisionTheory.L1MDE.GapRounds.Run k H d ξ ε0 Δbar)
    (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hξ : 0 ≤ ξ) (r u u' : ℕ) (hc : Consec (S.U r) u u') :
    Settled d ξ ε0 Δbar (S.sc r) u u' ∨ arc d u u' ≤ (arc d 0 H / ((k : ℝ) - 1) + σ) / 2 ^ r + 2 * σ := by
  rcases S.gap_inv hk hd hσ hξ r u u' hc with h | h
  · exact Or.inl h
  · exact Or.inr (halves_divForm r h)

/-- The book's division form of a count: `(u - k) e <= X` with `e > 0` gives `u <= k + X / e`. -/
theorem divForm_le {u kk e X : ℝ} (he : 0 < e) (h : (u - kk) * e ≤ X) : u ≤ kk + X / e := by
  have h' : u - kk ≤ X / e := (le_div_iff₀ he).2 h
  linarith

/-- The book's strict division form of a count: `(u - k) e < X` with `e > 0` gives `u < k + X / e`. -/
theorem divForm_lt {u kk e X : ℝ} (he : 0 < e) (h : (u - kk) * e < X) : u < kk + X / e := by
  have h' : u - kk < X / e := (lt_div_iff₀ he).2 h
  linarith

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
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := path_card hc next hnext hroot
  obtain ⟨hs1, hs2, hs3⟩ := S.stopRound_spec
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  have hG : 0 ≤ arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ :=
    add_nonneg (div_nonneg (ProveDog.DecisionTheory.L1MDE.GapRounds.arc_nonneg hd 0 _) hk1.le) hσ0
  refine ⟨fun k' L3 hk' hL R => ⟨numRounds_le_log R hk' hL,
      fun r hr => R.cands_le (show 2 ≤ k' by omega) hL r hr,
      fun r hr hs => R.final_after_loop (show 3 ≤ k' by omega) hr hs⟩, k3_forever, ⟨hP1, hP2, hP3, hP4⟩,
    ⟨fun r => S.adds_iff r, hs1, hs2, by omega, fun r => Nat.le_trans (S.card_le r) (Nat.le_of_eq hP5.symm), hP5,
      hP6⟩,
    ⟨fun u u' hu => S.first_gap hk hd hσ hu, fun r u u' hu hns => S.bisect_halves hd hσ hu hns,
      fun g h0 hs r => gap_chain hσ0 h0 hs r, fun r u u' hu => gap_run S hk hd hσ hξ r u u' hu⟩,
    fun hε => ⟨?_, fun r hr => ?_⟩⟩
  · obtain ⟨r, hr1, hr2⟩ := ProveDog.DecisionTheory.L1MDE.GapRounds.exists_rstar
      (arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ) hε
    exact ⟨r, (rstar_eq_ceil_log hG hε r).1 ⟨hr1, hr2⟩⟩
  · obtain ⟨hr1, hr2⟩ := (rstar_eq_ceil_log hG hε r).2 hr
    have hst := S.lem_rounds_b_iii_stop hk hd hσ hξ hAD hε hr1 hr2
    have hb3 := S.lem_rounds_b_iii hk hd hσ hξ hAD hε hr1 hr2
    have hmin' : ∀ j < S.stopRound,
        2 ^ j * (2 * (ε0 - σ)) < arc d 0 (internalSet cap c D).card / ((k : ℝ) - 1) + σ :=
      fun j hj => hr2 j (Nat.lt_of_lt_of_le hj hst.1)
    have hpos : (0 : ℝ) < ε0 - σ := by linarith
    exact ⟨S.settled_after hk hd hσ hξ hr1, hb3.1, hst.1, divForm_le hpos hst.2.2.2.1,
      fun hσpos => divForm_lt hpos (S.lem_rounds_b_iii_strict hk hd hσpos hε hmin'),
      divForm_lt hpos (strict_D_all hc S hk hd hσ hAD hε hmin')⟩

end ProveDog.DecisionTheory.L1MDE.RoundsLemma

#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.pow_lt_of_runs
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.round_le_log
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.numRounds_le_log
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.k3_forever
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.path_card_iterate
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.path_card
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.strict_D_all
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.rstar_key
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.rstar_eq_ceil_log
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.halves_divForm
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.gap_chain
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.gap_run
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.divForm_le
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.divForm_lt
#print axioms ProveDog.DecisionTheory.L1MDE.RoundsLemma.lem_rounds_book
