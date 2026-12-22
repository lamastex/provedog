/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat

/-!
# Lem-Rounds (b), the rounds of the gap search: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, for
`Consec`, `Settled`, `lend`, `Run` and `Run.stopRound`, and CertifiedSearch's, for `arc`) and Mathlib, never a proof
module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's, less the tactic files, so that each statement elaborates with the same instances on
both sides.

Split from ProveDog's v4.32 development module `L1MDE.GapRounds`, after the proofs. The names move from the namespace
`ProveDog.L1MDE.GapRounds` to `ProveDog.DecisionTheory.L1MDE.GapRounds`. `arc` (CertifiedSearch's) now sits in the
namespace `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`, which this file opens where the source opened
CertifiedSearch's old namespace; the statements are otherwise unchanged. `exists_stop` stays here (it is a theorem, so
it does not move to the Defs layer); `Run.stopRound`, which the statements of `stopRound_le`, `stopRound_spec` and
`lem_rounds_b_iii_stop` name, is now the Defs layer's `sInf` form, and those three statements keep their text.
Structural recursions (`iterate_halves`, `Run.le_H`, `Run.grow`, `Run.gap_inv`, `Run.card_le_pow`) keep their
statements with a `sorry` body.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.GapRounds

open ProveDog.DecisionTheory.L1MDE.CertifiedSearch

/-- One step: `arc(0, t + 1) = arc(0, t) + d t`. -/
theorem arc_succ (d : ℕ → ℝ) (t : ℕ) : arc d 0 (t + 1) = arc d 0 t + d t := by
  sorry

variable {k H : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}

/-! ### Arc positions, gaps and the settling test -/

theorem arc_nonneg (hd : ∀ i, 0 ≤ d i) (s t : ℕ) : 0 ≤ arc d s t := by
  sorry

/-- Arc positions increase along the path. -/
theorem arc_mono (hd : ∀ i, 0 ≤ d i) {s t : ℕ} (h : s ≤ t) : arc d 0 s ≤ arc d 0 t := by
  sorry

/-- Between two states whose arc positions bracket `p`, some state is within `σ / 2` of `p`. -/
theorem bracket {p : ℝ} (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {a b : ℕ} (hab : a ≤ b)
    (h1 : arc d 0 a ≤ p) (h2 : p ≤ arc d 0 b) : ∃ i, a ≤ i ∧ i ≤ b ∧ |arc d 0 i - p| ≤ σ / 2 := by
  sorry

/-- An unsettled gap holds a state. -/
theorem unsettled_lt {sc : ℕ → ℝ} {u u' : ℕ} (h : ¬ Settled d ξ ε0 Δbar sc u u') (hlt : u < u') :
    u + 1 < u' := by
  sorry

/-- A settled gap stays settled when the scores of its ends do not decrease (`ξ >= 0`). -/
theorem settled_mono {sc sc' : ℕ → ℝ} {u u' : ℕ} (hξ : 0 ≤ ξ) (h1 : sc u ≤ sc' u) (h2 : sc u' ≤ sc' u')
    (h : Settled d ξ ε0 Δbar sc u u') : Settled d ξ ε0 Δbar sc' u u' := by
  sorry

/-- A gap of arc length at most `2 ε0` is settled. -/
theorem settled_of_small {sc : ℕ → ℝ} {u u' : ℕ} (h : arc d u u' ≤ 2 * ε0) : Settled d ξ ε0 Δbar sc u u' := by
  sorry

/-- **Prop-SearchCost, settling through `ξ` alone.** With scores at most 1 and `Δbar >= 0`, a gap settled through `ξ`
alone, `arc / 2 <= ξ low`, has `(1 + ξ) arc <= 4 ξ`: arc length at most `4 ξ / (1 + ξ)`. -/
theorem xi_settle {sc : ℕ → ℝ} {u u' : ℕ} (hξ : 0 ≤ ξ) (hΔ : 0 ≤ Δbar) (h1 : sc u ≤ 1) (h2 : sc u' ≤ 1)
    (h : arc d u u' / 2 ≤ ξ * (sc u + sc u' - 2 * Δbar - arc d u u' / 2)) : (1 + ξ) * arc d u u' ≤ 4 * ξ := by
  sorry

/-- **Lem-Rounds (b)(ii), the iteration.** If `g 0 <= G` and each bisection gives `g (j + 1) <= g j / 2 + σ`, then
`2^r g r <= G + 2^r 2σ`: a gap made by `r` bisections has arc length at most `G 2^{-r} + 2σ`. -/
theorem iterate_halves {g : ℕ → ℝ} {G : ℝ} (hσ0 : 0 ≤ σ) (h0 : g 0 ≤ G) (hs : ∀ j, g (j + 1) ≤ g j / 2 + σ) :
    ∀ r, 2 ^ r * g r ≤ G + 2 ^ r * (2 * σ) := by
  sorry

/-- The right end of a gap is determined by its left end. -/
theorem consec_right {U : Finset ℕ} {u u₁ u₂ : ℕ} (h₁ : Consec U u u₁) (h₂ : Consec U u u₂) : u₁ = u₂ := by
  sorry

theorem lend_eq {U : Finset ℕ} {u u' t : ℕ} (hc : Consec U u u') (h1 : u < t) (h2 : t < u') : lend U t = u := by
  sorry

/-! ### Lem-Rounds (b)(i): every round but the last adds a state -/

namespace Run

/-- The scored sets grow. -/
theorem mono (S : Run k H d ξ ε0 Δbar) (r : ℕ) : S.U r ⊆ S.U (r + 1) := by
  sorry

/-- Every scored state is a state of the path. -/
theorem le_H (S : Run k H d ξ ε0 Δbar) : ∀ r, ∀ t ∈ S.U r, t ≤ H := by
  sorry

/-- **Lem-Rounds (b)(i); Prop-SearchCost.** Every round has at most `|P| = H + 1` scored states. -/
theorem card_le (S : Run k H d ξ ε0 Δbar) (r : ℕ) : (S.U r).card ≤ H + 1 := by
  sorry

/-- **Lem-Rounds (b)(i).** Round `r + 1` adds no state exactly when every gap of `U r` is settled; otherwise it adds
one: an unsettled gap holds a state, and its bisection state is new. -/
theorem adds_iff (S : Run k H d ξ ε0 Δbar) (r : ℕ) :
    S.U (r + 1) = S.U r ↔ ∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' := by
  sorry

theorem grow (S : Run k H d ξ ε0 Δbar) :
    ∀ n, (∀ r < n, S.U (r + 1) ≠ S.U r) → (S.U 0).card + n ≤ (S.U n).card := by
  sorry

/-- **Lem-Rounds (b)(i).** The search stops after at most `|P| - |U_1| + 1` rounds after the first: some round `r + 1`
with `r <= |P| - |U_1|` adds nothing. -/
theorem stops (S : Run k H d ξ ε0 Δbar) : ∃ r, r ≤ H + 1 - (S.U 0).card ∧ S.U (r + 1) = S.U r := by
  sorry

/-- Some round after the first adds nothing (`stops` without its bound). -/
theorem exists_stop (S : Run k H d ξ ε0 Δbar) : ∃ r, S.U (r + 1) = S.U r := by
  sorry

/-- The search has stopped by any round that adds nothing. -/
theorem stopRound_le (S : Run k H d ξ ε0 Δbar) {r : ℕ} (h : S.U (r + 1) = S.U r) : S.stopRound ≤ r := by
  sorry

/-- **Lem-Rounds (b)(i), the stopping round.** Round `stopRound + 1` adds nothing, every earlier round adds a state,
and `stopRound <= |P| - |U_1|`. -/
theorem stopRound_spec (S : Run k H d ξ ε0 Δbar) :
    S.U (S.stopRound + 1) = S.U S.stopRound ∧ (∀ j < S.stopRound, S.U (j + 1) ≠ S.U j) ∧
      S.stopRound ≤ H + 1 - (S.U 0).card := by
  sorry

/-! ### Lem-Rounds (b)(ii): the arc lengths of the gaps -/

/-- A first-round state is within `σ / 2` of its target `j A / (k - 1)`. -/
theorem pick_within (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {j : ℕ}
    (hj : j < k) : |arc d 0 (S.pick j) - (j : ℝ) * arc d 0 H / ((k : ℝ) - 1)| ≤ σ / 2 := by
  sorry

/-- **Lem-Rounds (b)(ii), the first round.** Every gap of the first round has arc length at most `A/(k-1) + σ`:
consecutive targets are `A/(k-1)` apart and each state taken is within `σ/2` of its target. -/
theorem first_gap (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    {u u' : ℕ} (hc : Consec (S.U 0) u u') : arc d u u' ≤ arc d 0 H / ((k : ℝ) - 1) + σ := by
  sorry

/-- **Lem-Rounds (b)(ii), the bisection.** A bisection splits a gap of arc length `g` into two of arc length at most
`g / 2 + σ`: the nearest interior state is within `σ` of the midpoint. -/
theorem bisect_halves (S : Run k H d ξ ε0 Δbar) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {r u u' : ℕ}
    (hc : Consec (S.U r) u u') (hns : ¬ Settled d ξ ε0 Δbar (S.sc r) u u') :
    arc d u (S.mid r u u') ≤ arc d u u' / 2 + σ ∧ arc d (S.mid r u u') u' ≤ arc d u u' / 2 + σ := by
  sorry

/-- **Lem-Rounds (b)(ii) on the run.** After round `r`, every gap of `U r` is settled under the scores after round `r`
or has `2^r arc <= A/(k-1) + σ + 2^r 2σ`: a gap still to be bisected was made by `r` bisections. -/
theorem gap_inv (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hξ : 0 ≤ ξ) :
    ∀ r u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' ∨
      2 ^ r * arc d u u' ≤ arc d 0 H / ((k : ℝ) - 1) + σ + 2 ^ r * (2 * σ) := by
  sorry

/-! ### Lem-Rounds (b)(iii) and Prop-SearchCost: the rounds and the scored states when `ε0 > σ` -/

/-- **Lem-Rounds (b)(iii), the depth.** If `A/(k-1) + σ <= 2^r 2(ε0 - σ)`, every gap after round `r` is settled: no gap
is bisected more than `r` times. -/
theorem settled_after (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {r : ℕ} (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ))) :
    ∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' := by
  sorry

/-- The scored sets grow along the rounds, so the set the search stops with (at the first round that adds nothing) lies
in `U r` for every later `r`. -/
theorem subset_of_le (S : Run k H d ξ ε0 Δbar) {r r' : ℕ} (h : r ≤ r') : S.U r ⊆ S.U r' := by
  sorry

/-- Both ends of the path, `θ_0` and `θ_H`, are scored in every round (`pick_zero`, `pick_last`): the hypotheses `0 ∈ U`
and `L ∈ U` of `CertifiedSearch.thm_certified` hold for every `U r`. -/
theorem ends_mem (S : Run k H d ξ ε0 Δbar) (hk : 0 < k) (r : ℕ) : 0 ∈ S.U r ∧ H ∈ S.U r := by
  sorry

/-- A round adds at most one state per gap, and `U r` has at most `|U r| - 1` gaps: the new states inject into `U r`
minus its largest state by their gap's left end. -/
theorem card_new_le (S : Run k H d ξ ε0 Δbar) (r : ℕ) : (S.U (r + 1) \ S.U r).card ≤ (S.U r).card - 1 := by
  sorry

/-- **Lem-Rounds (b)(iii), the count.** `|U r| <= 1 + (k - 1) 2^r = k + (k - 1)(2^r - 1)`: the first round scores at
most `k` states and round `r` adds at most `(k - 1) 2^(r-1)`, one per gap. -/
theorem card_le_pow (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) : ∀ r, (S.U r).card ≤ 1 + (k - 1) * 2 ^ r := by
  sorry

/-- The count in reals, for `r` least with `A/(k-1) + σ <= 2^r 2(ε0 - σ)` (`hmin`): `(|U r| - k)(ε0 - σ) <= 0` if
`r = 0`, and `< A + (k - 1) σ` if `r >= 1`. -/
theorem card_real (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) ≤ 0 ∨
      (((S.U r).card : ℝ) - k) * (ε0 - σ) < arc d 0 H + ((k : ℝ) - 1) * σ := by
  sorry

/-- **Lem-Rounds (b)(iii); Prop-SearchCost.** Let `ε0 > σ` and let `r` be `r* = ⌈log₂ ((A/(k-1) + σ)/(2(ε0 - σ)))⌉⁺`,
the least `r` with `A/(k-1) + σ <= 2^r 2(ε0 - σ)` (`hr`, `hmin`). Then round `r + 1` adds nothing, so the search
stops after at most `r* + 1` rounds after the first; it scores `|U| <= 1 + (k - 1) 2^{r*}` states; and
`(|U| - k)(ε0 - σ) <= A + (k - 1) σ <= D + (k - 1) σ`, the division-free form of
`|U| <= k + (A + (k-1)σ)/(ε0 - σ) <= k + (D + (k-1)σ)/(ε0 - σ)`. -/
theorem lem_rounds_b_iii (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hε : σ < ε0) {r : ℕ}
    (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ)))
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    S.U (r + 1) = S.U r ∧ (S.U r).card ≤ 1 + (k - 1) * 2 ^ r ∧
      (((S.U r).card : ℝ) - k) * (ε0 - σ) ≤ arc d 0 H + ((k : ℝ) - 1) * σ ∧
      arc d 0 H + ((k : ℝ) - 1) * σ ≤ D + ((k : ℝ) - 1) * σ := by
  sorry

/-- **Lem-Rounds (b)(iii), strict; Prop-SearchCost.** With `σ > 0`, `(|U| - k)(ε0 - σ) < A + (k - 1) σ`, that is
`|U| < k + (A + (k-1)σ)/(ε0 - σ)`. (With `σ = 0` the strict form can fail; see the header.) -/
theorem lem_rounds_b_iii_strict (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσpos : 0 < σ)
    (hε : σ < ε0) {r : ℕ} (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < arc d 0 H + ((k : ℝ) - 1) * σ := by
  sorry

/-- **Lem-Rounds (b)(iii), the `D`-form strict; Prop-SearchCost**. With `A <= D` and `D >= 1`,
`(|U| - k)(ε0 - σ) < D + (k - 1) σ`, that is `|U| < k + (D + (k-1)σ)/(ε0 - σ)`, WITHOUT `σ > 0`: if `r = 0` then
`|U| <= k`, so the left side is `<= 0 < D <= D + (k - 1) σ`; if `r >= 1` the bound of `card_real` is already strict,
`< A + (k - 1) σ <= D + (k - 1) σ`. It holds for every `r` with `hmin`, so at `r*`. -/
theorem lem_rounds_b_iii_strict_D (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i)
    (hσ : ∀ i, d i ≤ σ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hD : 0 < D) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ := by
  sorry

/-- **Lem-Rounds (b)(iii) and Prop-SearchCost for the set the search stops with**. Always `|U| <= |P| = H + 1`. With
`ε0 > σ` and `r` the `r*` of `lem_rounds_b_iii` (`hr`, `hmin`), the search has stopped by round `r*`
(`stopRound <= r*`), and the set it stops with lies in `U r*` (`subset_of_le`), so it has `|U| <= 1 + (k - 1) 2^{r*}`,
`(|U| - k)(ε0 - σ) <= A + (k - 1) σ`, and, for `D >= 1`, `(|U| - k)(ε0 - σ) < D + (k - 1) σ`
(`lem_rounds_b_iii_strict_D`). -/
theorem lem_rounds_b_iii_stop (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hε : σ < ε0) {r : ℕ}
    (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ)))
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    S.stopRound ≤ r ∧ (S.U S.stopRound).card ≤ H + 1 ∧ (S.U S.stopRound).card ≤ 1 + (k - 1) * 2 ^ r ∧
      (((S.U S.stopRound).card : ℝ) - k) * (ε0 - σ) ≤ arc d 0 H + ((k : ℝ) - 1) * σ ∧
      (0 < D → (((S.U S.stopRound).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ) := by
  sorry

end Run

/-! ### Existence: `r*`, and a run -/

/-- **Lem-Rounds (b)(iii), `r*` exists.** For `ε0 > σ` and any `G` some `r` has `G <= 2^r 2(ε0 - σ)`, and a least one.
With `G = A/(k-1) + σ` the two conjuncts are the hypotheses `hr` and `hmin` of `lem_rounds_b_iii`. -/
theorem exists_rstar (G : ℝ) (hε : σ < ε0) :
    ∃ r : ℕ, G ≤ 2 ^ r * (2 * (ε0 - σ)) ∧ ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < G := by
  sorry

/-- Every gap of `{0, 1}` holds no state, so it is settled. -/
theorem settled_range_two {sc : ℕ → ℝ} {u u' : ℕ} (hc : Consec (Finset.range 2) u u') :
    Settled d ξ ε0 Δbar sc u u' := by
  sorry

/-- A run exists, for any step lengths and parameters (`trivialRun`): the hypotheses on a `Run` are satisfiable. -/
theorem run_nonempty (d : ℕ → ℝ) (ξ ε0 Δbar : ℝ) : Nonempty (Run 2 1 d ξ ε0 Δbar) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.GapRounds
