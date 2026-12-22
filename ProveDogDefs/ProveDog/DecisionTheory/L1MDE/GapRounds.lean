/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat

/-!
# Lem-Rounds (b), the rounds of the gap search: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GapRounds`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.GapRounds` (namespace `ProveDog.L1MDE.GapRounds`). The definitions
are moved here, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.GapRounds`: `Consec` (two consecutive
states of a scored set, the ends of a gap), `Settled` (the settling test of sec-search), `lend` (the left end of the gap
holding a state), the run `Run` (the algorithm and the statement's hypotheses as its fields) and the stopping round
`Run.stopRound`. All but `stopRound` are verbatim; `arc` is CertifiedSearch's, from its Defs layer, in the namespace
opened below.

The source defines `stopRound` as `Nat.find S.exists_stop`, a body that needs the theorem `exists_stop`; a theorem does
not move to this layer. So `stopRound` is restated here with no proof term, as the infimum of the same set of rounds,
`sInf {r | S.U (r + 1) = S.U r}`: the predicate is the source's `Nat.find` predicate, unchanged. The set is nonempty
(`exists_stop`), so its infimum is its least element, the number the source's `Nat.find` gives. `exists_stop` stays in
the Statements and proof layers. `trivialRun`, whose body needs the theorem `settled_range_two` and which no statement
names, is a helper of the proof layer, not a definition of this one. No other definition body uses a theorem of the
module.

Mathlib: the files the bodies use: `ℝ` with its order and `max`, `|·|`, `Finset.filter`, `Finset.range`, `Finset.image`,
`Finset.sup`, and `sInf` on `ℕ` (`Mathlib.Order.Lattice.Nat`, the noncomputable `InfSet ℕ`, so `stopRound` keeps the
source's `noncomputable` mark).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.GapRounds

open ProveDog.DecisionTheory.L1MDE.CertifiedSearch

/-! ### Definitions: arc positions, gaps, the settling test, the run -/

/-- `u < u'` are consecutive states of `U`, the ends of a gap. -/
def Consec (U : Finset ℕ) (u u' : ℕ) : Prop :=
  u ∈ U ∧ u' ∈ U ∧ u < u' ∧ ∀ t ∈ U, ¬ (u < t ∧ t < u')

/-- The settling test of sec-search under the scores `sc`: the gap `(u, u')` holds no state, or
`arc / 2 <= max (ξ (sc u + sc u' - 2 Δbar - arc / 2)) ε0`. -/
def Settled (d : ℕ → ℝ) (ξ ε0 Δbar : ℝ) (sc : ℕ → ℝ) (u u' : ℕ) : Prop :=
  u + 1 = u' ∨ arc d u u' / 2 ≤ max (ξ * (sc u + sc u' - 2 * Δbar - arc d u u' / 2)) ε0

/-- The largest state of `U` below `t`: the left end of the gap holding `t`. -/
def lend (U : Finset ℕ) (t : ℕ) : ℕ := (U.filter (· < t)).sup id

/-- A run of the gap search on the path `0, ..., H` with step lengths `d`, `k` first-round targets and the parameters
`ξ`, `ε0`, `Δbar` of the settling test. -/
structure Run (k H : ℕ) (d : ℕ → ℝ) (ξ ε0 Δbar : ℝ) where
  /-- the states scored after round `r` (round `0` is the first round) -/
  U : ℕ → Finset ℕ
  /-- the scores after round `r` -/
  sc : ℕ → ℕ → ℝ
  /-- the first round's state for the target `j A / (k - 1)` -/
  pick : ℕ → ℕ
  /-- the bisection state of the gap `(u, u')` in round `r + 1` -/
  mid : ℕ → ℕ → ℕ → ℕ
  U_zero : U 0 = (Finset.range k).image pick
  pick_le : ∀ j < k, pick j ≤ H
  /-- the first round takes the path's ends: `θ_0` for the target `0` ... -/
  pick_zero : pick 0 = 0
  /-- ... and `θ_H` for the target `A` (the tie-break of sec-rounds; both are nearest, at arc distance `0`) -/
  pick_last : pick (k - 1) = H
  /-- the first round takes, for `j < k`, a state nearest in arc length to `j A / (k - 1)` -/
  pick_near : ∀ j < k, ∀ t ≤ H, |arc d 0 (pick j) - (j : ℝ) * arc d 0 H / ((k : ℝ) - 1)| ≤
    |arc d 0 t - (j : ℝ) * arc d 0 H / ((k : ℝ) - 1)|
  /-- a bisection takes an interior state of the gap ... -/
  mid_lt : ∀ r u u', Consec (U r) u u' → ¬ Settled d ξ ε0 Δbar (sc r) u u' →
    u < mid r u u' ∧ mid r u u' < u'
  /-- ... nearest in arc length to the gap's midpoint -/
  mid_near : ∀ r u u', Consec (U r) u u' → ¬ Settled d ξ ε0 Δbar (sc r) u u' → ∀ t, u < t → t < u' →
    |arc d 0 (mid r u u') - (arc d 0 u + arc d 0 u') / 2| ≤ |arc d 0 t - (arc d 0 u + arc d 0 u') / 2|
  /-- round `r + 1` bisects every gap of `U r` that is not settled under the scores after round `r` -/
  U_succ : ∀ r t, t ∈ U (r + 1) ↔
    t ∈ U r ∨ ∃ u u', Consec (U r) u u' ∧ ¬ Settled d ξ ε0 Δbar (sc r) u u' ∧ t = mid r u u'
  /-- a score, once computed, is never lowered -/
  sc_mono : ∀ r, ∀ t ∈ U r, sc r t ≤ sc (r + 1) t

variable {k H : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}

namespace Run

/-- **The stopping round**: the least `r` with `U (r + 1) = U r`, the round after which the search adds nothing.
Stated with no proof term, as the infimum of the rounds that add nothing (the source's `Nat.find` needed the theorem
`exists_stop`, which says this set is nonempty, so the infimum is its least element). The set the search stops with is
`U S.stopRound`. -/
noncomputable def stopRound (S : Run k H d ξ ε0 Δbar) : ℕ :=
  sInf {r | S.U (r + 1) = S.U r}

end Run

end ProveDog.DecisionTheory.L1MDE.GapRounds
