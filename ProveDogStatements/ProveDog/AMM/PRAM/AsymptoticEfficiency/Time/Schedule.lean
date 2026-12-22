/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Defs.LinearOrder

/-!
# Schedules of a DAG on `p` processors: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement
here is `legacy`, never `pre-registered`. `brent_schedule` is Brent's theorem (Brent, JACM 21(2), 1974), checked
against the original.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels

variable {n : ℕ}

variable (G : TopoDAG n)

/-! ### Every schedule: the lower bound -/

/-- Along a chain of `k` edges, time advances by at least `k`. -/
theorem chain_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) {s v : Fin n} {k : ℕ}
    (hc : Chain G s v k) : t s + k ≤ t v := by
  sorry

/-- No node runs before its ASAP level: `level v ≤ t v` in every schedule. -/
theorem level_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) (v : Fin n) : level G v ≤ t v := by
  sorry

/-- **The work bound.** `n` unit nodes, at most `p` per step, in `T` steps: `n ≤ p · T`. -/
theorem work_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) : n ≤ p * T := by
  sorry

/-- **The depth bound.** For a nonempty DAG, `H ≤ T`: no schedule beats the critical path. -/
theorem depth_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) (hn : 0 < n) : H G ≤ T := by
  sorry

/-- **The lower bound** (unit 0 sec 3, "`T_p ≥ max(W/p, D)` always"): every schedule has `W = n ≤ p · T` and, for a
nonempty DAG, `D = H ≤ T`. -/
theorem lower_bound {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) : n ≤ p * T ∧ (0 < n → H G ≤ T) := by
  sorry

/-! ### The level-by-level schedule -/

/-- `⌊a/p⌋ < ⌈c/p⌉` when `a < c`: a place in a level of `c` nodes falls inside the level's block. -/
theorem div_lt_cdiv {a c p : ℕ} (hp : 1 ≤ p) (h : a < c) : a / p < cdiv c p := by
  sorry

theorem place_lt_count (v : Fin n) : place G v < count G (level G v) := by
  sorry

theorem place_lt_place {u v : Fin n} (hl : level G u = level G v) (h : u < v) : place G u < place G v := by
  sorry

/-- Within a level, the place determines the node. -/
theorem place_inj {u v : Fin n} (hl : level G u = level G v) (hr : place G u = place G v) : u = v := by
  sorry

theorem offset_succ (p i : ℕ) : offset G p (i + 1) = offset G p i + cdiv (count G i) p := by
  sorry

theorem offset_mono (p : ℕ) {i j : ℕ} (h : i ≤ j) : offset G p i ≤ offset G p j := by
  sorry

theorem levelLength_eq (p : ℕ) : levelLength G p = offset G p (H G) := by
  sorry

/-- A node runs inside its level's block. -/
theorem time_lt_offset {p : ℕ} (hp : 1 ≤ p) (v : Fin n) : levelTime G p v < offset G p (level G v + 1) := by
  sorry

/-- A lower level runs strictly earlier: the blocks follow each other in level order. -/
theorem time_lt_of_level_lt {p : ℕ} (hp : 1 ≤ p) {u v : Fin n} (h : level G u < level G v) :
    levelTime G p u < levelTime G p v := by
  sorry

/-- Two nodes run at the same step only within one level. -/
theorem level_eq_of_time_eq {p : ℕ} (hp : 1 ≤ p) {u v : Fin n} (h : levelTime G p u = levelTime G p v) :
    level G u = level G v := by
  sorry

theorem levelTime_lt {p : ℕ} (hp : 1 ≤ p) (v : Fin n) : levelTime G p v < levelLength G p := by
  sorry

/-- At most `p` nodes per step: a step lies in one level's block, and the nodes it runs have `p` consecutive
places, so `place v % p` tells them apart. -/
theorem level_capacity {p : ℕ} (hp : 1 ≤ p) (s : ℕ) :
    (Finset.univ.filter (fun v => levelTime G p v = s)).card ≤ p := by
  sorry

/-- **The level schedule is a schedule** (the proof idea of unit 0 sec 3, "schedule the DAG level by level"): for
`p ≥ 1`, running level `i` in its own block of `⌈cᵢ/p⌉` steps, the blocks in level order, respects the step bound
`T = Σᵢ ⌈cᵢ/p⌉`, the `p` processors and every edge. -/
theorem level_schedule {p : ℕ} (hp : 1 ≤ p) : IsSchedule G p (levelLength G p) (levelTime G p) := by
  sorry

/-- **Brent on a real schedule**: the level schedule has `p · T ≤ n + H · (p − 1)`, i.e. `T ≤ D + (W − D)/p`
(unit 0 sec 3.4). -/
theorem level_schedule_bound {p : ℕ} (hp : 1 ≤ p) : p * levelLength G p ≤ n + H G * (p - 1) := by
  sorry

/-- Brent's theorem at unit weights (unit 0 sec 3): on `p ≥ 1` processors some schedule has
`p · T ≤ n + H · (p − 1)`. Stated as the Defs layer's proposition `S_brent_schedule` (plan sec 5). -/
theorem brent_schedule : S_brent_schedule := by
  sorry

/-- **Within a factor 2** (unit 0 sec 3: "Brent's level-by-level schedule ... is within a factor 2 of optimal"): for
a nonempty DAG and any schedule in `T` steps, `p · T_level ≤ p · T + T · (p − 1)`, so `T_level ≤ (2 − 1/p) · T`. -/
theorem level_within_two {p T : ℕ} {t : Fin n → ℕ} (hp : 1 ≤ p) (hn : 0 < n) (hS : IsSchedule G p T t) :
    p * levelLength G p ≤ p * T + T * (p - 1) := by
  sorry

/-- One processor (unit 0 sec 3, "with one processor, `T_1 = W`"): the level schedule takes exactly `n` steps, and
by `work_le_time` no schedule on one processor takes fewer. -/
theorem level_one : levelLength G 1 = n := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
