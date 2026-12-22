/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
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
# Schedules of a DAG on `p` processors

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule

The object: a finite DAG with a topological numbering (`TBMLSLevels.TopoDAG n`) and unit work per node, so the work
is `W = n` and the depth is `D = BrentOnLevels.H` (`= top + 1`, the number of nodes on a longest chain for `n > 0`:
`BrentOnLevels.depth_eq`). A schedule on `p` processors in `T` steps (`IsSchedule G p T t`) runs node `v` at step
`t v < T`, at most `p` nodes per step, and `t u < t v` on every edge `u → v`.

Theorems:
* `level_le_time`: in every schedule, `level v ≤ t v` (no node runs before its ASAP level);
* `lower_bound`: every schedule has `n ≤ p · T` (`work_le_time`) and, for `n > 0`, `H ≤ T` (`depth_le_time`):
  `T_p ≥ max(W/p, D)` in naturals;
* `level_schedule`: for `p ≥ 1`, the level-by-level schedule is a schedule. Level `i` gets its own block of
  `⌈cᵢ/p⌉` steps, the blocks follow each other in level order, and node `v` runs at step `place v / p` of its
  block, where `place v` counts the nodes of its level numbered below it. Its length is `T = Σᵢ ⌈cᵢ/p⌉`;
* `level_schedule_bound`: that schedule has `p · T ≤ n + H · (p − 1)` (`BrentOnLevels.brent_on_levels`), and
  `brent_schedule`: a schedule with that bound exists;
* `level_within_two`: for `n > 0` the level schedule is within a factor `2 − 1/p` of every schedule,
  `p · T_level ≤ p · T + T · (p − 1)`;
* `level_one`: on one processor it takes exactly `n` steps (`T_1 = W`).

This closes the first half of gap N6. Scope: unit work per node. Not here: the greedy schedule (no processor idles while a node is
ready) and its bound, which are `Time.Greedy`; the CondensedEdge → TopoDAG step (N6's second half); the existence of
a topological numbering (cited, as in `TBMLSLevels`).

Three layers: this is the
proof layer, split after the fact, so `legacy`. `IsSchedule`, `place`, `offset`, `levelTime`, `levelLength` and `S_brent_schedule` (the statement of
`brent_schedule` as a proposition) live in the Defs layer,
`ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule`, and each theorem below is stated, with the same
name and a `sorry` body, in the Statements layer, `ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule`,
which this module never imports.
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
  induction hc with
  | refl => omega
  | step _ he ih =>
    have := hS.edge_lt _ _ he
    omega

/-- No node runs before its ASAP level: `level v ≤ t v` in every schedule. -/
theorem level_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) (v : Fin n) : level G v ≤ t v := by
  obtain ⟨s, hs⟩ := (level_eq_longest G v).2
  have := chain_time G hS hs
  omega

/-- **The work bound.** `n` unit nodes, at most `p` per step, in `T` steps: `n ≤ p · T`. -/
theorem work_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) : n ≤ p * T := by
  have h := Finset.card_le_mul_card_image_of_maps_to (f := t) (s := Finset.univ) (t := Finset.range T)
    (fun v _ => Finset.mem_range.2 (hS.step_lt v)) p (fun s _ => hS.card_le s)
  rwa [Finset.card_univ, Fintype.card_fin, Finset.card_range] at h

/-- **The depth bound.** For a nonempty DAG, `H ≤ T`: no schedule beats the critical path. -/
theorem depth_le_time {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) (hn : 0 < n) : H G ≤ T := by
  have h0 := hS.step_lt ⟨0, hn⟩
  have htop : top G ≤ T - 1 := Finset.sup_le fun v _ => by
    have h1 := level_le_time G hS v
    have h2 := hS.step_lt v
    omega
  unfold H
  omega

/-- **The lower bound** (unit 0 sec 3, "`T_p ≥ max(W/p, D)` always"): every schedule has `W = n ≤ p · T` and, for a
nonempty DAG, `D = H ≤ T`. -/
theorem lower_bound {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) : n ≤ p * T ∧ (0 < n → H G ≤ T) :=
  ⟨work_le_time G hS, depth_le_time G hS⟩

/-! ### The level-by-level schedule -/

/-- `⌊a/p⌋ < ⌈c/p⌉` when `a < c`: a place in a level of `c` nodes falls inside the level's block. -/
theorem div_lt_cdiv {a c p : ℕ} (hp : 1 ≤ p) (h : a < c) : a / p < cdiv c p := by
  rw [show cdiv c p = (c + (p - 1)) / p by
    unfold cdiv; rw [Nat.ceilDiv_eq_add_pred_div]; congr 1; omega]
  have hm : c + (p - 1) + 1 = c + p := by omega
  generalize c + (p - 1) = m at hm ⊢
  have h1 := Nat.mul_div_le a p
  have h2 := Nat.mod_add_div m p
  have h3 := Nat.mod_lt m (show p > 0 by omega)
  rcases Nat.lt_or_ge (a / p) (m / p) with h4 | h4
  · exact h4
  · have h5 := Nat.mul_le_mul_left p h4
    omega

theorem place_lt_count (v : Fin n) : place G v < count G (level G v) := by
  unfold place count
  apply Finset.card_lt_card
  exact Finset.filter_ssubset.2 ⟨v, by simp, lt_irrefl v⟩

theorem place_lt_place {u v : Fin n} (hl : level G u = level G v) (h : u < v) : place G u < place G v := by
  have hsub : (Finset.univ.filter (fun w : Fin n => level G w = level G u)).filter (fun w => w < u) ⊆
      (Finset.univ.filter (fun w : Fin n => level G w = level G v)).filter (fun w => w < v) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.trans hl, lt_trans hw.2 h⟩
  unfold place
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨u, by simp [hl, h], by simp⟩)

/-- Within a level, the place determines the node. -/
theorem place_inj {u v : Fin n} (hl : level G u = level G v) (hr : place G u = place G v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := place_lt_place G hl h
    omega
  · exact h
  · have := place_lt_place G hl.symm h
    omega

theorem offset_succ (p i : ℕ) : offset G p (i + 1) = offset G p i + cdiv (count G i) p := by
  unfold offset
  exact Finset.sum_range_succ _ _

theorem offset_mono (p : ℕ) {i j : ℕ} (h : i ≤ j) : offset G p i ≤ offset G p j := by
  unfold offset
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem levelLength_eq (p : ℕ) : levelLength G p = offset G p (H G) := by
  unfold levelLength offset counts
  rw [List.map_map]
  exact list_sum_range _ (H G)

/-- A node runs inside its level's block. -/
theorem time_lt_offset {p : ℕ} (hp : 1 ≤ p) (v : Fin n) : levelTime G p v < offset G p (level G v + 1) := by
  have h1 := div_lt_cdiv hp (place_lt_count G v)
  rw [offset_succ]
  unfold levelTime
  omega

/-- A lower level runs strictly earlier: the blocks follow each other in level order. -/
theorem time_lt_of_level_lt {p : ℕ} (hp : 1 ≤ p) {u v : Fin n} (h : level G u < level G v) :
    levelTime G p u < levelTime G p v := by
  have h1 := time_lt_offset G hp u
  have h2 := offset_mono G p (show level G u + 1 ≤ level G v by omega)
  have h3 : offset G p (level G v) ≤ levelTime G p v := by
    unfold levelTime
    exact Nat.le_add_right _ _
  omega

/-- Two nodes run at the same step only within one level. -/
theorem level_eq_of_time_eq {p : ℕ} (hp : 1 ≤ p) {u v : Fin n} (h : levelTime G p u = levelTime G p v) :
    level G u = level G v := by
  rcases lt_trichotomy (level G u) (level G v) with h1 | h1 | h1
  · have := time_lt_of_level_lt G hp h1
    omega
  · exact h1
  · have := time_lt_of_level_lt G hp h1
    omega

theorem levelTime_lt {p : ℕ} (hp : 1 ≤ p) (v : Fin n) : levelTime G p v < levelLength G p := by
  have h0 : level G v + 1 ≤ H G := by
    have := level_le_top G v
    unfold H
    omega
  have h1 := time_lt_offset G hp v
  have h2 := offset_mono G p h0
  rw [levelLength_eq]
  omega

/-- At most `p` nodes per step: a step lies in one level's block, and the nodes it runs have `p` consecutive
places, so `place v % p` tells them apart. -/
theorem level_capacity {p : ℕ} (hp : 1 ≤ p) (s : ℕ) :
    (Finset.univ.filter (fun v => levelTime G p v = s)).card ≤ p := by
  have hc : (Finset.univ.filter (fun v => levelTime G p v = s)).card ≤ (Finset.range p).card := by
    apply Finset.card_le_card_of_injOn (fun v => place G v % p)
    · intro v _
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (show p > 0 by omega)))
    · intro u hu v hv huv
      have hu' := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have hl := level_eq_of_time_eq G hp (hu'.trans hv'.symm)
      have hm : place G u % p = place G v % p := huv
      unfold levelTime at hu' hv'
      rw [hl] at hu'
      have hd : place G u / p = place G v / p := by omega
      have h1 := Nat.mod_add_div (place G u) p
      have h2 := Nat.mod_add_div (place G v) p
      rw [hd] at h1
      exact place_inj G hl (by omega)
  rwa [Finset.card_range] at hc

/-- **The level schedule is a schedule** (the proof idea of unit 0 sec 3, "schedule the DAG level by level"): for
`p ≥ 1`, running level `i` in its own block of `⌈cᵢ/p⌉` steps, the blocks in level order, respects the step bound
`T = Σᵢ ⌈cᵢ/p⌉`, the `p` processors and every edge. -/
theorem level_schedule {p : ℕ} (hp : 1 ≤ p) : IsSchedule G p (levelLength G p) (levelTime G p) :=
  ⟨levelTime_lt G hp, level_capacity G hp, fun _ _ he => time_lt_of_level_lt G hp (level_lt_of_edge G he)⟩

/-- **Brent on a real schedule**: the level schedule has `p · T ≤ n + H · (p − 1)`, i.e. `T ≤ D + (W − D)/p`
(unit 0 sec 3.4). -/
theorem level_schedule_bound {p : ℕ} (hp : 1 ≤ p) : p * levelLength G p ≤ n + H G * (p - 1) :=
  brent_on_levels G p

/-- Brent's theorem at unit weights (unit 0 sec 3): on `p ≥ 1` processors some schedule has
`p · T ≤ n + H · (p − 1)`. Stated as the Defs layer's proposition `S_brent_schedule` (plan sec 5). -/
theorem brent_schedule : S_brent_schedule := by
  intro n G p hp
  exact ⟨levelLength G p, levelTime G p, level_schedule G hp, level_schedule_bound G hp⟩

/-- **Within a factor 2** (unit 0 sec 3: "Brent's level-by-level schedule ... is within a factor 2 of optimal"): for
a nonempty DAG and any schedule in `T` steps, `p · T_level ≤ p · T + T · (p − 1)`, so `T_level ≤ (2 − 1/p) · T`. -/
theorem level_within_two {p T : ℕ} {t : Fin n → ℕ} (hp : 1 ≤ p) (hn : 0 < n) (hS : IsSchedule G p T t) :
    p * levelLength G p ≤ p * T + T * (p - 1) := by
  have h1 := level_schedule_bound G hp
  have h2 := work_le_time G hS
  have h3 := Nat.mul_le_mul_right (p - 1) (depth_le_time G hS hn)
  omega

/-- One processor (unit 0 sec 3, "with one processor, `T_1 = W`"): the level schedule takes exactly `n` steps, and
by `work_le_time` no schedule on one processor takes fewer. -/
theorem level_one : levelLength G 1 = n := by
  have h1 := work_le_time G (level_schedule G (Nat.le_refl 1))
  have h2 := level_schedule_bound G (Nat.le_refl 1)
  have h3 : H G * (1 - 1) = 0 := Nat.mul_zero (H G)
  omega

#print axioms chain_time
#print axioms level_le_time
#print axioms work_le_time
#print axioms depth_le_time
#print axioms lower_bound
#print axioms div_lt_cdiv
#print axioms place_lt_count
#print axioms place_lt_place
#print axioms place_inj
#print axioms offset_succ
#print axioms offset_mono
#print axioms levelLength_eq
#print axioms time_lt_offset
#print axioms time_lt_of_level_lt
#print axioms level_eq_of_time_eq
#print axioms levelTime_lt
#print axioms level_capacity
#print axioms level_schedule
#print axioms level_schedule_bound
#print axioms brent_schedule
#print axioms level_within_two
#print axioms level_one

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
