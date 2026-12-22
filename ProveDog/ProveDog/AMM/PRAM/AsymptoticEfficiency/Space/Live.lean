/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

/-!
# The space of a schedule: its live values

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Space.Live

The object is `Schedule`'s: a finite DAG with a topological numbering (`TBMLSLevels.TopoDAG n`), unit work per node
(`W = n`), and a step function `t`, a schedule when `Schedule.IsSchedule G p T t`. Space is a count of cells, not bytes
(the AMM design's sec 1: Memory is the DPRAM's). The *live* values of `t` at step `s` (`live`) are the nodes run at or
before `s` with a consumer run after `s`: the values held from step `s` to step `s + 1`. `liveCount t s` is their
number and `space t T` the largest live count at a step `s < T`. The inputs are read, not computed, so they are not
nodes and are not counted (as in `TreeReduce`).

Theorems:
* `space_le_work`: the space of every schedule, indeed of every step function, is at most `W = n` (design, `space <= W`);
* `levelTime_eq_level`: with enough processors for every level at once (`count i ≤ p` for every level; unit 0 sec 3.3,
  "enough processors for the widest level", and sec 5.1's `p ≥ 4` row), the level schedule `Schedule.levelTime` runs
  every node at its own level, one level per step (via `cdiv_eq_one` and `offset_eq_self`);
* `live_level`, `liveCount_le_count`, `space_le_widest`: if moreover every edge joins consecutive levels (a layered
  DAG), the live values at step `s` all lie on level `s`: the level schedule never holds more live values than the
  level just run, and its space is at most its widest level;
* `tree8_space`: unit 0 sec 3.1's balanced tree on eight inputs, a `TopoDAG 7` of additions in levels of sizes 4, 2, 1
  (`tree8`), at `p = 4`: the level schedule is the explicit `treeTime`, it takes `T = 3 = H` steps (`tree8_H`,
  `tree8_levelLength`: sec 3.3's `p = 4` row, `T = D = 3`), and it holds exactly `4 = ⌊8/2⌋` live sums (the design's
  "at most `floor(n/2)` live sums", at `n = 8`); `tree8_greedy`: that schedule is greedy;
* `space_one`: unit 0 sec 2.1's fold on eight inputs, a chain of seven additions (`fold8`), holds one live value on one
  processor (`fold8_greedy`).
The concrete values are computed by `decide` through `space_eq_of`, which checks the steps `s < T` only.

Scope: unit work per node. Space counts the values held between steps, not the cells a step uses while it runs, nor
the inputs. The design's general claim, that the level schedule of the balanced tree on `n` inputs holds at most
`⌊n/2⌋` live sums, is certified at `n = 8` only: for every `n` it needs `TreeReduce`'s tree read as a `TopoDAG`, a bridge
not formalised there or here, and `space_le_widest` would not give it alone (for `n = 5` an edge of the balanced tree
skips a level). The two hypotheses are needed: at `p = 1` the level schedule of `tree8` holds three live sums after its
fifth addition, whose level has two. Space bounds for other schedule orders are a later row.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Space.Live

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy

variable {n : ℕ} (G : TopoDAG n)

/-- The live values of `t` at step `s`: the nodes run at or before `s` with a consumer run after `s`. -/
def live (t : Fin n → ℕ) (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => t v ≤ s ∧ ∃ w, G.E v w ∧ s < t w)

/-- The number of values live at step `s`. -/
def liveCount (t : Fin n → ℕ) (s : ℕ) : ℕ := (live G t s).card

/-- The space of `t` in `T` steps: the largest live count at a step `s < T`. -/
def space (t : Fin n → ℕ) (T : ℕ) : ℕ := (Finset.range T).sup (liveCount G t)

theorem mem_live {t : Fin n → ℕ} {s : ℕ} {v : Fin n} :
    v ∈ live G t s ↔ t v ≤ s ∧ ∃ w, G.E v w ∧ s < t w := by
  unfold live
  exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩⟩

/-! ### Every schedule -/

/-- **`space ≤ W`** (design sec 3.2 item 4): at most the `n` nodes are live at once, so the space of every schedule,
indeed of every step function `t`, is at most `W = n`. -/
theorem space_le_work (t : Fin n → ℕ) (T : ℕ) : space G t T ≤ n := by
  unfold space
  refine Finset.sup_le fun s _ => ?_
  have h := Finset.card_le_card (Finset.subset_univ (live G t s))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A concrete schedule's space from its live counts at the steps `s < T`: the bounded quantifier makes the check
decidable, as `Greedy.isGreedy_of_lt` does for greediness. -/
theorem space_eq_of {t : Fin n → ℕ} {T m : ℕ} (hle : ∀ s : Fin T, liveCount G t s.val ≤ m) (s₀ : Fin T)
    (heq : liveCount G t s₀.val = m) : space G t T = m := by
  unfold space
  apply Nat.le_antisymm
  · exact Finset.sup_le fun s hs => hle ⟨s, Finset.mem_range.1 hs⟩
  · have h := Finset.le_sup (f := liveCount G t) (Finset.mem_range.2 s₀.isLt)
    omega

/-! ### The level schedule, one level per step -/

/-- `⌈c/p⌉ = 1` for `1 ≤ c ≤ p`: a level that fits on the processors takes one step. -/
theorem cdiv_eq_one {c p : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ p) : cdiv c p = 1 := by
  rw [show cdiv c p = (c + (p - 1)) / p by
    unfold cdiv; rw [Nat.ceilDiv_eq_add_pred_div]; congr 1; omega]
  have e1 := Nat.mod_add_div (c + (p - 1)) p
  have e2 := Nat.mod_lt (c + (p - 1)) (show p > 0 by omega)
  -- `p * q <= c + (p - 1)` as a Nat fact: on v4.36 omega takes `q` and the remainder as Int atoms with no sign
  have e3 := Nat.mul_div_le (c + (p - 1)) p
  rcases Nat.lt_or_ge ((c + (p - 1)) / p) 1 with h3 | h3
  · have h4 := Nat.mul_le_mul_left p (show (c + (p - 1)) / p ≤ 0 by omega)
    omega
  · rcases Nat.lt_or_ge ((c + (p - 1)) / p) 2 with h4 | h4
    · omega
    · have h5 := Nat.mul_le_mul_left p h4
      omega

/-- If every level fits on the `p` processors, level `i`'s block starts at step `i` (for a nonempty DAG, every level
below `H` is inhabited: `BrentOnLevels.count_pos`). -/
theorem offset_eq_self {p : ℕ} (hn : 0 < n) (hc : ∀ i, count G i ≤ p) : ∀ i, i ≤ H G → offset G p i = i := by
  intro i
  induction i with
  | zero =>
    intro _
    unfold offset
    first | exact Finset.sum_range_zero _ | simp
  | succ i ih =>
    intro hi
    have h1 := count_pos G hn (i := i) (by omega)
    have h2 := cdiv_eq_one h1 (hc i)
    have h3 := ih (by omega)
    have h4 := offset_succ G p i
    omega

/-- **One level per step** (unit 0 sec 3.3, "enough processors for the widest level"): if every level has at most `p`
nodes, the level schedule runs every node at its level, `levelTime v = level v`. -/
theorem levelTime_eq_level {p : ℕ} (hc : ∀ i, count G i ≤ p) (v : Fin n) : levelTime G p v = level G v := by
  have hn : 0 < n := by
    have := v.isLt
    omega
  have h1 := level_le_top G v
  have h2 := offset_eq_self G hn hc (level G v) (by unfold H; omega)
  have h3 := place_lt_count G v
  have h4 := hc (level G v)
  -- no omega over `place G v / p`: on v4.36 it is an Int atom with no sign (Schedule's smoke)
  have h5 : place G v / p = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h3 h4)
  unfold levelTime
  omega

/-- **The live values are the level just run**: in a layered DAG (every edge joins consecutive levels) with every
level fitting on the `p` processors, a value live at step `s` of the level schedule lies on level `s`. -/
theorem live_level {p : ℕ} (hc : ∀ i, count G i ≤ p) (hL : ∀ u w, G.E u w → level G w = level G u + 1)
    {s : ℕ} {v : Fin n} (h : v ∈ live G (levelTime G p) s) : level G v = s := by
  obtain ⟨h1, w, h2, h3⟩ := (mem_live G).1 h
  have e1 := levelTime_eq_level G hc v
  have e2 := levelTime_eq_level G hc w
  have e3 := hL v w h2
  omega

/-- Under `live_level`'s hypotheses the level schedule holds at most the count of the level just run. -/
theorem liveCount_le_count {p : ℕ} (hc : ∀ i, count G i ≤ p) (hL : ∀ u w, G.E u w → level G w = level G u + 1)
    (s : ℕ) : liveCount G (levelTime G p) s ≤ count G s := by
  unfold liveCount count
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ v, live_level G hc hL hv⟩

/-- Under `live_level`'s hypotheses the level schedule's space is at most its widest level. -/
theorem space_le_widest {p : ℕ} (hc : ∀ i, count G i ≤ p) (hL : ∀ u w, G.E u w → level G w = level G u + 1)
    (T : ℕ) : space G (levelTime G p) T ≤ (Finset.range T).sup (count G) := by
  unfold space
  exact Finset.sup_le fun s hs =>
    Nat.le_trans (liveCount_le_count G hc hL s) (Finset.le_sup (f := count G) hs)

/-! ### Unit 0's eight-number sum at `p = 4` (sec 3.1, sec 3.3) -/

/-- Unit 0 sec 3.1's balanced tree on eight inputs as a `TopoDAG 7`, its seven additions numbered level by level:
nodes 0-3 add the input pairs (the picture's level 1), nodes 4 and 5 add pairs of those sums (level 2), node 6 is the
root (level 3). Addition `u < 6` feeds addition `4 + u / 2`. -/
def tree8 : TopoDAG 7 where
  E u v := u.val < 6 ∧ v.val = 4 + u.val / 2
  dec u v := inferInstanceAs (Decidable (u.val < 6 ∧ v.val = 4 + u.val / 2))
  forward u v h := by
    obtain ⟨h1, h2⟩ := h
    show u.val < v.val
    omega

/-- Unit 0 sec 3.3's schedule at `p = 4`, one level per step (its steps 1, 2, 3 are steps 0, 1, 2 here). -/
def treeTime (v : Fin 7) : ℕ := if v.val < 4 then 0 else if v.val < 6 then 1 else 2

/-- `treeTime` is a schedule of `tree8` on four processors in three steps, and it is greedy. -/
theorem tree8_greedy : IsGreedy tree8 4 3 treeTime :=
  isGreedy_of_lt tree8 (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)

/-- The ASAP levels of `tree8` are the steps of `treeTime`: no node runs before its level (`level_le_time`), and the
edges `0 → 4`, `2 → 5`, `4 → 6` raise the levels. -/
theorem tree8_level (v : Fin 7) : level tree8 v = treeTime v := by
  have hup := level_le_time tree8 tree8_greedy.sched v
  have e1 : level tree8 0 < level tree8 4 := level_lt_of_edge tree8 (by decide)
  have e2 : level tree8 2 < level tree8 5 := level_lt_of_edge tree8 (by decide)
  have e3 : level tree8 4 < level tree8 6 := level_lt_of_edge tree8 (by decide)
  have t4 : treeTime 4 = 1 := by decide
  have t5 : treeTime 5 = 1 := by decide
  have t6 : treeTime 6 = 2 := by decide
  have hcases : ∀ w : Fin 7, treeTime w = 0 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by first | decide | decide +kernel
  rcases hcases v with h | rfl | rfl | rfl <;> omega

/-- Every level of `tree8` fits on four processors. -/
theorem tree8_count (i : ℕ) : count tree8 i ≤ 4 := by
  have hl : level tree8 = treeTime := funext tree8_level
  unfold count
  rw [hl]
  exact tree8_greedy.sched.card_le i

/-- The level schedule of `tree8` on four processors is `treeTime`. -/
theorem tree8_levelTime : levelTime tree8 4 = treeTime :=
  funext fun v => (levelTime_eq_level tree8 tree8_count v).trans (tree8_level v)

/-- `tree8` has `H = 3` levels (unit 0 sec 3.1, `D = 3`). -/
theorem tree8_H : H tree8 = 3 := by
  have h1 := depth_le_time tree8 tree8_greedy.sched (by decide)
  have h2 := level_le_top tree8 6
  have h3 := tree8_level 6
  have h4 : treeTime 6 = 2 := by decide
  unfold H at h1 ⊢
  omega

/-- The level schedule of `tree8` on four processors takes `T = 3 = D` steps (unit 0 sec 3.3's `p = 4` row). -/
theorem tree8_levelLength : levelLength tree8 4 = 3 := by
  rw [levelLength_eq, tree8_H]
  exact offset_eq_self tree8 (by decide) tree8_count 3 (Nat.le_of_eq tree8_H.symm)

/-- **The balanced tree's level schedule holds `⌊n/2⌋` live sums, at `n = 8`** (design sec 3.2 item 4, at `p = 4`):
the level schedule of `tree8` is `treeTime`, it takes 3 steps, and its space is `4`: after step 0 the four sums
`4, 7, 5, 9` of unit 0 sec 3.1 wait for level 2. -/
theorem tree8_space : levelTime tree8 4 = treeTime ∧ levelLength tree8 4 = 3 ∧
    space tree8 (levelTime tree8 4) (levelLength tree8 4) = 4 := by
  refine ⟨tree8_levelTime, tree8_levelLength, ?_⟩
  rw [tree8_levelTime, tree8_levelLength]
  exact space_eq_of tree8 (by first | decide | decide +kernel) (0 : Fin 3) (by first | decide | decide +kernel)

/-! ### The fold on one processor (unit 0 sec 2.1) -/

/-- Unit 0 sec 2.1's fold on eight inputs as a `TopoDAG 7`: addition `k + 1` adds the next input to the running sum
of addition `k`, a chain. -/
def fold8 : TopoDAG 7 where
  E u v := v.val = u.val + 1
  dec u v := inferInstanceAs (Decidable (v.val = u.val + 1))
  forward u v h := by
    have h1 : v.val = u.val + 1 := h
    show u.val < v.val
    omega

/-- On one processor the fold runs addition `k` at step `k`: a schedule in seven steps, and greedy. -/
theorem fold8_greedy : IsGreedy fold8 1 7 (fun v => v.val) :=
  isGreedy_of_lt fold8 (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)

/-- **The fold holds one live value** (unit 0 sec 2.1, on one processor): only the running sum is live. -/
theorem space_one : space fold8 (fun v => v.val) 7 = 1 :=
  space_eq_of fold8 (by first | decide | decide +kernel) (0 : Fin 7) (by first | decide | decide +kernel)

#print axioms mem_live
#print axioms space_le_work
#print axioms space_eq_of
#print axioms cdiv_eq_one
#print axioms offset_eq_self
#print axioms levelTime_eq_level
#print axioms live_level
#print axioms liveCount_le_count
#print axioms space_le_widest
#print axioms tree8_greedy
#print axioms tree8_level
#print axioms tree8_count
#print axioms tree8_levelTime
#print axioms tree8_H
#print axioms tree8_levelLength
#print axioms tree8_space
#print axioms fold8_greedy
#print axioms space_one

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Space.Live
