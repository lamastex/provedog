/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs

/-!
# Greedy schedules of a DAG on `p` processors

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy

The object is `Schedule`'s: a finite DAG with a topological numbering (`TBMLSLevels.TopoDAG n`) and unit work per
node, so `W = n` and `D = BrentOnLevels.H`, and a schedule `t` on `p` processors in `T` steps
(`Schedule.IsSchedule G p T t`). `load t s` is the number of nodes run at step `s`; a step is *incomplete* when it runs
fewer than `p` nodes, and `incomplete p t s` counts the incomplete steps among `0, …, s − 1` (unit 0's `I`). A node `v`
is *ready* at step `s` when every predecessor `u` ran before `s` (`t u < s`). A schedule is *greedy* (`IsGreedy`)
when no processor idles while a node is ready: at every incomplete step `s`, every node ready at `s` has run by `s`.
The length of a schedule is its makespan, stated as `∃ v, t v + 1 = T` (some node runs at the last step), since
`IsSchedule` alone only bounds the steps by `T`.

Theorems:
* `load_pos`: in a greedy schedule every step before the makespan runs a node (sec 3.2's proof, "the incomplete
  steps run at least `I` operations");
* `incomplete_le_level`: a node that has not run before step `s` has a level at least the number of incomplete steps
  before `s` (sec 3.2's proof, "each incomplete step shortens the longest remaining path by one"), so
  `incomplete_le_H`: there are at most `D = H` incomplete steps (`I ≤ D`);
* `counting`: `p · T ≤ n + (p − 1) · I` (sec 3.2's proof, "Counting", in naturals);
* `greedy_bound`: a greedy schedule has `p · T ≤ n + (p − 1) · H`, i.e. `T ≤ (W − D)/p + D` (sec 3.2's Claim);
* `greedy_within_two`, `greedy_two_approx`: against every schedule of length `T'`, `p · T ≤ p · T' + T' · (p − 1)`
  (a factor `2 − 1/p`), so `T ≤ 2 · T'` (sec 3.2, `T_p^greedy ≤ 2 T_p^*`; sec 3, "any greedy schedule is within a
  factor 2 of optimal");
* `greedy_not_optimal`: on sec 3.2's four-node DAG (a chain `c₁ → c₂` and two independent nodes `x, y`) at `p = 2`,
  the greedy schedule that runs `x, y` first takes 3 steps, the greedy schedule that runs `c₁, x` first takes 2, and
  no schedule takes fewer than 2 (sec 3.2, "Greedy is not optimal"); by `decide`, through `isGreedy_of_lt`, which
  checks a schedule and its greediness at the steps `s < T` only.

This is the certificate whose absence the last sentence of unit 0 sec 3.4 records ("the greedy claim of §3.2 is not
certified"). Scope: unit work per node; weighted nodes (split into unit chains) are not formalised. The existence of a
greedy schedule for every DAG (list scheduling on a DAG) is not proved here; greedy schedules are exhibited only on the
four-node DAG. E0.8 (list EVERY greedy schedule of that DAG) stays the student's exercise. Graham's bound for
independent tasks on slots, `IasCert.L1MDE.MPCSchedule`'s `graham`, is a different object and is not imported.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule

variable {n : ℕ}

/-- The number of nodes run at step `s`. -/
def load (t : Fin n → ℕ) (s : ℕ) : ℕ := (Finset.univ.filter (fun v => t v = s)).card

/-- The number of incomplete steps (fewer than `p` nodes) among the steps `0, …, s − 1`: unit 0 sec 3.2's `I`. -/
def incomplete (p : ℕ) (t : Fin n → ℕ) (s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range s, if load t r < p then 1 else 0

/-- A greedy schedule (unit 0 sec 3.2, "never leave a processor idle while some operation is ready"): a schedule in
which, at every step `s` that runs fewer than `p` nodes, every node `v` ready at `s` (each predecessor ran before `s`)
has run by `s`. -/
structure IsGreedy (G : TopoDAG n) (p T : ℕ) (t : Fin n → ℕ) : Prop where
  sched : IsSchedule G p T t
  greedy : ∀ s, load t s < p → ∀ v, (∀ u, G.E u v → t u < s) → t v ≤ s

variable (G : TopoDAG n)

/-! ### The steps of a greedy schedule -/

/-- After the last step nothing runs. -/
theorem load_eq_zero {T : ℕ} {t : Fin n → ℕ} (hlt : ∀ v, t v < T) {s : ℕ} (hs : T ≤ s) : load t s = 0 := by
  rcases Nat.lt_or_ge 0 (load t s) with h | h
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 h
    have h1 : t v = s := (Finset.mem_filter.1 hv).2
    have h2 := hlt v
    omega
  · omega

/-- A schedule of a nonempty DAG has at least one processor. -/
theorem one_le_procs {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) (v : Fin n) : 1 ≤ p := by
  have h1 : load t (t v) ≤ p := hS.card_le (t v)
  have hv : v ∈ Finset.univ.filter (fun x => t x = t v) := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
  have h2 : 0 < load t (t v) := Finset.card_pos.2 ⟨v, hv⟩
  omega

/-- **No empty step before the makespan** (unit 0 sec 3.2's proof: the incomplete steps run at least `I` operations).
Were step `s < T` empty, every node would have run before `s`, by induction along the topological numbering (its
predecessors ran before `s`, so it was ready at `s`, so it ran by `s`, and not at `s`); but the last node runs at
`T − 1 ≥ s`. -/
theorem load_pos {p T : ℕ} {t : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T) {s : ℕ}
    (hs : s < T) : 0 < load t s := by
  obtain ⟨w, hw⟩ := hlast
  have hp := one_le_procs G hG.sched w
  rcases Nat.lt_or_ge 0 (load t s) with h0 | h0
  · exact h0
  · have hall : ∀ m, ∀ v : Fin n, v.val < m → t v < s := by
      intro m
      induction m with
      | zero =>
        intro v hv
        omega
      | succ m ih =>
        intro v hv
        have hr : ∀ u, G.E u v → t u < s := fun u hu => by
          have h1 : u.val < v.val := G.forward u v hu
          exact ih u (by omega)
        have h1 := hG.greedy s (by omega) v hr
        have h2 : t v ≠ s := fun he => by
          have hmem : v ∈ Finset.univ.filter (fun x => t x = s) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ v, he⟩
          have h3 : 0 < load t s := Finset.card_pos.2 ⟨v, hmem⟩
          omega
        omega
    have h4 := hall (w.val + 1) w (by omega)
    omega

/-! ### The incomplete steps -/

theorem incomplete_zero (p : ℕ) (t : Fin n → ℕ) : incomplete p t 0 = 0 := by
  unfold incomplete
  first | exact Finset.sum_range_zero _ | simp

theorem incomplete_succ (p : ℕ) (t : Fin n → ℕ) (s : ℕ) :
    incomplete p t (s + 1) = incomplete p t s + (if load t s < p then 1 else 0) := by
  unfold incomplete
  exact Finset.sum_range_succ _ _

theorem incomplete_succ_le (p : ℕ) (t : Fin n → ℕ) (s : ℕ) : incomplete p t (s + 1) ≤ incomplete p t s + 1 := by
  have h := incomplete_succ p t s
  by_cases hc : load t s < p
  · rw [ite_eq_left hc] at h
    omega
  · rw [ite_eq_right hc] at h
    omega

/-- **Each incomplete step shortens every remaining path** (unit 0 sec 3.2's proof): in a greedy schedule, a node `v`
that has not run before step `s` (`s ≤ t v`) has `level v ≥` the number of incomplete steps before `s`. At an
incomplete step `s`, a node with `t v > s` did not run although a processor idled, so it was not ready: some
predecessor `u` has `t u ≥ s`, and `level u < level v`. -/
theorem incomplete_le_level {p T : ℕ} {t : Fin n → ℕ} (hG : IsGreedy G p T t) :
    ∀ (s : ℕ) (v : Fin n), s ≤ t v → incomplete p t s ≤ level G v := by
  intro s
  induction s with
  | zero =>
    intro v _
    have h := incomplete_zero p t
    omega
  | succ s ih =>
    intro v hv
    have h := incomplete_succ p t s
    by_cases hc : load t s < p
    · rw [ite_eq_left hc] at h
      rcases Nat.lt_or_ge (level G v) (incomplete p t (s + 1)) with hlt | hge
      · have hr : ∀ u, G.E u v → t u < s := by
          intro u hu
          rcases Nat.lt_or_ge (t u) s with h1 | h1
          · exact h1
          · have h2 := ih u h1
            have h3 := level_lt_of_edge G hu
            omega
        have h4 := hG.greedy s hc v hr
        omega
      · exact hge
    · rw [ite_eq_right hc] at h
      have h1 := ih v (by omega)
      omega

/-- **At most `D` incomplete steps** (unit 0 sec 3.2's proof, `I ≤ D`): the node `w` run at the last step bounds the
incomplete steps before it by its level, and `level w ≤ top = H − 1`. -/
theorem incomplete_le_H {p T : ℕ} {t : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T) :
    incomplete p t T ≤ H G := by
  obtain ⟨w, hw⟩ := hlast
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have h1 := incomplete_le_level G hG k w (by omega)
  have h2 := level_le_top G w
  have h3 := incomplete_succ_le p t k
  unfold H
  omega

/-! ### The greedy bound -/

/-- The step sizes sum to the number of nodes: every node runs at exactly one step `s < T`. -/
theorem sum_load {p T : ℕ} {t : Fin n → ℕ} (hS : IsSchedule G p T t) : (∑ r ∈ Finset.range T, load t r) = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := t) (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.range T) (fun v _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hS.step_lt v)))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- **Counting** (unit 0 sec 3.2's proof): before the makespan a complete step runs `p` nodes and an incomplete one
at least one, so `p · s ≤ (the nodes run before s) + (p − 1) · (the incomplete steps before s)`. -/
theorem counting {p T : ℕ} {t : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T) :
    ∀ s, s ≤ T → p * s ≤ (∑ r ∈ Finset.range s, load t r) + (p - 1) * incomplete p t s := by
  intro s
  induction s with
  | zero =>
    intro _
    omega
  | succ s ih =>
    intro hs
    have h1 := ih (by omega)
    have h2 := load_pos G hG hlast (show s < T by omega)
    have h3 : (∑ r ∈ Finset.range (s + 1), load t r) = (∑ r ∈ Finset.range s, load t r) + load t s :=
      Finset.sum_range_succ _ _
    have h4 : p * (s + 1) = p * s + p := by rw [Nat.mul_add, Nat.mul_one]
    have h5 := incomplete_succ p t s
    by_cases hc : load t s < p
    · rw [ite_eq_left hc] at h5
      have h6 : (p - 1) * incomplete p t (s + 1) = (p - 1) * incomplete p t s + (p - 1) := by
        rw [h5, Nat.mul_add, Nat.mul_one]
      omega
    · rw [ite_eq_right hc] at h5
      have h6 : (p - 1) * incomplete p t (s + 1) = (p - 1) * incomplete p t s := by
        rw [h5, Nat.add_zero]
      omega

/-- **The greedy bound** (unit 0 sec 3.2's Claim, `T ≤ (W − D)/p + D`, in naturals): a greedy schedule of makespan
`T` has `p · T ≤ n + (p − 1) · H`. -/
theorem greedy_bound {p T : ℕ} {t : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T) :
    p * T ≤ n + (p - 1) * H G := by
  have h1 := counting G hG hlast T (Nat.le_refl T)
  have h2 := sum_load G hG.sched
  have h3 := Nat.mul_le_mul_left (p - 1) (incomplete_le_H G hG hlast)
  omega

/-- **Within a factor `2 − 1/p`** (unit 0 sec 3.2, "this gives the factor 2", in the form of
`Schedule.level_within_two`): a greedy schedule of makespan `T` and any schedule of length `T'` have
`p · T ≤ p · T' + T' · (p − 1)`. -/
theorem greedy_within_two {p T T' : ℕ} {t t' : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T)
    (hS : IsSchedule G p T' t') : p * T ≤ p * T' + T' * (p - 1) := by
  obtain ⟨w, hw⟩ := hlast
  have hn : 0 < n := by
    have := w.isLt
    omega
  have h1 := greedy_bound G hG ⟨w, hw⟩
  have h2 := work_le_time G hS
  have h3 := Nat.mul_le_mul_left (p - 1) (depth_le_time G hS hn)
  have h4 : (p - 1) * T' = T' * (p - 1) := Nat.mul_comm _ _
  omega

/-- **Within a factor 2** (unit 0 sec 3.2, `T_p^greedy ≤ 2 T_p^*`; sec 3, "any greedy schedule is within a factor 2 of
optimal"): a greedy schedule of makespan `T` and any schedule of length `T'` have `T ≤ 2 · T'`. -/
theorem greedy_two_approx {p T T' : ℕ} {t t' : Fin n → ℕ} (hG : IsGreedy G p T t) (hlast : ∃ v, t v + 1 = T)
    (hS : IsSchedule G p T' t') : T ≤ 2 * T' := by
  have h1 := greedy_within_two G hG hlast hS
  obtain ⟨w, _⟩ := hlast
  have hp := one_le_procs G hG.sched w
  have h2 := Nat.mul_le_mul_left T' (Nat.sub_le p 1)
  have h3 : T' * p = p * T' := Nat.mul_comm _ _
  rcases Nat.lt_or_ge (T' + T') T with h | h
  · have h5 := Nat.mul_le_mul_left p (show T' + T' + 1 ≤ T by omega)
    have h6 : p * (T' + T' + 1) = p * T' + p * T' + p := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · omega

/-! ### Greedy is not optimal: the four-node DAG of unit 0 sec 3.2 -/

/-- A schedule and its greediness need only be checked at the steps `s < T`: no node runs at a later step. The bounded
quantifiers make the hypotheses decidable on concrete data. -/
theorem isGreedy_of_lt {p T : ℕ} {t : Fin n → ℕ} (hlt : ∀ v, t v < T) (hcard : ∀ s : Fin T, load t s.val ≤ p)
    (hedge : ∀ u v, G.E u v → t u < t v)
    (hgr : ∀ s : Fin T, load t s.val < p → ∀ v, (∀ u, G.E u v → t u < s.val) → t v ≤ s.val) :
    IsGreedy G p T t := by
  refine ⟨⟨hlt, fun s => ?_, hedge⟩, fun s hs v hv => ?_⟩
  · rcases Nat.lt_or_ge s T with h | h
    · exact hcard ⟨s, h⟩
    · have h0 := load_eq_zero hlt h
      show load t s ≤ p
      omega
  · rcases Nat.lt_or_ge s T with h | h
    · exact hgr ⟨s, h⟩ hs v hv
    · have h1 := hlt v
      omega

/-- Unit 0 sec 3.2's DAG of four unit operations: a chain `c₁ → c₂` (nodes 0 and 1) and two independent operations
`x, y` (nodes 2 and 3), so `W = 4` and `D = 2` (the chain); only `W` enters the proofs below. -/
def fourDAG : TopoDAG 4 where
  E u v := u.val = 0 ∧ v.val = 1
  dec u v := inferInstanceAs (Decidable (u.val = 0 ∧ v.val = 1))
  forward u v h := by
    obtain ⟨h1, h2⟩ := h
    show u.val < v.val
    omega

/-- The greedy schedule that runs `x, y` first (unit 0's steps 1, 2, 3 are steps 0, 1, 2 here): `x, y` at step 0,
`c₁` at step 1, `c₂` at step 2. -/
def slowSchedule (v : Fin 4) : ℕ :=
  match v.val with
  | 0 => 1
  | 1 => 2
  | _ => 0

/-- The greedy schedule that runs `c₁, x` first: `c₁, x` at step 0, `c₂, y` at step 1. -/
def fastSchedule (v : Fin 4) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

/-- Running `x, y` first is greedy on two processors, in 3 steps. -/
theorem slow_greedy : IsGreedy fourDAG 2 3 slowSchedule :=
  isGreedy_of_lt fourDAG (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)

/-- Running `c₁, x` first is greedy on two processors, in 2 steps. -/
theorem fast_greedy : IsGreedy fourDAG 2 2 fastSchedule :=
  isGreedy_of_lt fourDAG (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)

/-- **Greedy is not optimal** (unit 0 sec 3.2): on the four-node DAG at `p = 2`, the greedy schedule that runs `x, y`
first has makespan 3 (`c₂` runs at step 2), the greedy schedule that runs `c₁, x` first takes 2 steps, and no schedule
takes fewer than 2 (`W/p = 2`). The ratio is `3/2 = 2 − 1/p`, the case of equality in `greedy_within_two`. -/
theorem greedy_not_optimal :
    (IsGreedy fourDAG 2 3 slowSchedule ∧ ∃ v, slowSchedule v + 1 = 3) ∧
      IsGreedy fourDAG 2 2 fastSchedule ∧ ∀ (T : ℕ) (t : Fin 4 → ℕ), IsSchedule fourDAG 2 T t → 2 ≤ T :=
  ⟨⟨slow_greedy, 1, by decide⟩, fast_greedy, fun _ _ hS => by
    have := work_le_time fourDAG hS
    omega⟩

#print axioms load_eq_zero
#print axioms one_le_procs
#print axioms load_pos
#print axioms incomplete_zero
#print axioms incomplete_succ
#print axioms incomplete_succ_le
#print axioms incomplete_le_level
#print axioms incomplete_le_H
#print axioms sum_load
#print axioms counting
#print axioms greedy_bound
#print axioms greedy_within_two
#print axioms greedy_two_approx
#print axioms isGreedy_of_lt
#print axioms slow_greedy
#print axioms fast_greedy
#print axioms greedy_not_optimal

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy
