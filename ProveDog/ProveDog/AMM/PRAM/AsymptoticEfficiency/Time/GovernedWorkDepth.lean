/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic

/-!
# Governed work-depth: the price of oversight is depth

A plan is condensed into its acyclic graph of components; each node `v` is charged its work
`w v`, and each approval gate on a node its latency `lam v` (the time the node waits for an
approval). The longest path under work alone, `D`, is compared with the longest path under
work plus latency, `Dβ`.

We prove (i) and (ii) below over **any finite family of paths** `ps` (in the application, the
source-to-sink paths of the condensed plan), a path being the list of its nodes:

* (i)  `D ≤ Dβ`; `Dβ = D` when `lam ≡ 0`; `Dβ` is monotone in `lam`.
* (ii) if `π ∈ ps` attains `Dβ`, then `Dβ ≤ D + lat π`, with equality exactly when `π` is also longest under work
  alone; and some path attains `Dβ` whenever `ps` is nonempty.
* a worked example: two chains of work `5,5` and `1,1`, one gate of latency `20` on the second, give
  `D = 10`, `Dβ = 22`, excess `12 < 20`.

Scope: (iii), the greedy-schedule bound `Dβ ≤ T_p ≤ Dβ + T_1/p`, is not proved here. That
the family `ps` is exactly the set of paths of the condensed plan is the modelling step, not
proved.

Three layers: this is the
proof layer, split after the fact, so `legacy`. `lmax`, `work`, `gov`, `D`, `Dβ` and the worked example's `exW`, `exLam`, `exPaths` live in the Defs
layer, `ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth`, and the theorems below are
stated, with the same names and `sorry` bodies, in the Statements layer,
`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth`, which this module never imports.

The slice rewrite (delta 2) puts `lmax` on Mathlib's fold `l.foldr max ⊥`: `le_lmax` and
`lmax_le` become deprecated wrappers of `List.le_max_of_le` and `List.max_le_of_forall_le` (their arguments differ,
so they are not aliases), `lmax_mem` is derived from `List.foldr_max_of_ne_nil` and `List.maximum_mem`, and the
proofs below call Mathlib's lemmas directly.
-/

public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth

/-- A deprecated wrapper, not an alias: the type changed. `List.le_max_of_le` takes the
membership and a second bound `x ≤ a` (here `le_rfl`), so its arguments differ from `le_lmax`'s. -/
@[deprecated List.le_max_of_le (since := "2026-11-29")]
theorem le_lmax : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ lmax l :=
  fun h => List.le_max_of_le h le_rfl

/-- A deprecated wrapper, not an alias: the type changed. `List.max_le_of_forall_le` takes the
list and the bound explicitly, where `lmax_le` takes them implicitly. -/
@[deprecated List.max_le_of_forall_le (since := "2026-11-29")]
theorem lmax_le : ∀ {l : List ℕ} {b : ℕ}, (∀ x ∈ l, x ≤ b) → lmax l ≤ b :=
  fun {l b} h => List.max_le_of_forall_le l b h

theorem lmax_mem : ∀ {l : List ℕ}, l ≠ [] → lmax l ∈ l :=
  fun h => List.maximum_mem (List.foldr_max_of_ne_nil h).symm

variable {α : Type} (w lam : α → ℕ)

theorem gov_eq (π : List α) : gov w lam π = work w π + work lam π := by
  induction π with
  | nil => simp [gov, work]
  | cons a t ih =>
    simp only [gov, work, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem work_le_D {ps : List (List α)} {π : List α} (h : π ∈ ps) : work w π ≤ D w ps :=
  List.le_max_of_le (List.mem_map_of_mem h) le_rfl

theorem gov_le_Dβ {ps : List (List α)} {π : List α} (h : π ∈ ps) : gov w lam π ≤ Dβ w lam ps :=
  List.le_max_of_le (List.mem_map_of_mem h) le_rfl

/-- **(i)** Oversight never makes work shallower: `D ≤ Dβ`. -/
theorem depth_le_governed (ps : List (List α)) : D w ps ≤ Dβ w lam ps := by
  unfold D Dβ lmax
  refine List.max_le_of_forall_le _ _ fun x hx => ?_
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by rw [gov_eq]; omega) (gov_le_Dβ w lam hπ)

/-- **(i)** With no gate latency the two depths agree. -/
theorem governed_eq_of_zero (ps : List (List α)) (h0 : ∀ v, lam v = 0) : Dβ w lam ps = D w ps := by
  have : (gov w lam) = work w := by
    funext π; rw [gov_eq]
    have : work lam π = 0 := by
      unfold work; induction π with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.sum_cons, h0 a, Nat.zero_add]; exact ih
    omega
  simp [Dβ, D, this]

theorem work_mono (f g : α → ℕ) (hle : ∀ v, f v ≤ g v) : ∀ π : List α, work f π ≤ work g π
  | [] => le_refl _
  | a :: t => by
    simp only [work, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a) (work_mono f g hle t)

/-- **(i)** The governed depth is monotone in the latencies. -/
theorem governed_mono (lam' : α → ℕ) (hle : ∀ v, lam v ≤ lam' v) (ps : List (List α)) :
    Dβ w lam ps ≤ Dβ w lam' ps := by
  unfold Dβ lmax
  refine List.max_le_of_forall_le _ _ fun x hx => ?_
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hx
  have hpath : gov w lam π ≤ gov w lam' π := by
    rw [gov_eq, gov_eq]
    have hw := work_mono lam lam' hle π
    omega
  exact le_trans hpath (gov_le_Dβ w lam' hπ)

/-- **(ii)** Some path attains the governed depth (for a nonempty family). -/
theorem governed_critical_attained (ps : List (List α)) (hne : ps ≠ []) :
    ∃ π ∈ ps, gov w lam π = Dβ w lam ps := by
  have hm := lmax_mem (l := ps.map (gov w lam)) (by simpa using hne)
  obtain ⟨π, hπ, he⟩ := List.mem_map.mp hm
  exact ⟨π, hπ, he⟩

/-- **(ii)** The price of oversight is at most the latencies on a governed critical path. -/
theorem governed_excess_le (ps : List (List α)) (π : List α) (hπ : π ∈ ps)
    (hcrit : gov w lam π = Dβ w lam ps) : Dβ w lam ps ≤ D w ps + work lam π := by
  have := work_le_D w hπ
  rw [← hcrit, gov_eq]; omega

/-- **(ii)** Equality holds exactly when the governed critical path is also longest under work alone. -/
theorem governed_excess_eq_iff (ps : List (List α)) (π : List α) (hπ : π ∈ ps)
    (hcrit : gov w lam π = Dβ w lam ps) :
    Dβ w lam ps = D w ps + work lam π ↔ work w π = D w ps := by
  have := work_le_D w hπ
  rw [← hcrit, gov_eq]; omega

/-! ### A worked example -/

theorem example_shift :
    D exW exPaths = 10 ∧ Dβ exW exLam exPaths = 22 ∧ work exLam [2, 3] = 20 ∧
      Dβ exW exLam exPaths - D exW exPaths = 12 := by
  simp only [D, Dβ, lmax, Nat.bot_eq_zero]
  decide

#print axioms depth_le_governed
#print axioms governed_eq_of_zero
#print axioms governed_mono
#print axioms governed_critical_attained
#print axioms governed_excess_le
#print axioms governed_excess_eq_iff
#print axioms example_shift
#print axioms le_lmax
#print axioms lmax_le
#print axioms lmax_mem
#print axioms gov_eq
#print axioms work_le_D
#print axioms gov_le_Dβ
#print axioms work_mono

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
