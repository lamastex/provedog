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
# Governed work-depth: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement here is `legacy`, never
`pre-registered`. The slice rewrite (delta 2) makes it a Lean module; no statement changes.
-/

public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth

theorem le_lmax : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ lmax l := by
  sorry

theorem lmax_le : ∀ {l : List ℕ} {b : ℕ}, (∀ x ∈ l, x ≤ b) → lmax l ≤ b := by
  sorry

theorem lmax_mem : ∀ {l : List ℕ}, l ≠ [] → lmax l ∈ l := by
  sorry

variable {α : Type} (w lam : α → ℕ)

theorem gov_eq (π : List α) : gov w lam π = work w π + work lam π := by
  sorry

theorem work_le_D {ps : List (List α)} {π : List α} (h : π ∈ ps) : work w π ≤ D w ps := by
  sorry

theorem gov_le_Dβ {ps : List (List α)} {π : List α} (h : π ∈ ps) : gov w lam π ≤ Dβ w lam ps := by
  sorry

/-- **(i)** Oversight never makes work shallower: `D ≤ Dβ`. -/
theorem depth_le_governed (ps : List (List α)) : D w ps ≤ Dβ w lam ps := by
  sorry

/-- **(i)** With no gate latency the two depths agree. -/
theorem governed_eq_of_zero (ps : List (List α)) (h0 : ∀ v, lam v = 0) : Dβ w lam ps = D w ps := by
  sorry

theorem work_mono (f g : α → ℕ) (hle : ∀ v, f v ≤ g v) : ∀ π : List α, work f π ≤ work g π := by
  sorry

/-- **(i)** The governed depth is monotone in the latencies. -/
theorem governed_mono (lam' : α → ℕ) (hle : ∀ v, lam v ≤ lam' v) (ps : List (List α)) :
    Dβ w lam ps ≤ Dβ w lam' ps := by
  sorry

/-- **(ii)** Some path attains the governed depth (for a nonempty family). -/
theorem governed_critical_attained (ps : List (List α)) (hne : ps ≠ []) :
    ∃ π ∈ ps, gov w lam π = Dβ w lam ps := by
  sorry

/-- **(ii)** The price of oversight is at most the latencies on a governed critical path. -/
theorem governed_excess_le (ps : List (List α)) (π : List α) (hπ : π ∈ ps)
    (hcrit : gov w lam π = Dβ w lam ps) : Dβ w lam ps ≤ D w ps + work lam π := by
  sorry

/-- **(ii)** Equality holds exactly when the governed critical path is also longest under work alone. -/
theorem governed_excess_eq_iff (ps : List (List α)) (π : List α) (hπ : π ∈ ps)
    (hcrit : gov w lam π = Dβ w lam ps) :
    Dβ w lam ps = D w ps + work lam π ↔ work w π = D w ps := by
  sorry

/-! ### A worked example -/

theorem example_shift :
    D exW exPaths = 10 ∧ Dβ exW exLam exPaths = 22 ∧ work exLam [2, 3] = 20 ∧
      Dβ exW exLam exPaths - D exW exPaths = 12 := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
