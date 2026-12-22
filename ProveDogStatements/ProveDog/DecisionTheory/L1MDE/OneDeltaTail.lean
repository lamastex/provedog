/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Complex.Exponential

/-!
# Prop-OneDelta's tail, Hoeffding proved: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail (`empDev_tail` may go upstream with EmpiricalHoeffding's
PR, but the module stays whole at its home; the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers (its own, for `empDev`, which re-exports EmpiricalHoeffding's; and OneDelta's, for
`yatClass` and `devOn`) and Mathlib, never a proof module, and it is never imported together with the proof module.
It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the
proof module its solution side. Its Mathlib imports are among the proof module's, which imports these and more (its
tactic files and five algebra and cast files), so each statement elaborates here as it does there.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDeltaTail`, written after the proofs. The two
theorems move from `L1MDE.OneDeltaTail` to the namespace `ProveDog.DecisionTheory.L1MDE.OneDeltaTail`; their
statements are otherwise the source's, with OneDelta's `yatClass` and `devOn` written in full,
`ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass` and `ProveDog.DecisionTheory.L1MDE.OneDelta.devOn` (the same
constants the source reached as `OneDelta.yatClass` and `OneDelta.devOn` through the v4.32 development's shared
`L1MDE` namespace).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaTail

open MeasureTheory
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- **Hoeffding for the empirical measure of one set.** For a measurable `C` and `m > 0` i.i.d. points from `P`,
`P^m {eps < |cnt C x / m - P(C)|} <= 2 exp(-2 m eps^2)`. -/
theorem empDev_tail {C : Set X} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m => P) {x | ε < empDev P C x}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * m * ε ^ 2)) := by
  sorry

/-- **Prop-OneDelta's tail, Hoeffding proved.** Let `T` be a finite set of states whose Yatracos sets
`toSet (yat θ θ')` are measurable, and let `x` be `m > 0` i.i.d. points from `P`. The deviation of the empirical
measure from `P` over the Yatracos class of `T` exceeds `eps` with probability at most `|T|^2 * 2 exp(-2 m eps^2)`.
With `T` the backtrack path `P` (fixed by the training points) and `m = phi n` validation points, this is
`P{Delta_P > eps} <= 2 |P|^2 exp(-2 phi n eps^2)`. -/
theorem tail_hoeffding {S α : Type*} [DecidableEq α] (yat : S → S → α) (toSet : α → Set X) (T : Finset S)
    (hmeas : ∀ A ∈ ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass yat T, MeasurableSet (toSet A)) {m : ℕ}
    (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m => P)
        {x | ε < ProveDog.DecisionTheory.L1MDE.OneDelta.devOn (fun A => empDev P (toSet A) x)
          (ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass yat T)}
      ≤ (T.card ^ 2) • ENNReal.ofReal (2 * Real.exp (-2 * m * ε ^ 2)) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.OneDeltaTail
