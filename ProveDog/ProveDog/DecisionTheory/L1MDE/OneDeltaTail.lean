/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Prop-OneDelta's tail, Hoeffding proved: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail. Of the three layers (definitions, statements, proofs), this is the proof
layer. The one definition, `empDev`, lives in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTail`, which this module never imports. It imports the
Statements layer's own Defs layers (its own, for `empDev`; OneDelta's, for `yatClass` and `devOn`) and its two Mathlib
files; EmpiricalHoeffding's Defs layer (for `cnt`) and proof module (for its frozen theorem `measure_abs_cnt_sub_ge_le`)
and OneDelta's proof module (for its frozen theorem `tail_le`), both theorems cited by their full names, never
re-proved; five narrow Mathlib files for the order, absolute-value, division and cast lemmas the proofs name; and three
Mathlib tactic files, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp` and `Mathlib.Tactic.Ring`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/OneDeltaTail.lean`
(namespace `IasCert.L1MDE.OneDeltaTail`), with `IasCert.L1MDE.OneDelta` read as the release's
`ProveDog.DecisionTheory.L1MDE.OneDelta` and `ProveDog.DecisionTheory.VC` (EmpiricalHoeffding's `cnt` and
`measure_abs_cnt_sub_ge_le`) as `ProveDog.DecisionTheory.VC.EmpiricalHoeffding`. The two theorems are in the namespace
`ProveDog.DecisionTheory.L1MDE.OneDeltaTail`, with the Statements' `open` and `variable` lines. Every hypothesis is the
statement's own; there is no private helper. Where a proof departs from the source's:
- `empDev` moved to the Defs layer. The source's `open MeasureTheory ProbabilityTheory ProveDog.DecisionTheory` becomes
  the Statements' two opens (`MeasureTheory`, and EmpiricalHoeffding's namespace, through which the source's `VC.cnt`
  is `cnt`). The source's two `#print axioms` lines (inside the namespace) become one per theorem after `end`, by full
  name.
- `VC.measure_abs_cnt_sub_ge_le` (`empDev_tail`) and `OneDelta.tail_le` (`tail_hoeffding`) are cited by their full
  release names, `ProveDog.DecisionTheory.VC.EmpiricalHoeffding.measure_abs_cnt_sub_ge_le` and
  `ProveDog.DecisionTheory.L1MDE.OneDelta.tail_le`.
- `tail_hoeffding`, a term in the source, is a tactic proof whose `first` keeps the source's term first.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `empDev_tail`'s `hsub` (`simp only [Set.mem_setOf_eq, empDev]` against `change` and `show`; `key`'s
  `field_simp; ring` and `field_simp`, each now closed by `done`, against `div_eq_iff` with `ring`; the closing `rw`
  with `abs_mul` and `abs_of_pos` then `mul_lt_mul_of_pos_left`, against a case split by `le_abs` with
  `mul_le_mul_of_nonneg_left` and `linarith`); `tail_hoeffding` (the source's term against the same term with `μ`,
  the sample's type and the bound `B` given explicitly).
- Two names are confirmed only at the v4.32 Mathlib (no green release module uses them): `abs_mul` and
  `mul_lt_mul_of_pos_left`. Each stands only in the first alternative of a `first` whose second alternative names
  neither. Every other outside name is used by a green release module: `Nat.cast_pos`, `LT.lt.ne'`, `div_eq_iff`,
  `mul_nonneg` (`ProbabilityTheory`'s SubGaussian port); `measure_mono`, `Set.mem_setOf_eq`, `le_abs`
  (EmpiricalHoeffding); `abs_of_pos` (CertifiedSearch); `mul_le_mul_of_nonneg_left` (SignCube); and the tactics
  `field_simp`, `ring` and `linarith` (CertifiedSearch, SignCube).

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
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
  have hsub : {x : Fin m → X | ε < empDev P C x}
      ⊆ {x | (m : ℝ) * ε ≤ |cnt C x - m * (P C).toReal|} := by
    intro x hx
    first
    | simp only [Set.mem_setOf_eq, empDev] at hx ⊢
    | (change ε < |cnt C x / m - (P C).toReal| at hx
       show (m : ℝ) * ε ≤ |cnt C x - m * (P C).toReal|)
    have key : cnt C x - m * (P C).toReal = m * (cnt C x / m - (P C).toReal) := by
      first
      | (field_simp; ring; done)
      | (field_simp; done)
      | (have hq : cnt C x = cnt C x / m * m := (div_eq_iff hm0).mp rfl
         calc cnt C x - m * (P C).toReal = cnt C x / m * m - m * (P C).toReal := by rw [← hq]
           _ = m * (cnt C x / m - (P C).toReal) := by ring)
    first
    | (rw [key, abs_mul, abs_of_pos hm']
       exact (mul_lt_mul_of_pos_left hx hm').le)
    | (rw [key]
       rcases le_abs.mp hx.le with h | h
       · exact le_abs.mpr (Or.inl (mul_le_mul_of_nonneg_left h hm'.le))
       · have h2 := mul_le_mul_of_nonneg_left h hm'.le
         exact le_abs.mpr (Or.inr (by linarith)))
  calc (Measure.pi fun _ : Fin m => P) {x | ε < empDev P C x}
      ≤ (Measure.pi fun _ : Fin m => P) {x | (m : ℝ) * ε ≤ |cnt C x - m * (P C).toReal|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * (m * ε) ^ 2 / m)) :=
        ProveDog.DecisionTheory.VC.EmpiricalHoeffding.measure_abs_cnt_sub_ge_le P hC m (mul_nonneg hm'.le hε)
    _ = ENNReal.ofReal (2 * Real.exp (-2 * m * ε ^ 2)) := by
        rw [show -2 * ((m : ℝ) * ε) ^ 2 / m = -2 * m * ε ^ 2 by
          rw [div_eq_iff hm0]
          ring]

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
  first
  | exact ProveDog.DecisionTheory.L1MDE.OneDelta.tail_le yat T (fun A x => empDev P (toSet A) x) hε _
        (fun A hA => empDev_tail P (hmeas A hA) hm hε)
  | exact ProveDog.DecisionTheory.L1MDE.OneDelta.tail_le (μ := Measure.pi fun _ : Fin m => P) yat T
        (fun A (x : Fin m → X) => empDev P (toSet A) x) hε (ENNReal.ofReal (2 * Real.exp (-2 * m * ε ^ 2)))
        (fun A hA => empDev_tail P (hmeas A hA) hm hε)

end ProveDog.DecisionTheory.L1MDE.OneDeltaTail

#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev_tail
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTail.tail_hoeffding
