/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Inequality
public import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The Vapnik-Chervonenkis inequality: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Inequality (with SignCube it is the
`ProveDog.Cslib.MachineLearning.PACLearning.VCInequality` PR set, and it becomes a one-line re-export once that PR is
accepted; three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers and Mathlib, never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's (less its tactic files), and the source's `variable` and `open` lines, `open scoped
Classical` among them, are kept, so each statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.Inequality` (in the v4.32 development). The declarations move from
the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.Inequality`;
the statements are otherwise unchanged. The names they use from the closure (`cnt`, `signSum`, `swapAt`, `traces`,
`shatterCoeff`, `VCDimLE`) now live in the per-module namespaces of `EmpiricalHoeffding`, `SignCube` and `Trace`, opened
below, and in Mathlib's `MeasureTheory` (`swapAt`), opened as before.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Inequality

open MeasureTheory Finset Real
open scoped Classical
open scoped ENNReal
open ProveDog.DecisionTheory.VC.SignCube ProveDog.DecisionTheory.VC.Trace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] (A : ι → Set X)

/-- For a measurable set `C`, the count `cnt C x` of the sample points in `C` is a measurable function of the sample
`x` of `n` points. -/
lemma measurable_cnt {n : ℕ} {C : Set X} (hC : MeasurableSet C) :
    Measurable (fun x : Fin n → X => cnt C x) := by
  sorry

/-- For a measurable set `C` and signs `σ`, the signed sum of the indicators of `C` at the sample points,
`signSum (fun j => 1_C (x j)) σ = ∑ j, 1_C (x j) sgn (σ j)`, is a measurable function of the sample `x` of `n`
points. -/
lemma measurable_signSum_ind {n : ℕ} {C : Set X} (hC : MeasurableSet C) (σ : Fin n → Bool) :
    Measurable (fun x : Fin n → X => signSum (fun j => C.indicator (1 : X → ℝ) (x j)) σ) := by
  sorry

/-- For a probability measure `P` and a countable family `A` of measurable sets, the deviation event
`devEvent P A n ε` (the samples `x` of `n` points with `n ε < |cnt (A i) x - n P(A i)|` for some `i`) is measurable,
for every `n` and every `ε`. -/
lemma measurableSet_devEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) :
    MeasurableSet (devEvent P A n ε) := by
  sorry

/-- For a countable family `A` of measurable sets, the ghost event `ghostEvent A n ε` (the pairs `(x, x')` of samples
of `n` points with `n ε / 2 < |cnt (A i) x - cnt (A i) x'|` for some `i`) is measurable, for every `n` and every `ε`.
-/
lemma measurableSet_ghostEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) :
    MeasurableSet (ghostEvent A n ε) := by
  sorry

/-- For a countable family `A` of measurable sets and signs `σ`, the sign event `signEvent A n ε σ` (the samples `x`
of `n` points with `n ε / 4 < |∑ j, 1_{A i} (x j) sgn (σ j)|` for some `i`) is measurable, for every `n` and every
`ε`. -/
lemma measurableSet_signEvent (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (ε : ℝ) (σ : Fin n → Bool) :
    MeasurableSet (signEvent A n ε σ) := by
  sorry

/-- The swapped count difference is a difference of two one-sample signed sums. -/
lemma cnt_swapAt_sub {n : ℕ} (C : Set X) (σ : Fin n → Bool) (z : (Fin n → X) × (Fin n → X)) :
    cnt C (swapAt σ z).1 - cnt C (swapAt σ z).2
      = signSum (fun j => C.indicator (1 : X → ℝ) (z.1 j)) σ
        - signSum (fun j => C.indicator (1 : X → ℝ) (z.2 j)) σ := by
  sorry

/-- **The VC inequality** (Devroye, Gyorfi and Lugosi 1996, Theorem 12.5), with `S` any bound on the
number of traces of the class on `n` points. -/
theorem vc_inequality (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) (S : ℕ)
    (hS : ∀ x : Fin n → X, (traces (Set.range A) x).card ≤ S) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * S * exp (-(n * ε ^ 2) / 32)) := by
  sorry

/-- **The VC inequality with the shatter coefficient.** -/
theorem vc_inequality_shatterCoeff (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * shatterCoeff (Set.range A) n * exp (-(n * ε ^ 2) / 32)) := by
  sorry

/-- **The VC inequality for a class of VC dimension at most `d`** (with Sauer-Shelah): the
probability is at most `8 (∑ k ≤ d, n choose k) exp (-n ε^2 / 32)`. -/
theorem vc_inequality_vcDim (hA : ∀ i, MeasurableSet (A i)) {d : ℕ} (hd : VCDimLE (Set.range A) d)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (devEvent P A n ε)
      ≤ ENNReal.ofReal (8 * (∑ k ∈ Finset.Iic d, n.choose k : ℕ) * exp (-(n * ε ^ 2) / 32)) := by
  sorry

end ProveDog.DecisionTheory.VC.Inequality
