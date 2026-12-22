/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Prop-OneDelta's expectation bound: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean (`hasSubgaussianMGF_sum_pi`, `hasSubgaussianMGF_cnt_sub`
and `hasSubgaussianMGF_sub_cnt` belong upstream with EmpiricalHoeffding's PR, but the module stays whole here; the
three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof
module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, for `cpi` and
`sdev`, which re-exports EmpiricalHoeffding's, for `cnt`; OneDeltaTail's, for `empDev`; and OneDelta's, for
`yatClass` and `devOn`) and Mathlib, never a proof module, and it is never imported together with the proof module.
It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the
proof module its solution side. Its Mathlib imports are the proof module's non-tactic Mathlib imports, so each
statement elaborates here as it does there.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDeltaMean`, written after the proofs. The
seven theorems move from `L1MDE.OneDeltaMean` to the namespace `ProveDog.DecisionTheory.L1MDE.OneDeltaMean`; their
statements are otherwise the source's. The empirical count, which the source wrote `VC.cnt` through the shared
namespace `ProveDog.DecisionTheory`, is written `cnt`: it now sits in EmpiricalHoeffding's own namespace,
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`, which this file opens. OneDelta's `devOn` and `yatClass` and
OneDeltaTail's `empDev` keep the source's sibling forms `OneDelta.devOn`, `OneDelta.yatClass` and
`OneDeltaTail.empDev`, which name `ProveDog.DecisionTheory.L1MDE.OneDelta.*` and
`ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev` from this namespace.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaMean

open MeasureTheory ProbabilityTheory
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding
open scoped NNReal

/-- The sub-Gaussian parameter of `m` independent variables with parameter `1/4` each is `m / 4`. -/
lemma coe_cpi (m : ℕ) : (cpi m : ℝ) = m / 4 := by
  sorry

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- **An i.i.d. sum is sub-Gaussian.** If `g` is measurable with values in `[a, a + 1]` and mean zero under `P`, then
`F x = sum_j g (x j)` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sum_pi (g : X → ℝ) (hg : Measurable g) (a : ℝ) (hga : ∀ y, g y ∈ Set.Icc a (a + 1))
    (h0 : ∫ y, g y ∂P = 0) (m : ℕ) (F : (Fin m → X) → ℝ) (hF : ∀ x, F x = ∑ j, g (x j)) :
    HasSubgaussianMGF F (cpi m) (Measure.pi fun _ : Fin m => P) := by
  sorry

/-- The centred count `cnt C x - m P(C)` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_cnt_sub {C : Set X} (hC : MeasurableSet C) (m : ℕ) :
    HasSubgaussianMGF (fun x : Fin m → X => cnt C x - m * (P C).toReal) (cpi m)
      (Measure.pi fun _ : Fin m => P) := by
  sorry

/-- The reversed centred count `m P(C) - cnt C x` has a sub-Gaussian MGF with parameter `cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sub_cnt {C : Set X} (hC : MeasurableSet C) (m : ℕ) :
    HasSubgaussianMGF (fun x : Fin m → X => m * (P C).toReal - cnt C x) (cpi m)
      (Measure.pi fun _ : Fin m => P) := by
  sorry

/-- Each signed deviation `sdev P toSet m (A, b)` of a measurable set `toSet A` has a sub-Gaussian MGF with parameter
`cpi m` under `P^m`. -/
lemma hasSubgaussianMGF_sdev {α : Type*} (toSet : α → Set X) (m : ℕ) (i : α × Bool)
    (hA : MeasurableSet (toSet i.1)) :
    HasSubgaussianMGF (sdev P toSet m i) (cpi m) (Measure.pi fun _ : Fin m => P) := by
  sorry

/-- **The mean deviation over a finite class.** For a nonempty finite class `D` of measurable sets and `m > 0` i.i.d.
points from `P`, the mean of the largest deviation `max_{A ∈ D} |cnt A x / m - P(A)|` is at most
`sqrt(log(2 |D|) / (2 m))`. -/
theorem integral_devOn_le {α : Type*} [DecidableEq α] (toSet : α → Set X) (D : Finset α) (hD : D.Nonempty)
    (hmeas : ∀ A ∈ D, MeasurableSet (toSet A)) {m : ℕ} (hm : 0 < m) :
    ∫ x, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) D ∂(Measure.pi fun _ : Fin m => P)
      ≤ Real.sqrt (Real.log (2 * D.card) / (2 * m)) := by
  sorry

/-- **Prop-OneDelta's expectation bound.** Let `T` be a nonempty finite set of states whose Yatracos sets
`toSet (yat θ θ')` are measurable, and let `x` be `m > 0` i.i.d. points from `P`. The mean deviation of the empirical
measure from `P` over the Yatracos class of `T` is at most `sqrt(log(2 |T|^2) / (2 m))`. With `T` the backtrack path
`P` (fixed by the training points) and `m = phi n` validation points, this is `E Delta_P <= sqrt(log(2 |P|^2) /
(2 phi n))`. -/
theorem expect_le {S α : Type*} [DecidableEq α] (yat : S → S → α) (toSet : α → Set X) (T : Finset S)
    (hT : T.Nonempty) (hmeas : ∀ A ∈ OneDelta.yatClass yat T, MeasurableSet (toSet A)) {m : ℕ} (hm : 0 < m) :
    ∫ x, OneDelta.devOn (fun A => OneDeltaTail.empDev P (toSet A) x) (OneDelta.yatClass yat T)
        ∂(Measure.pi fun _ : Fin m => P)
      ≤ Real.sqrt (Real.log (2 * T.card ^ 2) / (2 * m)) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.OneDeltaMean
