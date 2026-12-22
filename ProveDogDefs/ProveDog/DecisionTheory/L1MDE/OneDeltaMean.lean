/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Prop-OneDelta's expectation bound: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean (`hasSubgaussianMGF_sum_pi`, `hasSubgaussianMGF_cnt_sub`
and `hasSubgaussianMGF_sub_cnt` belong upstream with EmpiricalHoeffding's PR, but the module stays whole here; the
three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted,
imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaMean`) and the proof
layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean`). It holds no theorem.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDeltaMean`. The two definitions, `cpi` (the
sub-Gaussian parameter `m / 4` of a sum of `m` independent variables with parameter `1/4` each) and `sdev` (the signed
deviation of the count of a set from its mean), are moved here in source order, `sdev` with the source's section
variables, into the namespace `ProveDog.DecisionTheory.L1MDE.OneDeltaMean`. Neither body uses a theorem of the module.
`sdev` names the empirical count `cnt`, which now sits in EmpiricalHoeffding's own namespace,
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding` (the source reached it as `VC.cnt` through the shared namespace
`ProveDog.DecisionTheory`), so this layer imports EmpiricalHoeffding's Defs layer and opens that namespace; the body is
otherwise the source's. The Mathlib files are the ones the bodies and the variables use: `ℝ≥0` and its field
structure, finite sums, and `IsProbabilityMeasure` (with `Measure` and `ENNReal.toReal`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaMean

open MeasureTheory
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding
open scoped NNReal

/-- The sub-Gaussian parameter of a sum of `m` independent variables with parameter `1/4` each. -/
noncomputable def cpi (m : ℕ) : ℝ≥0 := ∑ _j : Fin m, (1 / 4 : ℝ≥0)

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- The signed deviation of the count of `toSet A` on `m` points from `m P(toSet A)`: `+` for `b = true`, `-` for
`b = false`, at the index `i = (A, b)`. -/
noncomputable def sdev {α : Type*} (toSet : α → Set X) (m : ℕ) (i : α × Bool) (x : Fin m → X) : ℝ :=
  cond i.2 (cnt (toSet i.1) x - m * (P (toSet i.1)).toReal)
    (m * (P (toSet i.1)).toReal - cnt (toSet i.1) x)

end ProveDog.DecisionTheory.L1MDE.OneDeltaMean
