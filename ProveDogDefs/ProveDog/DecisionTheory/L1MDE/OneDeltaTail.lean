/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Prop-OneDelta's tail, Hoeffding proved: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail (`empDev_tail` may go upstream with EmpiricalHoeffding's
PR, but the module stays whole at its home; the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTail`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail`). It holds no theorem.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDeltaTail`. The one definition, `empDev` (the
deviation of the empirical measure of a sample from `P` on one set), is moved here with the source's section
variables, into the namespace `ProveDog.DecisionTheory.L1MDE.OneDeltaTail`. Its body uses no theorem of the module. It
names the empirical count `cnt`, which now sits in EmpiricalHoeffding's own namespace,
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding` (the source reached it as `VC.cnt` through the shared namespace
`ProveDog.DecisionTheory`), so this layer imports EmpiricalHoeffding's Defs layer and opens that namespace. The Mathlib
file is the one the variables need (`IsProbabilityMeasure`, with `Measure` and `ENNReal.toReal`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaTail

open MeasureTheory
open ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

/-- The deviation of the empirical measure of the sample `x` of `m` points from `P` on the set `C`:
`|cnt C x / m - P(C)|`. -/
noncomputable def empDev {m : ℕ} (C : Set X) (x : Fin m → X) : ℝ := |cnt C x / m - (P C).toReal|

end ProveDog.DecisionTheory.L1MDE.OneDeltaTail
