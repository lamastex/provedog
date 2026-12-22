/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The approximation error of the histogram operator: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox (three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramApprox`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramApprox` (in the v4.32 development). The one definition,
the cell average `cellAvg` (the integral of `g` over the cell `A` divided by `ν(A)`), is moved here verbatim,
`noncomputable` as the source marks it, from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module
namespace `ProveDog.DecisionTheory.VC.HistogramApprox`. It duplicates Mathlib's set average `⨍ y in A, g y ∂ν` (equal by
a compiled transfer through `MeasureTheory.setAverage_eq`); it is kept as it is here, and the bridge to `⨍` is a later
step. The source's `variable` line is kept, so `cellAvg` takes the source's binders in the source's order; of the
source's `open` lines, its body needs only `MeasureTheory` (for `Measure` and the set integral).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.HistogramApprox

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The average of `g` on a cell `A`: `(∫_A g dν) / ν(A)`. -/
noncomputable def cellAvg (A : Set X) (g : X → ℝ) : ℝ := (∫ y in A, g y ∂ν) / (ν A).toReal

end ProveDog.DecisionTheory.VC.HistogramApprox
