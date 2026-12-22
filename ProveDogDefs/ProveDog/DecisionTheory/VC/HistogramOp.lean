/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The histogram operator: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramOp (all three declarations are ours, and none is proposed
upstream; three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramOp`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.VC.HistogramOp`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramOp` (in the v4.32 development). The one definition, the
histogram operator `histOp` (the cell averages of `g` on the cells `A`), is moved here verbatim, `noncomputable` as the
source marks it, from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramOp`. Its body calls the histogram `histo`, now
`ProveDog.DecisionTheory.VC.HistogramDev.histo`, whose Defs layer this file imports and whose namespace it opens. The
source's `variable` line is kept, so `histOp` takes the source's binders in the source's order; of the source's `open`
lines, its body needs only `MeasureTheory` (for `Measure` and the set integral).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.HistogramOp

open MeasureTheory
open ProveDog.DecisionTheory.VC.HistogramDev

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The histogram operator: the cell averages of `g` on the cells `A`. -/
noncomputable def histOp {m : ℕ} (A : Fin m → Set X) (g : X → ℝ) : X → ℝ :=
  histo ν A (fun k => ∫ y in A k, g y ∂ν)

end ProveDog.DecisionTheory.VC.HistogramOp
