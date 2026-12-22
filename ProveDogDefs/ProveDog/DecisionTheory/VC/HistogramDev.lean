/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The estimation error of a histogram: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramDev (all ten declarations are ours, and no histogram PR is
proposed upstream; three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramDev`) and
the proof layer (`ProveDog.ProveDog.DecisionTheory.VC.HistogramDev`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramDev` (in the v4.32 development). The one definition, the
histogram `histo` on the cells `A` with cell masses `c`, is moved here verbatim, `noncomputable` as the source marks it,
from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramDev`. Of the source's `variable` lines, the first is kept, which holds all the
binders `histo` takes, so it takes the source's binders in the source's order; of the source's `open` lines, its body
needs only `MeasureTheory` (for `Measure`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.HistogramDev

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The histogram on the cells `A` with cell masses `c`: `∑ k, c k / ν(A k) · 1_{A k}`. -/
noncomputable def histo {m : ℕ} (A : Fin m → Set X) (c : Fin m → ℝ) (y : X) : ℝ :=
  ∑ k, (A k).indicator (fun _ => c k / (ν (A k)).toReal) y

end ProveDog.DecisionTheory.VC.HistogramDev
