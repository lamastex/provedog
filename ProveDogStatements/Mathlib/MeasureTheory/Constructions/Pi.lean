/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exchangeability of a sample and its ghost: the statements (the Statements layer)

Map home: ProveDog.Mathlib.MeasureTheory.Constructions.Pi. Of the three layers (definitions,
statements, proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with
the SAME name and statement and a `sorry` body. It imports only the Defs layer and Mathlib, never
the proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module
its solution side.

Split from `ProveDog.DecisionTheory.VC.GhostSwap` of the v4.32 development. The declarations move
from the shared namespace `ProveDog.DecisionTheory.VC` to Mathlib's `MeasureTheory`; the statements
are unchanged. The upstream PR states the swap over any finite index type and any sigma-finite law;
this file does not.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Exchangeability.** Every coordinate swap preserves the law of the sample and its ghost. -/
theorem measurePreserving_swapAt (P : Measure X) [IsProbabilityMeasure P] {n : ℕ}
    (σ : Fin n → Bool) :
    MeasurePreserving (swapAt σ)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  sorry

end MeasureTheory
