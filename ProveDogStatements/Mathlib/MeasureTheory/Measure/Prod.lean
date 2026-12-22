/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The marginals of a product measure on a preimage: the statements (the Statements layer)

Map home: ProveDog.Mathlib.MeasureTheory.Measure.Prod. Of the three layers (definitions, statements,
proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME
name and statement and a `sorry` body. The module has no definition, so it has no Defs layer: this
file imports only Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side.

Split from `ProveDog.DecisionTheory.VC.GhostSwap` of the v4.32 development. The declarations move
from the shared namespace `ProveDog.DecisionTheory.VC` to Mathlib's `MeasureTheory`; the statements
are unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace MeasureTheory

/-- The first factor of a product of probability measures carries the first marginal. -/
lemma prod_preimage_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] (K : Set α) :
    (μ.prod ν) (Prod.fst ⁻¹' K) = μ K := by
  sorry

/-- The second factor of a product of probability measures carries the second marginal. -/
lemma prod_preimage_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (K : Set β) :
    (μ.prod ν) (Prod.snd ⁻¹' K) = ν K := by
  sorry

end MeasureTheory
