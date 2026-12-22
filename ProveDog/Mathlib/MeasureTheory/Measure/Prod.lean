/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The marginals of a product measure on a preimage: the proofs (the proof layer)

Map home: ProveDog.Mathlib.MeasureTheory.Measure.Prod. Of the three layers (definitions, statements, proofs), this is the proof layer. The
module has no definition, so it has no Defs layer: this file imports only Mathlib, never the
Statements layer, `ProveDogStatements.Mathlib.MeasureTheory.Measure.Prod`, which states both lemmas
below with the same names and an unproved body and is never imported together with this module.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog.DecisionTheory.VC.GhostSwap` (namespace `ProveDog.DecisionTheory.VC`, `open MeasureTheory`);
`prod_preimage_fst` and `prod_preimage_snd` move to Mathlib's `MeasureTheory` namespace (the PR's
home; the companion `swapAt` and `measurePreserving_swapAt` move instead to
`ProveDog.Mathlib.MeasureTheory.Constructions.Pi` and are not repeated here). Every hypothesis is the
statement's own, and both proofs are the source's own, unchanged: no departure.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace MeasureTheory

/-- The first factor of a product of probability measures carries the first marginal. -/
lemma prod_preimage_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] (K : Set α) :
    (μ.prod ν) (Prod.fst ⁻¹' K) = μ K := by
  rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

/-- The second factor of a product of probability measures carries the second marginal. -/
lemma prod_preimage_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (K : Set β) :
    (μ.prod ν) (Prod.snd ⁻¹' K) = ν K := by
  rw [← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]

end MeasureTheory

#print axioms MeasureTheory.prod_preimage_fst
#print axioms MeasureTheory.prod_preimage_snd
