/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Corollary 1 of Lugosi and Nobel (1996): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli (a partial upstream split kept whole at its home: only
`map_firstN`'s core is upstream-bound, and `firstN` stays ours; three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.VC.GlivenkoCantelli`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.GlivenkoCantelli` (in the v4.32 development). The one definition,
the sample of the first `n` points `firstN`, is moved here verbatim, from the shared namespace
`ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.GlivenkoCantelli`. Of the source's
`variable` lines, the measurable-space parts are kept, which are all the binders `firstN` takes, so it takes the
source's binders in the source's order; its body needs none of the source's `open` lines.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MeasurableSpace X]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first `n` points of the sequence `ξ` at `ω`. -/
def firstN (ξ : ℕ → Ω → X) (n : ℕ) (ω : Ω) : Fin n → X := fun j => ξ j ω

end ProveDog.DecisionTheory.VC.GlivenkoCantelli
