/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The minimum-distance oracle inequality for general densities: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity (beside `MinDistance.Oracle`). Of the three
layers (definitions, statements, proofs), this is the `ProveDogDefs` layer: the definitions only, trusted,
imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.MinDistance.OracleDensity`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity`). It holds no theorem.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OracleDensity`. The two definitions, `yset`
(the Yatracos set of an ordered pair of candidates) and `dev` (the deviation over the Yatracos class), are moved here
verbatim, into the namespace `ProveDog.DecisionTheory.MinDistance.OracleDensity`, with the source's `variable` lines,
so their signatures are the source's. Neither body uses a theorem of the module, so no theorem sits in this layer. `dev`
needs only the Bochner integral and its set-integral notation, so this layer imports
`Mathlib.MeasureTheory.Integral.Bochner.Basic` alone.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.MinDistance.OracleDensity

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Yatracos set of the ordered pair `(i, j)` of candidates: `{x : p j x < p i x}`, the monograph's
`A_{θ,ϑ} = {f_θ > f_ϑ}`. -/
def yset (p : ι → α → ℝ) (i j : ι) : Set α := {x | p j x < p i x}

/-- The deviation of a function `h` from the validation set function `e` over the Yatracos class of the
candidates: `max_{(i,j)} |∫_{A_ij} h - e(A_ij)|`. The candidate `k`'s deviation is `dev p e μ (p k)` (the
monograph's `Δ_θ`), the truth's is `dev p e μ f` (its `Δ`). -/
noncomputable def dev (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) (h : α → ℝ) : ℝ :=
  (Finset.univ : Finset (ι × ι)).sup' Finset.univ_nonempty
    (fun ij => |∫ x in yset p ij.1 ij.2, h x ∂μ - e (yset p ij.1 ij.2)|)

end ProveDog.DecisionTheory.MinDistance.OracleDensity
