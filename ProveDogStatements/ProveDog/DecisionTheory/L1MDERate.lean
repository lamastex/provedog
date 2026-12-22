/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# The discrete minimum-distance L1 rate: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDERate. Of the three layers (definitions, statements, proofs), this
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. The module has no definition, so it has no Defs layer: this file imports only Mathlib, never the proof
module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side.

Split from `ProveDog.DecisionTheory.L1MDERate` of the v4.32 development. The declarations move from the shared
namespace `ProveDog.DecisionTheory` to the per-module namespace `ProveDog.DecisionTheory.L1MDERate`; the statements
are unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDERate

open MeasureTheory Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Finite-class union bound (Glivenko-Cantelli).** The probability that the
per-set deviation exceeds the threshold for *some* set in the finite class is at
most the sum of the per-set exceedance probabilities. It is a bridge: = Mathlib's
`measure_biUnion_finset_le`, and its proof is that one call. The proof layer
deprecates it in favour of Mathlib's name. -/
theorem max_dev_union_tail (𝒜 : Finset ι) (E : ι → Set Ω) :
    μ (⋃ A ∈ 𝒜, E A) ≤ ∑ A ∈ 𝒜, μ (E A) := by
  sorry

/-- **Hoeffding plus the union bound.** With a uniform per-set tail bound `B` (Mathlib's
sub-Gaussian tail for the centered-indicator empirical deviation), the exceedance
over the whole finite class is at most `|A| * B`. -/
theorem max_dev_card_bound (𝒜 : Finset ι) (E : ι → Set Ω) (B : ENNReal)
    (hB : ∀ A ∈ 𝒜, μ (E A) ≤ B) :
    μ (⋃ A ∈ 𝒜, E A) ≤ 𝒜.card • B := by
  sorry

/-- **The rate bridge (deterministic).** Given the pointwise oracle bound
`err ω <= 3 m + 4 * max_{A in 𝒜} dev A ω`, the event that the error exceeds
`3 m + 4 t` is contained in the union of per-set exceedances `{t <= dev A}`. -/
theorem error_exceed_subset_union {𝒜 : Finset ι} (hne : 𝒜.Nonempty)
    (dev : ι → Ω → ℝ) (err : Ω → ℝ) (m t : ℝ)
    (horacle : ∀ ω, err ω ≤ 3 * m + 4 * (𝒜.sup' hne (fun A => dev A ω))) :
    {ω | 3 * m + 4 * t ≤ err ω} ⊆ ⋃ A ∈ 𝒜, {ω | t ≤ dev A ω} := by
  sorry

/-- **The minimum-distance L1 rate.** Composing the deterministic oracle bridge
with the finite-class union bound: the min-distance error exceeds `3 m + 4 t` only
on an event of probability at most `|A| * B`, where `B` is the per-set Hoeffding
tail. This is the discrete `O(sqrt(log|A|/n))` minimum-distance rate. -/
theorem l1mde_rate {𝒜 : Finset ι} (hne : 𝒜.Nonempty) (dev : ι → Ω → ℝ) (err : Ω → ℝ)
    (m t : ℝ) (B : ENNReal)
    (horacle : ∀ ω, err ω ≤ 3 * m + 4 * (𝒜.sup' hne (fun A => dev A ω)))
    (hB : ∀ A ∈ 𝒜, μ {ω | t ≤ dev A ω} ≤ B) :
    μ {ω | 3 * m + 4 * t ≤ err ω} ≤ 𝒜.card • B := by
  sorry

end ProveDog.DecisionTheory.L1MDERate
