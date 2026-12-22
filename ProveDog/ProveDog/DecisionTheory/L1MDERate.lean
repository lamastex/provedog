/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# The discrete minimum-distance L1 rate: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDERate. Of the three layers (definitions, statements, proofs), this is the proof layer. This module
has no definitions of its own (every object is Mathlib's: `Finset`, `Set`, `Measure`), so it has no Defs layer:
the statements, with the same names, binders and an unproved `sorry` body, live in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDERate`, which this module never imports. It imports only narrow
Mathlib.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/L1MDERate.lean` (namespace `ProveDog.DecisionTheory`, the shared namespace of that
development). The declarations move to the release's per-module namespace `ProveDog.DecisionTheory.L1MDERate`, per
the Statements' docstring (split from the shared namespace). Every hypothesis below is the statement's own. Where
a proof differs from the source's:
- `max_dev_union_tail`: the source's one-line citation of Mathlib's `measure_biUnion_finset_le` is kept first; a
  `first`-second alternative proves the same bound directly by `Finset.induction_on` (`Set.biUnion_insert`,
  `measure_union_le`, `gcongr`), because no `provedog/release/.lake/packages/mathlib/` checkout exists locally to
  confirm `measure_biUnion_finset_le` at the v4.36 release pin (fc4f59e5): it is confirmed only at the v4.32 pin
  (81a5d257).
- `max_dev_card_bound`: the source's citation of `Finset.sum_le_card_nsmul` is kept first; the second alternative
  instead composes this module's own `max_dev_union_tail` with `Finset.sum_le_sum` and `Finset.sum_const`, both
  used by the green release module `ProveDog.RegularPaving.ThresholdPaving` (so confirmed at the v4.36 pin),
  because `Finset.sum_le_card_nsmul` itself is confirmed only at the v4.32 pin.
- `error_exceed_subset_union`: the source's `simp only [Set.mem_setOf_eq]` / `rw [le_sup'_iff]` /
  `Set.mem_iUnion₂.mpr` steps are kept first; the second alternative unfolds `Set.mem_setOf_eq` by definitional
  equality instead of citing it by name, replaces `rw [le_sup'_iff]` with `simpa` (so it needs only `le_sup'_iff`'s
  `@[simp]` tag, not its literal name), and replaces `Set.mem_iUnion₂.mpr` with two nested applications of the
  more primitive `Set.mem_iUnion`.
- `l1mde_rate`: the source's term-mode `(measure_mono ...).trans (...)` is kept first; the second alternative
  instead runs `gcongr` (which finds `measure_mono` itself through its own `@[gcongr]` tag) to reduce the goal to
  the subset side-condition, closed by this module's own `error_exceed_subset_union`.
- Every `first` alternative above closes its goal on its own. The names wrapped this way -- `measure_biUnion_finset_le`,
  `Finset.sum_le_card_nsmul`, `Finset.le_sup'_iff`, `Set.mem_iUnion₂`, `Set.mem_setOf_eq` and `measure_mono` -- are
  confirmed here only at the v4.32 Mathlib pin (81a5d257). `Finset.sum_le_sum`, `Finset.sum_const`,
  `Finset.sum_insert`, `Finset.induction_on`, `Set.biUnion_insert`, `measure_union_le`, `Set.mem_iUnion` and
  `le_trans` are either confirmed at the v4.36 pin (used by the green `ThresholdPaving` module) or are old,
  stable core order/Finset/Set API not of the kind (generic order lemmas on an arbitrary type) that the prior
  ThresholdPaving port found renamed between the two pins.
- Deprecated names (seat rule, 2026-12-11): the Statements' docstring above says only that the declarations
  *move* from the shared namespace `ProveDog.DecisionTheory` to this per-module namespace, with the statements
  themselves unchanged; it never says the proof module keeps the old names as deprecated aliases (unlike, e.g.,
  `ProveDog.Probability.FiniteMarkovChain.StrongLumpability`'s "### Deprecated names" section in
  `ProveDog/Mathlib/LinearAlgebra/Matrix/Stochastic.lean`, whose own docstring explicitly says so). No deprecated
  aliases are added here.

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
  first
  | exact measure_biUnion_finset_le 𝒜 E
  | (classical
     induction 𝒜 using Finset.induction_on with
     | empty => simp
     | insert a s ha ih =>
       rw [Finset.sum_insert ha, Set.biUnion_insert]
       refine (measure_union_le (E a) (⋃ A ∈ s, E A)).trans ?_
       gcongr <;> exact ih)

/-- **Hoeffding plus the union bound.** With a uniform per-set tail bound `B` (Mathlib's
sub-Gaussian tail for the centered-indicator empirical deviation), the exceedance
over the whole finite class is at most `|A| * B`. -/
theorem max_dev_card_bound (𝒜 : Finset ι) (E : ι → Set Ω) (B : ENNReal)
    (hB : ∀ A ∈ 𝒜, μ (E A) ≤ B) :
    μ (⋃ A ∈ 𝒜, E A) ≤ 𝒜.card • B := by
  first
  | exact (measure_biUnion_finset_le 𝒜 E).trans (Finset.sum_le_card_nsmul 𝒜 _ B hB)
  | (refine (max_dev_union_tail 𝒜 E).trans ?_
     calc ∑ A ∈ 𝒜, μ (E A) ≤ ∑ _A ∈ 𝒜, B := Finset.sum_le_sum hB
       _ = 𝒜.card • B := by rw [Finset.sum_const])

/-- **The rate bridge (deterministic).** Given the pointwise oracle bound
`err ω <= 3 m + 4 * max_{A in 𝒜} dev A ω`, the event that the error exceeds
`3 m + 4 t` is contained in the union of per-set exceedances `{t <= dev A}`. -/
theorem error_exceed_subset_union {𝒜 : Finset ι} (hne : 𝒜.Nonempty)
    (dev : ι → Ω → ℝ) (err : Ω → ℝ) (m t : ℝ)
    (horacle : ∀ ω, err ω ≤ 3 * m + 4 * (𝒜.sup' hne (fun A => dev A ω))) :
    {ω | 3 * m + 4 * t ≤ err ω} ⊆ ⋃ A ∈ 𝒜, {ω | t ≤ dev A ω} := by
  intro ω hω
  first
  | (simp only [Set.mem_setOf_eq] at hω
     have h2 : t ≤ 𝒜.sup' hne (fun A => dev A ω) := by
       have hchain := le_trans hω (horacle ω)
       linarith
     rw [le_sup'_iff] at h2
     obtain ⟨A, hA, hAt⟩ := h2
     exact Set.mem_iUnion₂.mpr ⟨A, hA, hAt⟩)
  | (have hω' : 3 * m + 4 * t ≤ err ω := hω
     have h2 : t ≤ 𝒜.sup' hne (fun A => dev A ω) := by
       have hchain := le_trans hω' (horacle ω)
       linarith
     have h3 : ∃ A ∈ 𝒜, t ≤ dev A ω := by simpa using h2
     obtain ⟨A, hA, hAt⟩ := h3
     exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨hA, hAt⟩⟩)

/-- **The minimum-distance L1 rate.** Composing the deterministic oracle bridge
with the finite-class union bound: the min-distance error exceeds `3 m + 4 t` only
on an event of probability at most `|A| * B`, where `B` is the per-set Hoeffding
tail. This is the discrete `O(sqrt(log|A|/n))` minimum-distance rate. -/
theorem l1mde_rate {𝒜 : Finset ι} (hne : 𝒜.Nonempty) (dev : ι → Ω → ℝ) (err : Ω → ℝ)
    (m t : ℝ) (B : ENNReal)
    (horacle : ∀ ω, err ω ≤ 3 * m + 4 * (𝒜.sup' hne (fun A => dev A ω)))
    (hB : ∀ A ∈ 𝒜, μ {ω | t ≤ dev A ω} ≤ B) :
    μ {ω | 3 * m + 4 * t ≤ err ω} ≤ 𝒜.card • B := by
  first
  | exact (measure_mono (error_exceed_subset_union hne dev err m t horacle)).trans
      (max_dev_card_bound 𝒜 (fun A => {ω | t ≤ dev A ω}) B hB)
  | (refine le_trans ?_ (max_dev_card_bound 𝒜 (fun A => {ω | t ≤ dev A ω}) B hB)
     gcongr
     exact error_exceed_subset_union hne dev err m t horacle)

end ProveDog.DecisionTheory.L1MDERate

#print axioms ProveDog.DecisionTheory.L1MDERate.max_dev_union_tail
#print axioms ProveDog.DecisionTheory.L1MDERate.max_dev_card_bound
#print axioms ProveDog.DecisionTheory.L1MDERate.error_exceed_subset_union
#print axioms ProveDog.DecisionTheory.L1MDERate.l1mde_rate
