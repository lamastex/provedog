/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.CoarsenEvery
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Pairwise

/-!
# Thm-CoarsenEvery, every density with a root box chosen from the data: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.CoarsenEvery (three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers (this module's, and those of HistogramConsistency, HistogramDev, EmpiricalHoeffding and
GlivenkoCantelli) and Mathlib, never a proof module, and it is never imported together with the proof module. It is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module
its solution side. Its ledger row is `L1MDE.CoarsenEvery` (provedog/decision-universe.json), with the one theorem
`thm_coarsenEvery`.

New in the release: this is a NEW statement, not split from the v4.32 development. It is stated with the idiom of
Cor-Coarsen and Cor-MergeNoG (`cor_mergeNoG_volume`): an i.i.d. sequence `ξ` on a probability space `(Ω, μ)` with law
`P`, a density `f` of `P` with respect to Lebesgue measure on `Fin d → ℝ`, the first `n` points `firstN ξ n ω`, the
empirical measure `cnt C x / n` and the histogram `histo volume A c`. It names this module's `IsHalfOpenBox`, `window`,
`meetIdx` and `coarseMeetIdx` (its Defs layer) and, from the closure, definitions only: `histo` (`HistogramDev`), `cnt`
(`EmpiricalHoeffding`) and `firstN` (`GlivenkoCantelli`), whose namespaces this file opens; `smallCell`
(`HistogramConsistency`) enters through `coarseMeetIdx`.

How the book's clauses are rendered (each is said again in the theorem's docstring):
- the root box `B_n` and the partition `π_n` are arbitrary functions `B n ω`, `A n ω` of the outcome `ω` (no
  measurability, as the proof's remark allows); the probability space may carry more than the `X_i`, which covers
  "possibly with independent randomness"; the partition is ANY finite partition of `B_n` into half-open boxes, the form
  the remark after the proof licenses ("it holds for any finite partition of `B_n` into boxes") and Cor-FittedMap uses;
- the book's "box" (the root box `B_n` and the leaves of `π_n`) is a HALF-OPEN box (`IsHalfOpenBox`), the book's
  convention for the cells of a regular paving and for its root boxes `C_K`, `R` and `R^+`; a closed root box is not
  covered;
- `B_n ⊇ H_n` is stated as "`B_n` holds `X_1, ..., X_n`": a box holds a finite set exactly when it holds its box hull;
- "every bounded box `𝒦`" is rendered by the closed boxes `window a b`: (U1) and (U2) are monotone in `𝒦` (a smaller
  window meets fewer leaves) and every bounded box lies in a closed one, so the two forms are equivalent;
- "diameter at least `γ`" is rendered by "not `γ`-small" (some two points at sup-distance at least `γ`): for each `𝒦`,
  (U2) for every `γ > 0` in one form gives it in the other, since a not-`γ`-small set has Euclidean diameter at least
  `γ`, and a set of Euclidean diameter at least `γ` has sup-diameter at least `γ / √d`, so it is not
  `γ / (2 √d)`-small.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.CoarsenEvery

open MeasureTheory ProbabilityTheory Filter Function Topology
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.EmpiricalHoeffding
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {d : ℕ}

/-- **Thm-CoarsenEvery: every density, with a root box chosen from the data.** Let `X_1, X_2, ...` (`ξ`) be i.i.d.
with a density `f` on `ℝ^d` (Lebesgue measure), with no further condition on `f`. For `n ≥ 2` let `B_n` (`B n ω`) be a
half-open box holding `X_1, ..., X_n` (so `B_n ⊇ H_n`, the box hull), and let `π_n` (`A n ω`) be a finite partition of
`B_n` into half-open boxes, both arbitrary functions of the outcome (no measurability; the space may carry independent
randomness): the general box partition of the remark after the book's proof, which Cor-FittedMap uses, of which an RP of
the regular scheme on `B_n` is one case. `f_{n,π_n}` is its histogram, `μ_n(A) / vol(A)` on a leaf `A` and zero outside
`B_n`. Suppose that, for every bounded box `𝒦` fixed before the data are seen (`window a b`):
- (U1) there are numbers `mbar_n(𝒦)` with `mbar_n(𝒦) log n / n → 0` such that, with probability one, at most
  `mbar_n(𝒦)` leaves of `π_n` meet `𝒦` for all large `n`;
- (U2) for every `γ > 0`, the empirical mass of the leaves of `π_n` that meet `𝒦` and have diameter at least `γ` (not
  `γ`-small: the module docstring says why the two forms of (U2) agree) tends to `0` with probability one.

Then `∫ |f - f_{n,π_n}| → 0` with probability one. -/
theorem thm_coarsenEvery
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (B : ℕ → Ω → Set (Fin d → ℝ)) (hB : ∀ n, 2 ≤ n → ∀ ω, IsHalfOpenBox (B n ω))
    (hHB : ∀ n, 2 ≤ n → ∀ ω, ∀ i : Fin n, firstN ξ n ω i ∈ B n ω)
    (N : ℕ → Ω → ℕ) (A : ∀ (n : ℕ) (ω : Ω), Fin (N n ω) → Set (Fin d → ℝ))
    (hA : ∀ n, 2 ≤ n → ∀ ω k, IsHalfOpenBox (A n ω k))
    (hdisj : ∀ n, 2 ≤ n → ∀ ω, Pairwise (Disjoint on A n ω))
    (hcover : ∀ n, 2 ≤ n → ∀ ω, ⋃ k, A n ω k = B n ω)
    (hU1 : ∀ a b : Fin d → ℝ, ∃ mbar : ℕ → ℝ,
      Tendsto (fun n : ℕ => mbar n * Real.log n / n) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ((meetIdx (A n ω) (window a b)).card : ℝ) ≤ mbar n)
    (hU2 : ∀ a b : Fin d → ℝ, ∀ γ : ℝ, 0 < γ → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => cnt (⋃ k ∈ coarseMeetIdx (A n ω) (window a b) γ, A n ω k) (firstN ξ n ω) / n)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ y, |f y - histo volume (A n ω)
        (fun k => cnt (A n ω k) (firstN ξ n ω) / n) y|) atTop (𝓝 0) := by
  sorry

end ProveDog.DecisionTheory.VC.CoarsenEvery
