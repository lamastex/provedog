/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int

/-!
# Cor-CoarsenEvery, the threshold merge with the depth counted from a unit scale: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery (three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (this module's, and those of Aspect, HistogramDev, EmpiricalHoeffding and
GlivenkoCantelli) and Mathlib, never a proof module, and it is never imported together with the proof module. It is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module
its solution side. Its ledger row is `L1MDE.CorCoarsenEvery` (provedog/decision-universe.json), with one theorem per
claim: `cor_coarsenEvery_threshold` (`s*_n`), `cor_coarsenEvery_merge` (`π*_n`), `cor_coarsenEvery_unitDepth_cube`
(`L_n = d(K+1)` for `C_K`) and `cor_coarsenEvery_unitDepth_powTwo` (`L_n = ∑_j max(k_j, 0)` for widths `2^{k_j}`).

New in the release: these are NEW statements, not split from the v4.32 development. "The setting of Thm-CoarsenEvery"
is stated as `thm_coarsenEvery` states it (`ProveDogStatements.ProveDog.DecisionTheory.VC.CoarsenEvery`, not imported
here: a Statements module imports Defs layers only), with the idiom of Cor-Coarsen and Cor-MergeNoG: an i.i.d. sequence
`ξ` on `(Ω, μ)` with law `P` and density `f` with respect to Lebesgue measure, the first `n` points `firstN ξ n ω`, the
empirical measure `cnt C x / n` and the histogram `histo volume A c`, here on the leaves `leafCells` of `s*_n` and of
`π*_n`. The root box `B_n` is the box `Aspect.cell (xlo n ω) (w n ω) []` (lower corner `xlo n ω`, widths `w n ω`), an
arbitrary function of the outcome (no measurability; the space may carry independent randomness), holding
`X_1, ..., X_n` for `n ≥ 2` (so `B_n ⊇ H_n`; its widths are then positive). `D'_n` and `cap_n` (the book's count limit)
are deterministic sequences, and so is the unit `u` (the book's unit is `1`; "any length fixed before the data are seen
may serve as the unit").

The hypothesis `D'_n log n / cap_n → 0` is written `D'_n log n / (cap_n + 1) → 0`, as Cor-Coarsen's `D_n / cap_n → 0`
is written `D_n / (cap_n + 1) → 0`: in Lean `x / 0 = 0`, so the literal form would hold with `cap_n = 0`, which the book
excludes. Given `D'_n → ∞` the two are equivalent (each forces `cap_n → ∞`, the book's proof's first step). The two depth
facts are deterministic statements about `unitDepth 1` of the widths, with no sample: the centred cube
`C_K = [-2^K, 2^K)^d` of Dfn-RootBoxC has every width `2^(K+1)`, and the power-of-two box of Dfn-RootBoxR has the widths
`2^{k_j}`, `k_j` integers.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery

open MeasureTheory ProbabilityTheory Filter Topology
open ProveDog.RegularPaving
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.EmpiricalHoeffding
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {d : ℕ} [NeZero d]

/-- **Cor-CoarsenEvery, the threshold paving `s*_n`.** In the setting of Thm-CoarsenEvery (`X_1, X_2, ...` i.i.d. with
a density `f` on `ℝ^d`; for `n ≥ 2` a root box `B_n`, lower corner `xlo n ω` and widths `w n ω`, holding
`X_1, ..., X_n`, chosen from the sample), let `L_n` be the least depth at which every width of the cells of the regular
scheme on `B_n` is at most the unit `u` (`unitDepth u (w n ω)`; the book's unit is `1`), let `D_n = L_n + D'_n` with
`D'_n` fixed in advance, and let `s*_n` be the threshold paving of the sample on `B_n` cut off at depth `D_n` with count
limit `cap_n` (internal nodes `thrEvery`). If `D'_n → ∞`, `D'_n log n / cap_n → 0` (written with `cap_n + 1`, see the
module docstring) and `cap_n / n → 0`, then `∫ |f - f_{n,s*_n}| → 0` with probability one, for every density `f` on
`ℝ^d`. Condition (G) is not assumed. -/
theorem cor_coarsenEvery_threshold
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (xlo w : ℕ → Ω → Fin d → ℝ)
    (hB : ∀ n, 2 ≤ n → ∀ ω, ∀ i : Fin n, firstN ξ n ω i ∈ Aspect.cell (xlo n ω) (w n ω) [])
    (u : ℝ) (hu : 0 < u) (D' cap : ℕ → ℕ) (hD : Tendsto D' atTop atTop)
    (hDcap : Tendsto (fun n : ℕ => (D' n : ℝ) * Real.log n / (cap n + 1)) atTop (𝓝 0))
    (hcap : Tendsto (fun n : ℕ => (cap n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ y, |f y - histo volume
        (leafCells (xlo n ω) (w n ω) (thrEvery xlo w u D' cap ξ n ω))
        (fun k => cnt (leafCells (xlo n ω) (w n ω) (thrEvery xlo w u D' cap ξ n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) := by
  sorry

/-- **Cor-CoarsenEvery, the merged paving `π*_n`.** In the setting of `cor_coarsenEvery_threshold`, let
`π*_n = π*_{D_n}` be the paving of the same sample on `B_n` that the merge returns when it keeps each over-full
depth-`D_n` cell as an atom (Lem-MergeNoG (iii): internal nodes `I*`, here `thrStarEvery`). If `D'_n → ∞`,
`D'_n log n / cap_n → 0` (written with `cap_n + 1`) and `cap_n / n → 0`, then `∫ |f - f_{n,π*_n}| → 0` with
probability one, for every density `f` on `ℝ^d`. Condition (G) is not assumed. -/
theorem cor_coarsenEvery_merge
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (xlo w : ℕ → Ω → Fin d → ℝ)
    (hB : ∀ n, 2 ≤ n → ∀ ω, ∀ i : Fin n, firstN ξ n ω i ∈ Aspect.cell (xlo n ω) (w n ω) [])
    (u : ℝ) (hu : 0 < u) (D' cap : ℕ → ℕ) (hD : Tendsto D' atTop atTop)
    (hDcap : Tendsto (fun n : ℕ => (D' n : ℝ) * Real.log n / (cap n + 1)) atTop (𝓝 0))
    (hcap : Tendsto (fun n : ℕ => (cap n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ y, |f y - histo volume
        (leafCells (xlo n ω) (w n ω) (thrStarEvery xlo w u D' cap ξ n ω))
        (fun k => cnt (leafCells (xlo n ω) (w n ω) (thrStarEvery xlo w u D' cap ξ n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) := by
  sorry

/-- **Cor-CoarsenEvery, the unit depth of the centred cube.** For the centred cube `C_K = [-2^K, 2^K)^d` of
Dfn-RootBoxC (`K ≥ 0`), every width of which is `2^(K+1)`, `L_n = d(K+1)`: the least depth at which every width of the
cells of the regular scheme is at most `1`. -/
theorem cor_coarsenEvery_unitDepth_cube (K : ℕ) :
    unitDepth 1 (fun _ : Fin d => (2 : ℝ) ^ (K + 1)) = d * (K + 1) := by
  sorry

/-- **Cor-CoarsenEvery, the unit depth of the power-of-two box.** For the power-of-two root box of Dfn-RootBoxR, with
widths `2^{k_j}` (`k_j` integers), `L_n = ∑_j max(k_j, 0)`: the least depth at which every width of the cells of the
regular scheme is at most `1`. -/
theorem cor_coarsenEvery_unitDepth_powTwo (k : Fin d → ℤ) :
    ((unitDepth 1 (fun j => (2 : ℝ) ^ k j) : ℕ) : ℤ) = ∑ j, max (k j) 0 := by
  sorry

end ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery
