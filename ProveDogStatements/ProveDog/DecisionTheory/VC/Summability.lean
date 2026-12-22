/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Probability.Independence.Basic

/-!
# Corollary 1 of Lugosi and Nobel (1996) under the paper's (a) and (b): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Summability (no upstream PR of its own; three layers: definitions,
statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only Defs layers and Mathlib, never a proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. The module has no definition, so it has no Defs layer
of its own. Its Mathlib imports are among the proof module's, which adds `Mathlib.Analysis.Complex.Exponential`,
`Mathlib.Order.Filter.Defs` and its five tactic files; the source's `variable` and `open` lines are kept, so each
statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.Summability`. The two theorems move from the shared namespace
`ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.Summability`; the statements are
otherwise unchanged. The names they use from the closure now live in the per-module namespaces of `GlivenkoCantelli`
(`firstN`) and `LugosiNobel` (`partDev`, `cellTraces`), opened below.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Summability

open MeasureTheory ProbabilityTheory Filter Real Function Topology
open ProveDog.DecisionTheory.VC.GlivenkoCantelli ProveDog.DecisionTheory.VC.LugosiNobel

/-- **(a) and (b) give summability.** If `m n / n → 0` and `log (D n) / n → 0` with every `D n ≥ 1`, then for every
`ε > 0` the bound of Lugosi-Nobel Lemma 1 is summable in `n`. -/
theorem summable_of_sublinear {m D : ℕ → ℕ} (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ => ((2 ^ m n * D n : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32) := by
  sorry

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **Corollary 1 of Lugosi and Nobel (1996), under the paper's conditions (a) and (b).** -/
theorem lugosi_nobel_corollary1_ab {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, partDev P (pt n) i (firstN ξ n ω) ≤ n * ε := by
  sorry

end ProveDog.DecisionTheory.VC.Summability
