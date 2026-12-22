/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Lemma 1 of Lugosi and Nobel (1996): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel (three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers and Mathlib, never a proof module, and it is never imported together with the proof module. It
is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. Its Mathlib imports are among the proof module's, which adds
`Mathlib.MeasureTheory.MeasurableSpace.Defs`, `Mathlib.MeasureTheory.Measure.MeasureSpace`,
`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.Order.Group.Unbundled.Abs` and its tactic file; the
source's `variable` and `open` lines, `open scoped Classical` among them, are kept, so each statement elaborates as it
does there.

Split after the fact from `ProveDog.DecisionTheory.VC.LugosiNobel` (in the v4.32 development). The declarations move
from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.LugosiNobel`; the statements are otherwise unchanged. The names they use from the closure
(`cnt`, `traceOf`, `traces`) now live in the per-module namespaces of `EmpiricalHoeffding` and `Trace`, opened below.
`measure_biUnion_toReal` is Mathlib's `MeasureTheory.measureReal_biUnion_finset` by a compiled transfer; it is kept here
with its own statement, and only the proof layer marks it deprecated.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.LugosiNobel

open MeasureTheory Finset Real Function
open scoped Classical ENNReal
open ProveDog.DecisionTheory.VC.Trace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] {m : ℕ} (pt : ι → Fin m → Set X)

lemma traceOf_unionCell {n : ℕ} (p : ι × Finset (Fin m)) (x : Fin n → X) :
    traceOf (unionCell pt p) x = p.2.biUnion (fun k => traceOf (pt p.1 k) x) := by
  sorry

/-- **The traces of the unions of cells** are at most `2^m` times the labelled cell traces. -/
lemma card_traces_unionCell_le {n : ℕ} (x : Fin n → X) :
    (traces (Set.range (unionCell pt)) x).card ≤ 2 ^ m * (cellTraces pt x).card := by
  sorry

/-- Counts are additive over disjoint cells. -/
lemma cnt_biUnion {n : ℕ} {i : ι} (hdisj : Pairwise (Disjoint on pt i)) (T : Finset (Fin m))
    (x : Fin n → X) : cnt (⋃ k ∈ T, pt i k) x = ∑ k ∈ T, cnt (pt i k) x := by
  sorry

/-- Probabilities are additive over disjoint measurable cells. -/
lemma measure_biUnion_toReal {i : ι} (hm : ∀ k, MeasurableSet (pt i k))
    (hdisj : Pairwise (Disjoint on pt i)) (T : Finset (Fin m)) :
    (P (⋃ k ∈ T, pt i k)).toReal = ∑ k ∈ T, (P (pt i k)).toReal := by
  sorry

/-- **Barron's step.** A partition's deviation is at most the deviations of two unions of its cells. -/
lemma partDev_le {n : ℕ} {i : ι} (hm : ∀ k, MeasurableSet (pt i k)) (hdisj : Pairwise (Disjoint on pt i))
    (x : Fin n → X) :
    ∃ T : Finset (Fin m), partDev P pt i x
      ≤ |cnt (unionCell pt (i, T)) x - n * (P (unionCell pt (i, T))).toReal|
        + |cnt (unionCell pt (i, Tᶜ)) x - n * (P (unionCell pt (i, Tᶜ))).toReal| := by
  sorry

/-- **Lemma 1 of Lugosi and Nobel (1996)**, the VC inequality for a countable family of partitions with at most
`m` measurable, pairwise disjoint cells: if every sample of `n` points has at most `D` labelled cell traces, then
`P^n{∃ i, n ε < ∑ k |cnt (pt i k) - n P(pt i k)|} ≤ 8 · 2^m D · exp(-n (ε/2)^2 / 32)`. -/
theorem lugosi_nobel_lemma1 (hm : ∀ i k, MeasurableSet (pt i k)) (hdisj : ∀ i, Pairwise (Disjoint on pt i))
    (n : ℕ) (D : ℕ) (hD : ∀ x : Fin n → X, (cellTraces pt x).card ≤ D) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (⋃ i, {x | (n : ℝ) * ε < partDev P pt i x})
      ≤ ENNReal.ofReal (8 * ((2 ^ m * D : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32)) := by
  sorry

end ProveDog.DecisionTheory.VC.LugosiNobel
