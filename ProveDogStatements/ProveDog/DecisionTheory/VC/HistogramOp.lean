/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Disjoint

/-!
# The histogram operator is an L1 contraction: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramOp (all three declarations are ours, and none is proposed
upstream; three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers and Mathlib, never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's (less its tactic file), and the source's `variable` and `open` lines are kept, so each
statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramOp` (in the v4.32 development). The two theorems move
from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.HistogramOp`; the statements are otherwise unchanged. They name no declaration of the
closure: only `histOp`, this module's own definition, from its Defs layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramOp

open MeasureTheory Finset Real Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- On disjoint cells, the sum over the cells of a nonnegative function's indicators is at most the function. -/
lemma sum_indicator_le {m : ℕ} (A : Fin m → Set X) (hdisj : Pairwise (Disjoint on A)) (f : X → ℝ)
    (hf : ∀ y, 0 ≤ f y) (y : X) : ∑ k, (A k).indicator f y ≤ f y := by
  sorry

/-- **The histogram operator is an L1 contraction.** -/
theorem histOp_contraction {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (htop : ∀ k, ν (A k) ≠ ∞) (hdisj : Pairwise (Disjoint on A))
    {g h : X → ℝ} (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ y, |histOp ν A g y - histOp ν A h y| ∂ν ≤ ∫ y, |g y - h y| ∂ν := by
  sorry

end ProveDog.DecisionTheory.VC.HistogramOp
