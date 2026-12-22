/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hoeffding on the sign cube: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.SignCube (with VC.Inequality it is the
`ProveDog.Cslib.MachineLearning.PACLearning.VCInequality` PR set, and it becomes a one-line re-export once that PR is
accepted; three layers: definitions, statements, proofs). This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's, and the source's `open` lines, `open scoped Classical` among them, are kept, so each
statement elaborates as it does there.

Split after the fact from `ProveDog.DecisionTheory.VC.SignCube` (in the v4.32 development). The declarations move from
the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.SignCube`; the
statements are otherwise unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.SignCube

open Finset Real
open scoped Classical

/-- The exponential moment over the cube factorises. -/
lemma sum_exp_signSum (n : ℕ) (w : Fin n → ℝ) (l : ℝ) :
    ∑ σ : Fin n → Bool, exp (l * signSum w σ) = ∏ j, 2 * cosh (l * w j) := by
  sorry

/-- The factorised moment is at most `2^n * exp (n * l^2 / 2)` when every `|w j| ≤ 1`. -/
lemma prod_cosh_le (n : ℕ) (w : Fin n → ℝ) (hw : ∀ j, |w j| ≤ 1) (l : ℝ) :
    ∏ j, 2 * cosh (l * w j) ≤ 2 ^ n * exp (n * (l ^ 2 / 2)) := by
  sorry

/-- **Hoeffding on the sign cube.** If every `|w j| ≤ 1` and `r ≥ 0`, at most
`2 * 2^n * exp (-r^2 / (2n))` sign vectors give `r ≤ |∑ j, w j * sgn (σ j)|`. -/
theorem card_signSum_ge_le {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ j, |w j| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ)
      ≤ 2 * 2 ^ n * exp (-r ^ 2 / (2 * n)) := by
  sorry

/-- **The union over a finite set of weight vectors** (the traces of a class on the sample). -/
theorem card_exists_signSum_ge_le {n : ℕ} (hn : 0 < n) (W : Finset (Fin n → ℝ))
    (hW : ∀ w ∈ W, ∀ j, |w j| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun σ : Fin n → Bool => ∃ w ∈ W, r ≤ |signSum w σ|).card : ℝ)
      ≤ W.card * (2 * 2 ^ n * exp (-r ^ 2 / (2 * n))) := by
  sorry

end ProveDog.DecisionTheory.VC.SignCube
