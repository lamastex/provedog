/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Hoeffding on the sign cube: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.SignCube (with VC.Inequality it is the
`ProveDog.Cslib.MachineLearning.PACLearning.VCInequality` PR set, and it becomes a one-line re-export once that PR is
accepted; three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.SignCube`) and the proof
layer (`ProveDog.ProveDog.DecisionTheory.VC.SignCube`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.SignCube` (in the v4.32 development). The definitions `sgn` and
`signSum` are moved here verbatim, from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.SignCube`. The source's `open` lines, `open scoped Classical` among them, are kept so the
bodies elaborate as they did.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.SignCube

open Finset Real
open scoped Classical

/-- The sign attached to a coordinate of the cube: `true ↦ -1`, `false ↦ 1`. -/
noncomputable def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The signed sum `∑ j, w j * sgn (σ j)`. -/
noncomputable def signSum {n : ℕ} (w : Fin n → ℝ) (σ : Fin n → Bool) : ℝ := ∑ j, w j * sgn (σ j)

end ProveDog.DecisionTheory.VC.SignCube
