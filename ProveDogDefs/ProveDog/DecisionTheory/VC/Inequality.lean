/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Vapnik-Chervonenkis inequality: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Inequality (with SignCube it is the
`ProveDog.Cslib.MachineLearning.PACLearning.VCInequality` PR set, and it becomes a one-line re-export once that PR is
accepted; three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.Inequality`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.VC.Inequality`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.Inequality` (in the v4.32 development). The definitions `Pn`,
`devEvent`, `ghostEvent` and `signEvent` are moved here verbatim, in source order, `noncomputable` exactly as the source
marks them, from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.Inequality`. The source's `variable` lines are kept, so each definition takes the source's
binders, and so are its `open` lines, `open scoped Classical` among them, so the bodies elaborate as they did. `cnt` and
`signSum` now live in the per-module namespaces of `EmpiricalHoeffding` and `SignCube`, which this file opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.Inequality

open MeasureTheory Finset Real
open scoped Classical
open scoped ENNReal
open ProveDog.DecisionTheory.VC.SignCube ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] (A : ι → Set X)

/-- The law of an i.i.d. sample of `n` points from `P`. -/
noncomputable abbrev Pn (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ : Fin n => P

/-- The deviation event `sup_i |μ_n(A i) - P(A i)| > ε`, in counts. -/
def devEvent (n : ℕ) (ε : ℝ) : Set (Fin n → X) :=
  ⋃ i, {x | (n : ℝ) * ε < |cnt (A i) x - n * (P (A i)).toReal|}

/-- The ghost event `sup_i |μ_n(A i) - μ'_n(A i)| > ε / 2`, in counts. -/
def ghostEvent (n : ℕ) (ε : ℝ) : Set ((Fin n → X) × (Fin n → X)) :=
  ⋃ i, {z | (n : ℝ) * ε / 2 < |cnt (A i) z.1 - cnt (A i) z.2|}

/-- The sign event `sup_i |∑ j σ_j 1_{A i}(x_j)| > n ε / 4` for the signs `σ`. -/
def signEvent (n : ℕ) (ε : ℝ) (σ : Fin n → Bool) : Set (Fin n → X) :=
  ⋃ i, {x | (n : ℝ) * ε / 4 < |signSum (fun j => (A i).indicator (1 : X → ℝ) (x j)) σ|}

end ProveDog.DecisionTheory.VC.Inequality
