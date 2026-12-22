/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Prop-OneDelta as written, on the book's histograms: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem (the three layers: definitions, statements,
proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`). It holds no theorem.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem` of ProveDog's v4.32 development
(namespace unchanged, `ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`). The six definitions are moved here in source
order, in the source's section `Generic` with its `variable` line and with the source's `noncomputable` marks: `yat`
(the Yatracos set of an ordered pair of states), `onIdx` (the histograms of a finite set of states, indexed by the
set), `empMeas` (the empirical measure of the validation sample), `err` (the `L1` error of a state), `score` (a round's
score of a state) and `deltaP` (`Δ_P`). No body uses a theorem. Two bodies name declarations that moved with their
modules, and name them in full at their new homes: `empMeas` names the empirical count
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding.cnt` (the source wrote `ProveDog.DecisionTheory.VC.cnt`, in the shared
namespace, which no longer holds it), and `deltaP` names OneDeltaTail's
`ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev` (the source named it in `L1MDE.OneDeltaTail`). `score` and
`deltaP` use OneDelta's `yatClass` and `devOn`, which the `open` line names at OneDelta's new namespace,
`ProveDog.DecisionTheory.L1MDE.OneDelta` (the source opened `L1MDE.OneDelta`); it names only those two definitions. So
this layer imports OneDelta's, OneDeltaTail's and EmpiricalHoeffding's Defs layers, and narrow Mathlib: the Bochner
integral and its set-integral notation, and `IsProbabilityMeasure`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem

open MeasureTheory
open ProveDog.DecisionTheory.L1MDE.OneDelta (yatClass devOn)

/-! ### The book's objects on a family of state histograms -/

section Generic

variable {X : Type*} [MeasurableSpace X] {S : Type*}

/-- The Yatracos set of the ordered pair `(θ, θ')` of states: `A_{θ,θ'} = {f_θ > f_θ'}` (OracleDensity's `yset`). -/
def yat (fh : S → X → ℝ) (θ θ' : S) : Set X := {y | fh θ' y < fh θ y}

/-- The histograms of the states of a finite set `Θ`, indexed by `Θ` itself (a `Fintype`, OracleDensity's index). -/
def onIdx (fh : S → X → ℝ) (Θ : Finset S) (k : {θ // θ ∈ Θ}) : X → ℝ := fh k.1

/-- The empirical measure `μ_{φn}(A) = cnt A x / m` of the validation sample `x` of `m = φn` points. -/
noncomputable def empMeas {m : ℕ} (x : Fin m → X) (A : Set X) : ℝ :=
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding.cnt A x / m

/-- The `L1` error `∫ |f_θ - f|` of the state `θ` against the density `f`, w.r.t. the reference measure `ν`. -/
noncomputable def err (ν : Measure X) (fh : S → X → ℝ) (f : X → ℝ) (θ : S) : ℝ := ∫ y, |fh θ y - f y| ∂ν

/-- The score of `θ` in a round that scores `Θ`: `Δ_θ = max_{A ∈ A_Θ} |∫_A f_θ - μ_{φn}(A)|` over the Yatracos
class of `Θ` (Thm-Oracle's deviation; the round's minimum distance estimate minimises it). -/
noncomputable def score [DecidableEq (Set X)] (ν : Measure X) (fh : S → X → ℝ) (Θ : Finset S) {m : ℕ}
    (x : Fin m → X) (θ : S) : ℝ :=
  devOn (fun A => |∫ y in A, fh θ y ∂ν - empMeas x A|) (yatClass (yat fh) Θ)

/-- **`Δ_P`**: the largest deviation `|μ_{φn}(A) - μ(A)|` over the Yatracos class `A_P` of all the states of `P`. -/
noncomputable def deltaP [DecidableEq (Set X)] (μ : Measure X) [IsProbabilityMeasure μ] (fh : S → X → ℝ)
    (P : Finset S) {m : ℕ} (x : Fin m → X) : ℝ :=
  devOn (fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x) (yatClass (yat fh) P)

end Generic

end ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
