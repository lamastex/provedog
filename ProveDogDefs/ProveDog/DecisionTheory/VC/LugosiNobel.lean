/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Lemma 1 of Lugosi and Nobel (1996): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel (the paper's own partition inequality stays in ProveDog; three
layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by
both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.LugosiNobel`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.LugosiNobel` (in the v4.32 development). The definitions
`partDev`, `unionCell` and `cellTraces` are moved here verbatim, in source order, `noncomputable` exactly as the source
marks them, from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.LugosiNobel`. The source's `variable` lines are kept, so each definition takes the source's
binders, and so are its `open` lines, `open scoped Classical` among them: the filter of `cellTraces` takes its
decidability from it. `cnt` and `traceOf` now live in the per-module namespaces of `EmpiricalHoeffding` and `Trace`,
which this file opens.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.LugosiNobel

open MeasureTheory Finset Real Function
open scoped Classical ENNReal
open ProveDog.DecisionTheory.VC.Trace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] {m : ℕ} (pt : ι → Fin m → Set X)

/-- The deviation of the `i`-th partition, in counts: `∑ k |cnt (pt i k) - n P(pt i k)|`. -/
noncomputable def partDev {n : ℕ} (i : ι) (x : Fin n → X) : ℝ :=
  ∑ k, |cnt (pt i k) x - n * (P (pt i k)).toReal|

/-- The union of the cells `p.2` of the partition `p.1`. -/
def unionCell (p : ι × Finset (Fin m)) : Set X := ⋃ k ∈ p.2, pt p.1 k

/-- The labelled traces of the partitions on a sample: for each partition, the tuple of its cells' traces. -/
noncomputable def cellTraces {n : ℕ} (x : Fin n → X) : Finset (Fin m → Finset (Fin n)) :=
  univ.filter fun τ => ∃ i, (fun k => traceOf (pt i k) x) = τ

end ProveDog.DecisionTheory.VC.LugosiNobel
