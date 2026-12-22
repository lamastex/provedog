/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Cor-MergeNoG (i), the merge without condition (G) is consistent: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CorMergeNoG (the consistency of the paper's own merge without (G)).
This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CorMergeNoG`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.CorMergeNoG`). It holds no theorem.

Split from the v4.32 development's module at this home (which already declared in the namespace
`ProveDog.DecisionTheory.L1MDE.CorMergeNoG`). Its one remaining definition is moved here verbatim, in the same
namespace, `noncomputable` as the source marks it, inside the source's `section Main` with its `variable` line: the
internal nodes `thrStar` of the paving `pi*_{D_n}`. Its body uses no theorem. The source's other definition, the
largest cell count `maxCnt`, has moved to CountMap's Defs layer (`ProveDog.RegularPaving.CountMap.maxCnt`, with
CorMergeNoG's other generic count-map declarations).

`thrStar` names `I*` (`starSet`, MergeNoG's), the sample's count map (`cmap`, CorCoarsen's) and the first `n` points
(`firstN`, GlivenkoCantelli's), from their Defs layers, whose per-module namespaces this file opens in place of the
source's shared `ProveDog.DecisionTheory.VC` and `ProveDog.DecisionTheory.VC.RP` and ProveDog's v4.32 development
module `L1MDE.MergeNoG`. The measure-theory import is the one the `variable` line of `section Main` names (`Measure`,
`IsProbabilityMeasure`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.CorMergeNoG

open MeasureTheory
open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.DecisionTheory.VC.GlivenkoCantelli
  ProveDog.DecisionTheory.L1MDE.MergeNoG

variable {d : ℕ} [NeZero d]

/-! ### Cor-MergeNoG (i) -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The internal nodes of `pi*_{D_n}`: `I*` for the first `n` points (`MergeNoG.starSet`). -/
noncomputable def thrStar (D cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : Finset (List Bool) :=
  starSet (D n) (cap n) (cmap (D n) (firstN ξ n ω))

end Main

end ProveDog.DecisionTheory.L1MDE.CorMergeNoG
