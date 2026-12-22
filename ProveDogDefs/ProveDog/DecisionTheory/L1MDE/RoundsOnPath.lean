/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Function.Iterate

/-!
# Lem-Rounds (b) on the book's path `P`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath (the three layers: definitions, statements, proofs).
This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RoundsOnPath`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath`). It holds no theorem.

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath` (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.RoundsOnPath`). The two definitions are moved here verbatim, in source
order, both `noncomputable` as the source marks them: `stepLen D cap c next i` (`d i`, Lem-Arc (i) on `P`: ArcPath's
`arcLen c u = |#(uL) - #(uR)|` over `n' = total c`, summed over the nodes of `θ_i = next^[i] I(s*)` that are not in
`θ_{i+1}`) and `maxStep D cap c next` (`σ`, the largest of `d 0, ..., d H` with `H = |I(s*)|`). No definition body
uses a theorem of the closure (`maxStep`'s body cites only Mathlib's `Finset.nonempty_range_add_one`). The labels,
count maps and split sets are Labels', CountMap's and ThresholdPaving's, and `arcLen` is ArcPath's
(`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...CountMap`, `...ThresholdPaving`,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath`); each selective `open` names the definitions the two bodies use,
at their new namespaces (the source opened the v4.32 development's `L1MDE.Labels`, `L1MDE.CountMap` and
`L1MDE.ThresholdPaving`, and ArcPath's old namespace `ProveDog.L1MDE.ArcPath`). Its Mathlib files are the ones the
bodies use (`ℝ` with its field and lattice, `Finset.sum`, `Finset.card`, `\` on `Finset`, `Finset.range` and
`Finset.nonempty_range_add_one`, `Finset.sup'`, the iterate `f^[n]`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.RoundsOnPath

open ProveDog.RegularPaving.Labels (Label)
open ProveDog.RegularPaving.CountMap (CountMap total)
open ProveDog.RegularPaving.ThresholdPaving (internalSet)
open ProveDog.DecisionTheory.L1MDE.ArcPath (arcLen)

/-! ### `d` and `σ` on the path `P` -/

/-- **Lem-Arc (i) on `P`: the arc length of step `i`** (from `θ_i` to `θ_{i+1}`, `θ_t = next^[t] I(s*)`):
`|#(uL) - #(uR)|/n'` (ArcPath's `arcLen c u` over `n' = total c`) summed over the nodes split in `θ_i` and not in
`θ_{i+1}`: the node `u` the step merges while `θ_i` is not the root (`stepLen_merge`), none after (`stepLen_of_le`). -/
noncomputable def stepLen (D cap : ℕ) (c : CountMap) (next : Finset Label → Finset Label) (i : ℕ) : ℝ :=
  ∑ u ∈ next^[i] (internalSet cap c D) \ next^[i + 1] (internalSet cap c D), arcLen c u / (total c : ℝ)

/-- **`σ` of Lem-Rounds (b): the largest step of `P`**, `max(d 0, ..., d H)` with `H = |I(s*)|` (`d H = 0`, so it is
the largest of the `H` steps, or `0` when `P` has none; it is attained, `maxStep_attained`). -/
noncomputable def maxStep (D cap : ℕ) (c : CountMap) (next : Finset Label → Finset Label) : ℝ :=
  (Finset.range ((internalSet cap c D).card + 1)).sup' Finset.nonempty_range_add_one (stepLen D cap c next)

end ProveDog.DecisionTheory.L1MDE.RoundsOnPath
