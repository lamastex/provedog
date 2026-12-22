/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Set.Defs

/-!
# Thm-Exact's merge half, end to end: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Pipeline`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Pipeline`. The one definition, `localEmitted` (the partitions'
emitted subtrees: partition `p`'s local walk `W(delta)` over its stored labels, or nothing for an empty partition), is
moved here verbatim into the namespace `ProveDog.DecisionTheory.L1MDE.Pipeline`. Its body uses no theorem of the
module. It names MergeWalk's `emittedD` and `localCounts`, and Labels' `Label` and CountMap's `CountMap`, whose Defs
layers (`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk`, `ProveDogDefs.ProveDog.RegularPaving.Labels`,
`ProveDogDefs.ProveDog.RegularPaving.CountMap`) it imports and whose namespaces it opens in place of the v4.32
development's `L1MDE.MergeWalk`, `L1MDE.Labels` and `L1MDE.CountMap`; no definition here uses ThresholdPaving or
Exact, so this layer neither imports them nor opens their namespaces. The Mathlib file is the one the definition needs
(`Set`, with its `∅`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Pipeline

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

/-- The partitions' emitted subtrees: partition `p`'s local walk `W(delta)` over its stored labels `x0 :: rest`
(in left-right order), or nothing for an empty partition (`L p = none`). -/
noncomputable def localEmitted (δ cap : ℕ) (part : Label → ℕ) (c : CountMap) (L : ℕ → Option (Label × List Label))
    (p : ℕ) : Set Label :=
  match L p with
  | none => ∅
  | some (x0, rest) => emittedD δ cap (localCounts part p c) x0 rest

end ProveDog.DecisionTheory.L1MDE.Pipeline
