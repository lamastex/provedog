/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Image

/-!
# Consistency by coarsening: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Coarsen (all four declarations are ours, `nodeUnion` and `shallowNodes` as
the module's local names; three layers: definitions, statements, proofs). This is the `ProveDogDefs` layer: the
definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.VC.Coarsen`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.Coarsen`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.Coarsen` (in the v4.32 development). The two definitions, the
union `nodeUnion` of the cells of a finite set of nodes and the nodes `shallowNodes` of the cells of depth less than `k`
of a labelled partition, are moved here verbatim, in source order, `noncomputable` exactly as the source marks them
(`shallowNodes` only), from the shared namespace `ProveDog.DecisionTheory.VC` to the per-module namespace
`ProveDog.DecisionTheory.VC.Coarsen`. The source's `variable` line is kept, so each takes the source's binders in the
source's order. Of the source's `open` lines, their bodies need `Finset` (for `univ`) and `open scoped Classical`: the
image of `shallowNodes` takes its decidable equality from it. Neither body uses a theorem.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.Coarsen

open Finset
open scoped Classical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The union of the cells of a finite set of nodes. -/
def nodeUnion {V : Type*} (cell : V → Set X) (T : Finset V) : Set X := ⋃ v ∈ T, cell v

/-- The nodes of the cells of depth less than `k` of a partition labelled by `lab`. -/
noncomputable def shallowNodes {V : Type*} {m : ℕ} (dep : V → ℕ) (lab : Fin m → V) (k : ℕ) : Finset V :=
  (univ.filter (fun j => dep (lab j) < k)).image lab

end ProveDog.DecisionTheory.VC.Coarsen
