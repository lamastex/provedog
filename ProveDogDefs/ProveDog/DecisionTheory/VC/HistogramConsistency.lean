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

/-!
# Theorem 1 of Lugosi and Nobel (1996): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency (three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramConsistency`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.HistogramConsistency` (in the v4.32 development). The two
definitions, the `γ`-small cell `smallCell` and the coarse region `coarse` of a partition (its cells that are not
`γ`-small, and the region its cells leave uncovered), are moved here verbatim, in source order, from the shared
namespace `ProveDog.DecisionTheory.VC` to the per-module namespace `ProveDog.DecisionTheory.VC.HistogramConsistency`;
the source marks neither `noncomputable`. The source's `variable` line for them is kept, so each takes the source's
binders in the source's order. Of the source's `open` lines, their bodies need `Finset` (for `univ` and `filter`) and
`open scoped Classical`: the filter of `coarse` takes its decidability from it.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.HistogramConsistency

open Finset
open scoped Classical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A cell is `γ`-small when every two of its points are closer than `γ`. -/
def smallCell {m : ℕ} (A : Fin m → Set X) (γ : ℝ) (k : Fin m) : Prop := ∀ y ∈ A k, ∀ z ∈ A k, dist y z < γ

/-- The coarse region of a partition: its cells that are not `γ`-small, and the region its cells leave uncovered. -/
def coarse {m : ℕ} (A : Fin m → Set X) (γ : ℝ) : Set X :=
  (⋃ k ∈ univ.filter (fun k => ¬ smallCell A γ k), A k) ∪ (⋃ k, A k)ᶜ

end ProveDog.DecisionTheory.VC.HistogramConsistency
