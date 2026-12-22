/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The finite Scheffe identity and TV = (1/2) L1: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.ScheffeFinite. Of the three layers (definitions, statements, proofs),
this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.ScheffeFinite`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.ScheffeFinite`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.ScheffeFinite` of the v4.32 development. The definitions `tv`
(discrete total variation, half the `L1` distance) and `scheffeSet` (the Scheffe set `{x : q x < p x}`) are moved
here verbatim, from the shared namespace `ProveDog.DecisionTheory` to the per-module namespace
`ProveDog.DecisionTheory.ScheffeFinite`. Neither body uses a theorem of the module. The module is a partial upstream
split; it stays whole at this home.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.ScheffeFinite

open Finset

variable {α : Type*} [Fintype α]

/-- Discrete total-variation distance: half the `L1` distance between mass functions. -/
noncomputable def tv (p q : α → ℝ) : ℝ := (1 / 2) * ∑ x, |p x - q x|

/-- The Scheffe set `A* = {x : q x < p x}` (where `p` exceeds `q`). -/
noncomputable def scheffeSet (p q : α → ℝ) : Finset α :=
  Finset.univ.filter (fun x => q x < p x)

end ProveDog.DecisionTheory.ScheffeFinite
