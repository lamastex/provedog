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
# The minimum-distance estimate: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance. Of the three layers (definitions, statements, proofs),
this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.MinDistance`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.MinDistance`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.MinDistance` of the v4.32 development. The one definition, `L1`
(the `L1` distance between mass functions over a finite type), is moved here verbatim, from the shared namespace
`ProveDog.DecisionTheory` to the per-module namespace `ProveDog.DecisionTheory.MinDistance`. Its body uses no
theorem. It is kept as the source defines it: the unification of the three total variations (ScheffeFinite's `tv`,
`L1 = 2 * tv`, `yatracosSet` = `scheffeSet`) is deferred. `L1` uses no declaration of ScheffeFinite, so this layer
does not import ScheffeFinite's Defs layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.MinDistance

open Finset

variable {X : Type*} [Fintype X]

/-- L1 distance between mass functions over a finite type (`= 2 * TV`). -/
noncomputable def L1 (p q : X → ℝ) : ℝ := ∑ x, |p x - q x|

end ProveDog.DecisionTheory.MinDistance
