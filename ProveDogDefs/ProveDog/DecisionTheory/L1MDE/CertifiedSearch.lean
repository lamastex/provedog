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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The certified search: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch. This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CertifiedSearch`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.CertifiedSearch`. The two definitions are moved here verbatim,
in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`: `arc` (the arc length of the
backtrack path between two states, the sum of the step lengths) and `supGap` (the largest gap
`sup_{A ∈ C} |g A - h A|` over a finite nonempty class). No definition body uses a theorem, and neither uses a
declaration of the closure, so this layer imports no other Defs layer; its Mathlib files are the ones the two bodies
use (`Finset.Ico` on `ℕ`, `Finset.sum`, `Finset.sup'`, `|·|` on `ℝ`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.CertifiedSearch

open Finset

/-- The arc length of the path from state `t` to state `t'`: the sum of the step lengths `d i`, `t ≤ i < t'`. -/
def arc (d : ℕ → ℝ) (t t' : ℕ) : ℝ := ∑ i ∈ Ico t t', d i

/-- The largest gap `sup_{A ∈ C} |g A - h A|` over a finite nonempty class of sets. -/
noncomputable def supGap {α : Type*} (C : Finset α) (hC : C.Nonempty) (g h : α → ℝ) : ℝ :=
  C.sup' hC (fun A => |g A - h A|)

end ProveDog.DecisionTheory.L1MDE.CertifiedSearch
