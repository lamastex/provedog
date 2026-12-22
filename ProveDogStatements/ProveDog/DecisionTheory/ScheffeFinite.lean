/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The finite Scheffe identity and TV = (1/2) L1: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.ScheffeFinite. Of the three layers (definitions, statements, proofs),
this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its imports are the proof module's, less the
tactic files, so each statement elaborates here as it does there.

Split after the fact from `ProveDog.DecisionTheory.ScheffeFinite` of the v4.32 development, written after the
proofs. The three theorems move from the shared namespace `ProveDog.DecisionTheory` to the per-module namespace
`ProveDog.DecisionTheory.ScheffeFinite`; their statements are otherwise the source's. Their old names were
`ProveDog.DecisionTheory.scheffe_argmax`, `ProveDog.DecisionTheory.scheffe_eq_half_L1` and
`ProveDog.DecisionTheory.tv_eq_zero_iff_eq`; the proof module keeps each old name, which the texts cite, as a
deprecated alias. The private helper `sum_posPart_eq_scheffe` is no statement: it lives in the proof layer only.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.ScheffeFinite

open Finset

variable {α : Type*} [Fintype α]

/-- **Scheffe, sup half.** The Scheffe set `A*` maximises the signed measure
gap: for every `A`, `∑_{A}(p-q) ≤ ∑_{A*}(p-q)`. -/
theorem scheffe_argmax (p q : α → ℝ) (A : Finset α) :
    ∑ x ∈ A, (p x - q x) ≤ ∑ x ∈ scheffeSet p q, (p x - q x) := by
  sorry

/-- **Scheffe, identity half.** For mass functions of equal total mass, the
signed gap at the Scheffe set equals total variation:
`∑_{A*}(p-q) = tv p q = (1/2) ∑_x |p x - q x|`. -/
theorem scheffe_eq_half_L1 (p q : α → ℝ) (h : ∑ x, p x = ∑ x, q x) :
    ∑ x ∈ scheffeSet p q, (p x - q x) = tv p q := by
  sorry

/-- **Total variation zero iff equal.** `tv p q = 0` iff `p = q` pointwise. -/
theorem tv_eq_zero_iff_eq (p q : α → ℝ) : tv p q = 0 ↔ ∀ x, p x = q x := by
  sorry

end ProveDog.DecisionTheory.ScheffeFinite
