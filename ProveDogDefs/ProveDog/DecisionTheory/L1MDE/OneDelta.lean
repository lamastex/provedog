/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Prop-OneDelta, one deviation for every round: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDelta`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta`). It holds no theorem.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDelta`. The three definitions are moved here
verbatim, in source order and in their source sections (with the same section variables), into the namespace
`ProveDog.DecisionTheory.L1MDE.OneDelta`: `OnPath` (a state of the backtrack path, an iterate of its start),
`yatClass` (the Yatracos class of a finite set of states) and `devOn` (the deviation over a finite class of sets). No
definition body uses a theorem of the module, and none uses a declaration of the closure, so this layer imports no
other Defs layer; the Mathlib files are the ones the bodies use: `Nat.iterate` and its notation, `Finset.image`, the
product of finsets, `Finset.sup'`, and the reals.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.OneDelta

open Finset

/-! ### Under (T): the search stays on one path -/

section Path

variable {S : Type*}

/-- `s` is a state of the backtrack path from `s0`: under (T) each backtrack step merges the least cherry in a fixed
total order, so the next state is a function `next` of the current one, and the path is the orbit of `s0`. -/
def OnPath (next : S → S) (s0 s : S) : Prop := ∃ k, next^[k] s0 = s

end Path

/-! ### The Yatracos class of a set of states, and its deviation -/

section Class

variable {S α : Type*} [DecidableEq α]

/-- The Yatracos class of a finite set `T` of states: the sets `yat θ θ'` of its ordered pairs. -/
def yatClass (yat : S → S → α) (T : Finset S) : Finset α := (T ×ˢ T).image (fun p => yat p.1 p.2)

/-- The deviation over a finite class of sets: the largest `d A` (`0` on the empty class). -/
noncomputable def devOn (d : α → ℝ) (𝒜 : Finset α) : ℝ :=
  if h : 𝒜.Nonempty then 𝒜.sup' h d else 0

end Class

end ProveDog.DecisionTheory.L1MDE.OneDelta
