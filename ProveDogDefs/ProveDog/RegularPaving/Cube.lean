/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.List

/-!
# The cells of the regular pavings of the cube `[-1,1)^d`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Cube (the geometric cell). Of the three layers (definitions, statements,
proofs), this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Cube`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Cube`). It
holds no theorem.

Split from `ProveDog.DecisionTheory.VC.RegularPaving` of the v4.32 development. The definitions move from the
namespace `ProveDog.DecisionTheory.VC.RP` (shared with CorCoarsen) to the per-module namespace
`ProveDog.RegularPaving.Cube`, and are moved here verbatim, in source order, with the source's one `noncomputable`
mark (`box`), except `upTo` and `shallow` (their Mathlib form, below): `axis` (the coordinate split at depth `L`,
`L % d`), `box` (the lower corner and the widths of the box of a reversed path), `cell` (its half-open box), `nsplit`
(the number of splits along a coordinate on the way to the cell), `upTo` (the reversed paths of length at most `n`)
and `shallow` (those of length less than `k`). No body uses a theorem of ours.

`upTo` and `shallow` take their Mathlib form, written here so that the Defs layer is final: each is the toFinset of
Mathlib's finite set, `List.finite_length_le Bool n` and `List.finite_length_lt Bool k`
(`Mathlib.Data.Set.Finite.List`), so both are `noncomputable`. The source built them by recursion (`upTo`) and a filter
(`shallow`); every user here takes only the finset and its membership (`mem_upTo`, `mem_shallow`, whose statements are
unchanged), and none computes with them. The source's one import, `VC.Coarsen`, is used by no declaration and is cut, so
this module imports narrow Mathlib only and no DecisionTheory module (a RegularPaving home): the reals, the set-builder
notation, `Function.update`, and the finite sets of lists.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Cube

open Finset

variable {d : ℕ} [NeZero d]

/-- The coordinate split at depth `L`. -/
def axis (L : ℕ) : Fin d := ⟨L % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩

/-- The lower corner and the widths of the box of a reversed path. -/
noncomputable def box : List Bool → (Fin d → ℝ) × (Fin d → ℝ)
  | [] => (fun _ => -1, fun _ => 2)
  | b :: q =>
      ( Function.update (box q).1 (axis q.length)
          (if b then (box q).1 (axis q.length) + (box q).2 (axis q.length) / 2 else (box q).1 (axis q.length))
      , Function.update (box q).2 (axis q.length) ((box q).2 (axis q.length) / 2) )

/-- The cell of a reversed path: the half-open box. -/
def cell (q : List Bool) : Set (Fin d → ℝ) :=
  {x | ∀ i, (box q).1 i ≤ x i ∧ x i < (box q).1 i + (box q).2 i}

/-- The number of splits along coordinate `i` on the way to the cell. -/
def nsplit (i : Fin d) : List Bool → ℕ
  | [] => 0
  | _ :: q => nsplit i q + if axis (d := d) q.length = i then 1 else 0

/-- The reversed paths of length at most `n`. -/
noncomputable def upTo (n : ℕ) : Finset (List Bool) := (List.finite_length_le Bool n).toFinset

/-- The shallow nodes: the reversed paths of length less than `k`. -/
noncomputable def shallow (k : ℕ) : Finset (List Bool) := (List.finite_length_lt Bool k).toFinset

end ProveDog.RegularPaving.Cube
