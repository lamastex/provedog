/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# Thm-Consistency and Thm-Coarsen on the book's cube root box: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube. This is the `ProveDogDefs` layer: the definitions,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyCube`) and
the proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube`).

Split from the v4.32 development's module `ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube` (already at its
home; the namespace `ProveDog.DecisionTheory.L1MDE.ConsistencyCube` is unchanged). Its eight definitions are moved
here verbatim, in source order, with the source's `noncomputable` marks and its `section Affine` and `variable` lines,
except that `boxCell`, `boxOcell` and `boxPpt` are now marked `noncomputable` (each is built from a noncomputable
definition, which the Lean v4.36 toolchain requires to be marked):
`toBox` (the affine bijection `A y = xlo + (s/2)(y + 1)` from the cube `[-1,1)^d` onto the root box `[xlo, xlo + s)^d`),
`ofBox` (its inverse), `boxHomeo` (`A⁻¹` as a homeomorphism of `ℝ^d`), `boxCell` (the book's cell of a label,
`A⁻¹ ⁻¹' cell q`), `boxOcell` and `boxPpt` (CorCoarsen's padded cells and partitions carried by `A`), `bookCmap`
(CorCoarsen's count map of the points' images under `A⁻¹`) and `BookTerminal` (ConsistencyDinf's `SEBTerminalD` on those
images; a `Prop`, computable as in the source).

It also holds eight theorems, because one definition needs them: the four proof fields of `boxHomeo` are `toBox_ofBox`,
`ofBox_toBox`, `continuous_ofBox` and `continuous_toBox`, and the proofs of the first two use `toBox_apply`,
`ofBox_apply`, `side_half_mul` and `half_side_mul`. Since a definition's body uses them, all eight sit here, with their
source proofs and docstrings, in source order just before `boxHomeo`, and are not in the Statements layer.
`comp_toBox_ofBox` and `measurable_ofBox`, which the source places among them, are not needed by any body and stay in
the Statements and proof layers.

The bodies name Cube's `cell` (the old `VC.RegularPaving`), CorCoarsen's `ocell`, `ppt` and `cmap`, CountMap's
`CountMap` and ConsistencyDinf's `SEBTerminalD`, from their Defs layers, which this file imports directly. It opens
`ProveDog.RegularPaving.Cube` and `ProveDog.DecisionTheory.VC.CorCoarsen` in place of the source's shared
`ProveDog.DecisionTheory.VC.RP` (which is not opened: it holds only deprecated aliases of old theorem names),
`ProveDog.RegularPaving.CountMap` in place of ProveDog's v4.32 development module `L1MDE.CountMap`, and ConsistencyDinf
selectively, for its definition `SEBTerminalD` only. GDepthFinite's `cmap` and Aspect's `cell`, of the same spellings
and in the import closure, are not opened. Mathlib: the homeomorphisms (`Mathlib.Topology.Homeomorph.Defs`), the
topology of `ℝ` and of `Fin d → ℝ` with the continuity of the ring operations (`Mathlib.Topology.Algebra.Ring.Real`),
and the tactic files of the eight theorems' `fun_prop` (`continuous_toBox`, `continuous_ofBox`) and `ring`
(`toBox_ofBox`, `ofBox_toBox`). The source proved the two continuity lemmas by `first | fun_prop | exact <term>`;
`fun_prop` closes both at Mathlib v4.36, so the term fallbacks, never elaborated, are dropped.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ConsistencyCube

open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Cube ProveDog.RegularPaving.CountMap
open ProveDog.DecisionTheory.L1MDE.ConsistencyDinf (SEBTerminalD)

/-! ### The affine bijection `A y = xlo + (s/2)(y + 1)` from `[-1,1)^d` onto the cube root box -/

section Affine

variable {d : ℕ}

/-- `A y = xlo + (s/2)(y + 1)`: the affine bijection from the cube `[-1,1)^d` onto the root box `[xlo, xlo + s)^d`. -/
noncomputable def toBox (xlo : Fin d → ℝ) (s : ℝ) (y : Fin d → ℝ) : Fin d → ℝ := fun i => xlo i + s / 2 * (y i + 1)

/-- `A⁻¹ x = (2/s)(x - xlo) - 1`, from the root box back to `[-1,1)^d`. -/
noncomputable def ofBox (xlo : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => 2 / s * (x i - xlo i) - 1

theorem toBox_apply (xlo : Fin d → ℝ) (s : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    toBox xlo s y i = xlo i + s / 2 * (y i + 1) := rfl

theorem ofBox_apply (xlo : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    ofBox xlo s x i = 2 / s * (x i - xlo i) - 1 := rfl

theorem side_half_mul {s : ℝ} (hs : s ≠ 0) : s / 2 * (2 / s) = 1 := by
  rw [div_mul_div_comm, mul_comm s 2]
  exact div_self (mul_ne_zero two_ne_zero hs)

theorem half_side_mul {s : ℝ} (hs : s ≠ 0) : 2 / s * (s / 2) = 1 := by
  rw [mul_comm]
  exact side_half_mul hs

/-- `A (A⁻¹ x) = x`. -/
theorem toBox_ofBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (x : Fin d → ℝ) : toBox xlo s (ofBox xlo s x) = x := by
  funext i
  rw [toBox_apply, ofBox_apply]
  calc xlo i + s / 2 * (2 / s * (x i - xlo i) - 1 + 1) = xlo i + s / 2 * (2 / s) * (x i - xlo i) := by ring
    _ = x i := by rw [side_half_mul hs]; ring

/-- `A⁻¹ (A y) = y`. -/
theorem ofBox_toBox (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) (y : Fin d → ℝ) : ofBox xlo s (toBox xlo s y) = y := by
  funext i
  rw [ofBox_apply, toBox_apply]
  calc 2 / s * (xlo i + s / 2 * (y i + 1) - xlo i) - 1 = 2 / s * (s / 2) * (y i + 1) - 1 := by ring
    _ = y i := by rw [half_side_mul hs]; ring

theorem continuous_toBox (xlo : Fin d → ℝ) (s : ℝ) : Continuous (toBox xlo s) := by
  refine continuous_pi fun i => ?_
  show Continuous fun y : Fin d → ℝ => xlo i + s / 2 * (y i + 1)
  fun_prop

theorem continuous_ofBox (xlo : Fin d → ℝ) (s : ℝ) : Continuous (ofBox xlo s) := by
  refine continuous_pi fun i => ?_
  show Continuous fun x : Fin d → ℝ => 2 / s * (x i - xlo i) - 1
  fun_prop

/-- `A⁻¹` as a homeomorphism of `ℝ^d` (side `s ≠ 0`). -/
noncomputable def boxHomeo (xlo : Fin d → ℝ) {s : ℝ} (hs : s ≠ 0) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := ofBox xlo s
  invFun := toBox xlo s
  left_inv := toBox_ofBox xlo hs
  right_inv := ofBox_toBox xlo hs
  continuous_toFun := continuous_ofBox xlo s
  continuous_invFun := continuous_toBox xlo s

end Affine

variable {d : ℕ} [NeZero d]

/-! ### The book's cells of the cube root box -/

/-- **The book's cell of the label `q`** on the cube root box `[xlo, xlo + s)^d`: `A '' cell q` (`boxCell_eq_image`),
written as the preimage under `A⁻¹`. -/
noncomputable def boxCell (xlo : Fin d → ℝ) (s : ℝ) (q : List Bool) : Set (Fin d → ℝ) := ofBox xlo s ⁻¹' cell (d := d) q

/-- The book's cells with an empty padding cell `none` (CorCoarsen's `ocell`, carried by `A`). -/
noncomputable def boxOcell (xlo : Fin d → ℝ) (s : ℝ) (v : Option (List Bool)) : Set (Fin d → ℝ) := ofBox xlo s ⁻¹' ocell (d := d) v

/-- The `m` cells of the partition of `I` on the cube root box: CorCoarsen's `ppt m I` carried by `A`. -/
noncomputable def boxPpt (xlo : Fin d → ℝ) (s : ℝ) (m : ℕ) (I : Finset (List Bool)) (j : Fin m) : Set (Fin d → ℝ) :=
  ofBox xlo s ⁻¹' ppt (d := d) m I j

/-! ### The book's counts, and SEBTreeMC on the cube root box -/

/-- The depth-`D` count table of the points `x` on the book's cells: each point counted at the depth-`D` label of its
book cell (CorCoarsen's `cmap` of the images under `A⁻¹`). -/
noncomputable def bookCmap {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (D : ℕ) (x : Fin n → Fin d → ℝ) : CountMap :=
  cmap D (fun j => ofBox xlo s (x j))

/-- **A terminal state of SEBTreeMC on the cube root box** with depth cap `D ≤ ∞` (`some D` or `none`), count limit
`cap` and leaf cap `mbar`, any tie-breaking, either stop: ConsistencyDinf's `SEBTerminalD` on the book's counts (the
points' labels under `A⁻¹`, `mass_bookCmap`, `nodeCnt_box_eq_cnt`). -/
def BookTerminal {n : ℕ} (xlo : Fin d → ℝ) (s : ℝ) (Dopt : Option ℕ) (cap mbar : ℕ) (x : Fin n → Fin d → ℝ)
    (S : Finset (List Bool)) : Prop :=
  SEBTerminalD Dopt cap mbar (fun j => ofBox xlo s (x j)) S

end ProveDog.DecisionTheory.L1MDE.ConsistencyCube
