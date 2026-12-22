/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-!
# Cor-Coarsen, the threshold merge is consistent: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen (every declaration is ours; three layers: definitions,
statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.CorCoarsen`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.CorCoarsen` (in the v4.32 development). The fourteen definitions
move from the namespace `ProveDog.DecisionTheory.VC.RP` (shared with the old `VC.RegularPaving`) to the per-module
namespace `ProveDog.DecisionTheory.VC.CorCoarsen`, and are otherwise moved here verbatim, in source order,
`noncomputable` as the source marks them plus on `ppt` (it uses the noncomputable `ocell` of a noncomputable `plab`):
the midpoint `mid` and the point location `locate` in the cube's regular paving; the padded cell hierarchy `ocell`,
`odep`, `oshallow`; the tree selection `Good`, `sel`; the leaf labelling `leafLab`, `plab` and the partitions `ppt`; the
good trees `goodFam`; the sample's count map `cmap`; the leaf bound `mb`; and, in the source's `section Main` with its
`variable` line, the internal nodes `thr` of the threshold paving. No body uses a theorem of ours.

The closure's definitions they name now live in per-module namespaces, which this file opens: the geometric cell's
`axis`, `box`, `cell` and `shallow` (`ProveDog.RegularPaving.Cube`, the old `VC.RegularPaving`), `CountMap` and
`countOf` (`ProveDog.RegularPaving.CountMap`), `AncClosed`, `leavesOf` and `internalSet`
(`ProveDog.RegularPaving.ThresholdPaving`), and `firstN` (`ProveDog.DecisionTheory.VC.GlivenkoCantelli`). `open
scoped Classical` is kept: `sel` and `goodFam` take the decidability of `Good` from it. `Finset.equivFin`
(`Mathlib.Data.Fintype.EquivFin`) is `leafLab`'s, `Finset.image` and `Finset.powerset` are `oshallow`'s and
`goodFam`'s, and the measure-theory import is the one the `variable` line of `section Main` names (`Measure`,
`IsProbabilityMeasure`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.CorCoarsen

open MeasureTheory
open ProveDog.RegularPaving.Cube ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.VC.GlivenkoCantelli
open scoped Classical

variable {d : ℕ} [NeZero d]

/-! ### Point location in the regular paving -/

/-- The midpoint of the split of the cell of `q`. -/
noncomputable def mid (q : List Bool) : ℝ :=
  (box (d := d) q).1 (axis (d := d) q.length) + (box (d := d) q).2 (axis (d := d) q.length) / 2

/-- The depth-`L` label of the cell holding `x` (for `x` in the root box). -/
noncomputable def locate (x : Fin d → ℝ) : ℕ → List Bool
  | 0 => []
  | L + 1 => decide (mid (d := d) (locate x L) ≤ x (axis (d := d) (locate x L).length)) :: locate x L

/-! ### The partitions: the leaves of a tree, padded with empty cells -/

/-- The cell hierarchy with an empty padding cell `none`. -/
def ocell : Option (List Bool) → Set (Fin d → ℝ)
  | none => ∅
  | some q => cell q

/-- The depth of a node of the padded hierarchy (the padding cell has depth `0`). -/
def odep : Option (List Bool) → ℕ
  | none => 0
  | some q => q.length

/-- The padded nodes of depth less than `k`. -/
noncomputable def oshallow (k : ℕ) : Finset (Option (List Bool)) :=
  (insert none ((shallow k).image some)).filter (fun v => odep v < k)

/-- `I` is a tree (ancestor-closed) with at most `m` leaves. -/
def Good (m : ℕ) (I : Finset (List Bool)) : Prop := AncClosed (· ∈ I) ∧ (leavesOf I).card ≤ m

/-- `I` if it is good, the root alone otherwise. -/
noncomputable def sel (m : ℕ) (I : Finset (List Bool)) : Finset (List Bool) := if Good m I then I else ∅

/-- The `j`-th leaf of `I`, or the padding. -/
noncomputable def leafLab (I : Finset (List Bool)) (j : ℕ) : Option (List Bool) :=
  if h : j < (leavesOf I).card then some ((leavesOf I).equivFin.symm ⟨j, h⟩).1 else none

/-- The labels of the `m` cells of the partition of `I`. -/
noncomputable def plab (m : ℕ) (I : Finset (List Bool)) (j : Fin m) : Option (List Bool) :=
  leafLab (sel m I) j.1

/-- The `m` cells of the partition of `I`: the leaves of its tree, padded with empty cells. -/
noncomputable def ppt (m : ℕ) (I : Finset (List Bool)) (j : Fin m) : Set (Fin d → ℝ) := ocell (plab m I j)

/-! ### Condition (b): the partitions with at most `m` leaves, counted -/

/-- The good trees: all of them are sets of nodes shallower than `m`. -/
noncomputable def goodFam (m : ℕ) : Finset (Finset (List Bool)) := (shallow m).powerset.filter (Good m)

/-! ### The sample's count map, and condition (M2) -/

/-- The count map of a sample at depth `D`: each point counted at its depth-`D` label. -/
noncomputable def cmap {n : ℕ} (D : ℕ) (x : Fin n → Fin d → ℝ) : CountMap :=
  countOf ((List.finRange n).map fun j => locate (x j) D)

/-! ### Cor-Coarsen -/

/-- The leaf bound `m_n = 1 + D_n floor(n / (cap_n + 1))` of the threshold paving (M1). -/
def mb (D cap : ℕ → ℕ) (n : ℕ) : ℕ := 1 + D n * (n / (cap n + 1))

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The internal nodes of `s*_n`: the nodes shallower than `D_n` holding more than `cap_n` of the first `n` points. -/
noncomputable def thr (D cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : Finset (List Bool) :=
  internalSet (cap n) (cmap (D n) (firstN ξ n ω)) (D n)

end Main

end ProveDog.DecisionTheory.VC.CorCoarsen
