/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# The cells of the regular pavings of the cube `[-1,1)^d`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Cube (the geometric cell). Of the three layers (definitions, statements,
proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and
a `sorry` body. It imports only its own Defs layer (for `axis`, `box`, `cell`, `nsplit`, `upTo` and `shallow`) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. Its Mathlib imports are the proof module's (less its tactic files), and the source's `variable` and `open` lines
are kept, so each statement elaborates as it does there (the measurable space and the sup metric on `Fin d → ℝ`).

Split after the fact from `ProveDog.DecisionTheory.VC.RegularPaving` of the v4.32 development, written after the
proofs. The ten theorems move from the namespace `ProveDog.DecisionTheory.VC.RP` (shared with CorCoarsen) to the
per-module namespace `ProveDog.RegularPaving.Cube`; the statements are otherwise the source's, character for
character. No theorem sits in the Defs layer. The tenth, `countable_finset_paths` (`Countable (Finset (List Bool))`),
restates Mathlib's instance `Finset.countable`; its statement is kept, so it stays here as a theorem and is marked
deprecated in the proof layer, never deleted. `mem_upTo` and `mem_shallow` keep the source's statements over the Defs
layer's Mathlib forms of `upTo` and `shallow`.

Three more theorems move in from `ProveDog.DecisionTheory.L1MDE.CorMergeNoG` (the Lebesgue volume of the geometric cell
goes to the cell's home): `volume_cell_le_of_dist`, `volume_cell_ne_top` and `volume_cell_small`, statements character
for character as there, under `open scoped ENNReal` for `ℝ≥0∞` and `∞` as there. They use only this module's names and
Mathlib (`Mathlib.MeasureTheory.Measure.Lebesgue.Basic` for `volume` on `Fin d → ℝ`). CorMergeNoG keeps its old names
for them only as deprecated aliases of these.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Cube

open MeasureTheory Finset

variable {d : ℕ} [NeZero d]

lemma box_snd_cons (b : Bool) (q : List Bool) (i : Fin d) :
    (box (b :: q)).2 i = if axis (d := d) q.length = i then (box q).2 i / 2 else (box q).2 i := by
  sorry

/-- The widths: `2 (1/2)^(nsplit i q)`. -/
lemma width_eq (q : List Bool) (i : Fin d) : (box q).2 i = 2 * (1 / 2 : ℝ) ^ nsplit i q := by
  sorry

/-- **The split count is exact**: `nsplit i q = |q| / d + [i < |q| % d]`. -/
lemma nsplit_eq (i : Fin d) (q : List Bool) :
    nsplit i q = q.length / d + if (i : ℕ) < q.length % d then 1 else 0 := by
  sorry

lemma nsplit_ge (i : Fin d) (q : List Bool) : q.length / d ≤ nsplit i q := by
  sorry

lemma measurableSet_cell (q : List Bool) : MeasurableSet (cell (d := d) q) := by
  sorry

/-- **Small cells**: two points of a depth-`L` cell are closer than `2 (1/2)^(L/d)` in the sup metric. -/
lemma dist_lt_of_mem (q : List Bool) {y z : Fin d → ℝ} (hy : y ∈ cell q) (hz : z ∈ cell q) :
    dist y z < 2 * (1 / 2 : ℝ) ^ (q.length / d) := by
  sorry

/-- **The deep cells are small** (the hypothesis `hsmall` of `coarse_tendsto_zero`). -/
lemma small_of_deep : ∀ γ > 0, ∃ k, ∀ q : List Bool, k ≤ q.length →
    ∀ y ∈ cell (d := d) q, ∀ z ∈ cell (d := d) q, dist y z < γ := by
  sorry

lemma mem_upTo (n : ℕ) (q : List Bool) : q ∈ upTo n ↔ q.length ≤ n := by
  sorry

lemma mem_shallow (k : ℕ) (q : List Bool) : q ∈ shallow k ↔ q.length < k := by
  sorry

/-- The node type's finite sets are countable (the instance `coarse_tendsto_zero` asks for). -/
theorem countable_finset_paths : Countable (Finset (List Bool)) := by
  sorry

open scoped ENNReal

/-- A cell whose points are closer than `γ` has diameter at most `γ`, so its volume is at most `γ^d` (Mathlib's
`Real.volume_pi_le_diam_pow`: a set's volume is at most its diameter to the power of the dimension). -/
lemma volume_cell_le_of_dist {q : List Bool} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ y ∈ cell (d := d) q, ∀ z ∈ cell (d := d) q, dist y z < γ) :
    volume (cell (d := d) q) ≤ ENNReal.ofReal (γ ^ d) := by
  sorry

/-- **Every cell has finite volume** (its points are closer than `2`). -/
lemma volume_cell_ne_top (q : List Bool) : volume (cell (d := d) q) ≠ ∞ := by
  sorry

/-- **Lebesgue measure satisfies `hνsmall`**: the deep cells have small volume. -/
lemma volume_cell_small :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → volume (cell (d := d) q) < δ := by
  sorry

end ProveDog.RegularPaving.Cube
