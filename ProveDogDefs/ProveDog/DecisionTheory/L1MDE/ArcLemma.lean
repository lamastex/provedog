/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Lem-Arc on the book's histograms: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcLemma`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma`). It holds no theorem.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma` of the v4.32 development (namespace unchanged,
`ProveDog.DecisionTheory.L1MDE.ArcLemma`). The five definitions are moved here verbatim, in source order, all
`noncomputable` as the source marks them: `dens` (the book's density value `#(l) / (n' vol(x_l))` on the leaf `l`, the
companion monograph's Dfn-MRP), `stateHist` (CellIntegral's `hist` over the leaves of a split set, with the values
`dens`), `pathHist` (`f_t`, the histogram of the state `θ_t = next^[t] I(s*)` of the backtrack path `P`), `stepL1` (the
`L1` arc length `∫ |f_i - f_{i+1}|` of step `i`) and `pathErr` (`err(t) = ∫ |f_t - f|`). No definition body uses a
theorem of the closure. The labels, count maps and split sets are Labels', CountMap's and ThresholdPaving's, the book's
cells Locate's (`bookCell`) and the histogram CellIntegral's (`hist`), so this layer imports those five Defs layers;
each selective `open` names the definitions the bodies use, at their new namespaces (the source opened ProveDog's v4.32
development modules `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving`; Locate and CellIntegral keep their
namespaces). Its Mathlib files are the ones the bodies use (`ℝ`; Lebesgue measure `volume` on `ℝ` and on `Fin d → ℝ`;
the Bochner integral `∫`; the iterate `f^[n]`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ArcLemma

open MeasureTheory
open ProveDog.RegularPaving.Labels (Label)
open ProveDog.RegularPaving.CountMap (CountMap total mass)
open ProveDog.RegularPaving.ThresholdPaving (leavesOf internalSet)
open ProveDog.RegularPaving.CellIntegral (hist)
open ProveDog.RegularPaving.Locate (bookCell)

variable {d : ℕ} [NeZero d]

/-! ### The histograms of the states of `P` -/

/-- **The book's density value on the leaf `l`** (the companion monograph's Dfn-MRP): `#(l) / (n' vol(x_l))`, with
`#(l) = mass c l`, `n' = total c` and `x_l` the book's cell of `l` (CellIntegral's (6)). -/
noncomputable def dens (xlo w0 : Fin d → ℝ) (c : CountMap) (l : Label) : ℝ :=
  (mass c l : ℝ) / ((total c : ℝ) * (volume (bookCell xlo w0 l)).toReal)

/-- **The histogram of the state with split set `T`**, on `ℝ^d`: CellIntegral's `hist` over the leaves of `T` with the
book's values `dens` (`0` off the leaves' cells). -/
noncomputable def stateHist (xlo w0 : Fin d → ℝ) (c : CountMap) (T : Finset Label) : (Fin d → ℝ) → ℝ :=
  hist xlo w0 (leavesOf T) (dens xlo w0 c)

/-- **`f_t = f_{n', θ_t}`**, the histogram of the state `θ_t = next^[t] I(s*)` of the backtrack path `P`. -/
noncomputable def pathHist (xlo w0 : Fin d → ℝ) (D cap : ℕ) (c : CountMap) (next : Finset Label → Finset Label)
    (t : ℕ) : (Fin d → ℝ) → ℝ :=
  stateHist xlo w0 c (next^[t] (internalSet cap c D))

/-- **The arc length of step `i` of `P`** (Lem-Arc (ii)'s summand): the `L1` distance `∫ |f_i - f_{i+1}|`. -/
noncomputable def stepL1 (xlo w0 : Fin d → ℝ) (D cap : ℕ) (c : CountMap) (next : Finset Label → Finset Label)
    (i : ℕ) : ℝ :=
  ∫ x, |pathHist xlo w0 D cap c next i x - pathHist xlo w0 D cap c next (i + 1) x| ∂volume

/-- **`err(t) = ∫ |f_t - f|`**, the `L1` error of the state `θ_t` against the density `f`. -/
noncomputable def pathErr (xlo w0 : Fin d → ℝ) (D cap : ℕ) (c : CountMap) (next : Finset Label → Finset Label)
    (f : (Fin d → ℝ) → ℝ) (t : ℕ) : ℝ :=
  ∫ x, |pathHist xlo w0 D cap c next t x - f x| ∂volume

end ProveDog.DecisionTheory.L1MDE.ArcLemma
