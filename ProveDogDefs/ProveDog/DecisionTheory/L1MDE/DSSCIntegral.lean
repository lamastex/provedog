/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Thm-DSSC (ii) with the Lebesgue integral: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral (beside DSSCTheorem). This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCIntegral`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral`). It holds no theorem.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral` (already at its home, in the
namespace `ProveDog.DecisionTheory.L1MDE.DSSCIntegral`, which is unchanged). The definitions are moved here verbatim, in
source order, each with the source's `noncomputable` mark: `rowDev` (the deviation `[c ⊒ v] (p.2 τ - a)` of a row at a
label), `stateHist` (the state `T k` as a function on `R^d`: CellIntegral's histogram over the leaves of `T k`),
`yatSet` (`A_{θ,ϑ} = {f_θ > f_ϑ}`, a set of points of `R^d`), `rowSet` (the union of the book's cells of the rows whose
`θ` entry exceeds their `ϑ` entry), `devTermLeb` (the driver's term with the Lebesgue integral) and `deltaTauLeb` (`Δ_τ`
with the Lebesgue integral). No definition body uses a theorem of the module. The labels and `AncOrSelf` (with its
`Decidable` instance, used by `rowDev`) are Labels' (`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace
`ProveDog.RegularPaving.Labels` is opened in place of the v4.32 development module `L1MDE.Labels`. `leavesOf` is
ThresholdPaving's, `hist` CellIntegral's and `bookCell` Locate's, from their Defs layers; each is opened selectively at
its namespace (`ProveDog.RegularPaving.ThresholdPaving`, in place of the v4.32 development module
`L1MDE.ThresholdPaving`; `ProveDog.RegularPaving.CellIntegral` and `ProveDog.RegularPaving.Locate`, unchanged). No
definition uses CountMap, MergeNoG, Scan, SparseUnion, Canonical, PathRefine, DSSCConditions, DSSCTheorem or Aspect, so
this layer neither imports nor opens them. Mathlib: `ℝ` with its order, `max`, the cast from `ℕ` and division
(`Mathlib.Basic.Real.Basic`), `|·|` (`Mathlib.Algebra.Order.Group.Unbundled.Abs`), Lebesgue measure `volume` on
`Fin d → ℝ` (the product measure space, `Mathlib.MeasureTheory.Constructions.Pi`, of `volume` on `ℝ`,
`Mathlib.MeasureTheory.Measure.Lebesgue.Basic`) and the Bochner integral with its set-integral notation
(`Mathlib.MeasureTheory.Integral.Bochner.Basic`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCIntegral

open MeasureTheory
open ProveDog.RegularPaving.Labels
open ProveDog.RegularPaving.ThresholdPaving (leavesOf)
open ProveDog.RegularPaving.Locate (bookCell)
open ProveDog.RegularPaving.CellIntegral (hist)

variable {ι : Type*}

/-! ### The round's rows: depth and values -/

/-- The deviation `[c ⊒ v] (p.2 τ - a)` of a row `p = (c, p.2)` at the label `v`. -/
noncomputable def rowDev (v : Label) (τ : ι) (a : ℝ) (r : Label × (ι → ℝ)) : ℝ :=
  if AncOrSelf r.1 v then r.2 τ - a else 0

/-! ### The states and their Yatracos sets on `R^d` -/

variable {d : ℕ} [NeZero d]

/-- **The state `T k` as a function on `R^d`**: CellIntegral's histogram over the leaves of `T k`, the value `f k l` on
the book's cell of each leaf `l` (PathRefine's `histVal l`, by `Hist`), `0` off them (the companion monograph's
Dfn-MRP). -/
noncomputable def stateHist (xlo w0 : Fin d → ℝ) (T : ι → Finset Label) (f : ι → Label → ℝ) (k : ι) :
    (Fin d → ℝ) → ℝ :=
  hist xlo w0 (leavesOf (T k)) (f k)

/-- **`A_{θ,ϑ} = {f_θ > f_ϑ}`**, a set of points of `R^d`. -/
def yatSet (xlo w0 : Fin d → ℝ) (T : ι → Finset Label) (f : ι → Label → ℝ) (θ ϑ : ι) : Set (Fin d → ℝ) :=
  {x | stateHist xlo w0 T f ϑ x < stateHist xlo w0 T f θ x}

/-- The union of the book's cells of the rows `F` whose `θ` entry exceeds their `ϑ` entry. -/
def rowSet (xlo w0 : Fin d → ℝ) (F : List (Label × (ι → ℝ))) (θ ϑ : ι) : Set (Fin d → ℝ) :=
  {x | ∃ p ∈ F, p.2 ϑ < p.2 θ ∧ x ∈ bookCell xlo w0 p.1}

/-- The driver's term with the Lebesgue integral, `|∫_{A_{θ,ϑ}} f_τ - N_{θ,ϑ}/n|`. -/
noncomputable def devTermLeb (xlo w0 : Fin d → ℝ) (T : ι → Finset Label) (f : ι → Label → ℝ) (n : ℕ)
    (Ncnt : ι → ι → ℕ) (θ ϑ τ : ι) : ℝ :=
  |(∫ x in yatSet xlo w0 T f θ ϑ, stateHist xlo w0 T f τ x ∂volume) - (Ncnt θ ϑ : ℝ) / (n : ℝ)|

/-- `Δ_τ` with the Lebesgue integral: the largest term over the ordered pairs listed in `prs` (`0` for none). -/
noncomputable def deltaTauLeb (xlo w0 : Fin d → ℝ) (T : ι → Finset Label) (f : ι → Label → ℝ) (n : ℕ)
    (Ncnt : ι → ι → ℕ) (prs : List (ι × ι)) (τ : ι) : ℝ :=
  (prs.map fun pr => devTermLeb xlo w0 T f n Ncnt pr.1 pr.2 τ).foldr max 0

end ProveDog.DecisionTheory.L1MDE.DSSCIntegral
