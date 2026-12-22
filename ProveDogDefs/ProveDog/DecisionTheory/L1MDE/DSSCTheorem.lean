/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Thm-DSSC as written: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem (beside DSSC and DSSCConditions). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCTheorem`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem`). It holds no theorem.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem` (already at its home, in the
namespace `ProveDog.DecisionTheory.L1MDE.DSSCTheorem`, which is unchanged). The definitions are moved here verbatim, in
source order, each with the source's `noncomputable` mark: `roundRows` (the round's rows after its three steps,
MinimiseLeaves last), `roundTotal` (the total for an ordered pair: each partition's scan entry, entered once), `countA`
(`N_{θ,ϑ}`), `kstar` (`κ*`), `devTerm` (the driver's term) and `deltaTau` (`Δ_τ`). No definition body uses a theorem of
the module. The labels and `AncOrSelf` (with its `Decidable` instance, used by `kstar`) are Labels'
(`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace `ProveDog.RegularPaving.Labels` is opened in place of
the v4.32 development module `L1MDE.Labels`. `minimiseStack` is Canonical's, `scanCount` Scan's and `rowsInt`
PathRefine's, from their Defs layers; each is opened selectively at its new namespace
(`ProveDog.RegularPaving.Canonical`, `ProveDog.DecisionTheory.L1MDE.Scan`, `ProveDog.DecisionTheory.L1MDE.PathRefine`)
in place of the v4.32 development modules `L1MDE.Canonical`, `L1MDE.Scan` and `L1MDE.PathRefine`. No definition uses
CountMap, ThresholdPaving, DSSC, MergeNoG, MergeWalk, SparseUnion, DSSCConditions, Aspect or Locate, so this layer
neither imports nor opens them. Mathlib: `ℝ` with its order, `max`, the cast from `ℕ` and division
(`Mathlib.Basic.Real.Basic`), and `|·|` (`Mathlib.Algebra.Order.Group.Unbundled.Abs`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCTheorem

open ProveDog.RegularPaving.Labels
open ProveDog.DecisionTheory.L1MDE.Scan (scanCount)
open ProveDog.RegularPaving.Canonical (minimiseStack)
open ProveDog.DecisionTheory.L1MDE.PathRefine (rowsInt)

variable {X ι : Type*}

/-! ### The round, the totals, the counts -/

/-- The round's rows after its three steps ("One round"): `C` lists `cl(N)`, the cells `keep` drops are skipped, and
MinimiseLeaves merges sibling rows `(c, (f_k(c))_k)` with equal vectors. Their cells are `c_1 ≺ ... ≺ c_M`. -/
noncomputable def roundRows [DecidableEq (ι → ℝ)] (f : ι → Label → ℝ) (C : List Label) (keep : Label → Bool) :
    List (Label × (ι → ℝ)) :=
  minimiseStack ((C.filter keep).map fun u => (u, fun k => f k u))

/-- The total for the ordered pair `(θ, ϑ)` ((E)): each partition's count-matrix entry, the scan over its records from
pointer `0` (Scan's `scanCount`), entered once. -/
noncomputable def roundTotal (cs : List Label) (g : ι → Label → ℝ) (θ ϑ : ι) (parts : List (List (Label × ℕ))) : ℕ :=
  (parts.map fun p => scanCount cs g θ ϑ 0 p).sum

/-- `N_{θ,ϑ}`: the number of validation points of the root box in `A_{θ,ϑ} = {f_θ > f_ϑ}` (each at its depth-`D`
label; outside the root box every state is `0`, so no other point lies in `A_{θ,ϑ}`). -/
noncomputable def countA (pts : List X) (inBox : X → Bool) (lab : X → Label) (f : ι → Label → ℝ) (θ ϑ : ι) : ℕ :=
  ((pts.filter inBox).map fun x => if f ϑ (lab x) < f θ (lab x) then 1 else 0).sum

/-- `κ*(ℓ)`: the number of validation points of the root box in the cell `ℓ`. -/
noncomputable def kstar (pts : List X) (inBox : X → Bool) (lab : X → Label) (l : Label) : ℕ :=
  ((pts.filter inBox).map fun x => if AncOrSelf l (lab x) then 1 else 0).sum

/-- The driver's term `|∫_{A_{θ,ϑ}} f_τ - N_{θ,ϑ}/φn|`, the integral the cell sum `rowsInt` over the rows `F`. -/
noncomputable def devTerm (V : ℝ) (n : ℕ) (F : List (Label × (ι → ℝ))) (Ncnt : ι → ι → ℕ) (θ ϑ τ : ι) : ℝ :=
  |rowsInt V θ ϑ τ F - (Ncnt θ ϑ : ℝ) / (n : ℝ)|

/-- `Δ_τ`: the largest term over the round's ordered pairs `θ ≠ ϑ`, listed in `prs` (`0` for none). -/
noncomputable def deltaTau (V : ℝ) (n : ℕ) (F : List (Label × (ι → ℝ))) (Ncnt : ι → ι → ℕ) (prs : List (ι × ι))
    (τ : ι) : ℝ :=
  (prs.map fun pr => devTerm V n F Ncnt pr.1 pr.2 τ).foldr max 0

end ProveDog.DecisionTheory.L1MDE.DSSCTheorem
