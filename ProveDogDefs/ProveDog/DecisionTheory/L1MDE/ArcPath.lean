/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Erase

/-!
# Thm-ArcPath, the deterministic half: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcPath`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.ArcPath` (namespace `ProveDog.L1MDE.ArcPath`). The three
definitions are moved here verbatim, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.ArcPath`:
`arcLen` (`|a - b|`, the count of the arc-length rule), `ArcStep` (one step of the backtrack under that rule, a cherry
of least `arcLen` merged) and `ArcEvent` (the event of Thm-ArcPath (i), as a hypothesis). No definition body uses a
theorem. The labels, count maps, split sets and cherries are Labels', CountMap's and ThresholdPaving's
(`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...CountMap`, `...ThresholdPaving`), whose namespaces are opened in
place of ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving` and
`L1MDE.Exact`: `IsCherry`, which the source took from Exact, now sits in ThresholdPaving's Defs layer, so no definition
here uses Exact and this layer neither imports it nor opens its namespace. Its Mathlib files are the ones the bodies
use (`ℝ` with its order and the cast from `ℕ`, `|·|`, `Finset.erase`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ArcPath

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

/-! ### The arc-length rule and the event -/

/-- `|a - b|`: the difference of the training counts of the two children of `u`, `n'` times the length of the step that
merges `u` (Lem-Arc (i), `CertifiedSearch.cherry_step`). -/
noncomputable def arcLen (c : CountMap) (u : Label) : ℝ :=
  |(mass c (false :: u) : ℝ) - (mass c (true :: u) : ℝ)|

/-- One step of Phase 4's backtrack under the arc-length rule: merge a cherry of least `|a - b|`. Ties are left open,
so the heap code's tie-break is one case among all. -/
def ArcStep (c : CountMap) (S S' : Finset Label) : Prop :=
  ∃ u, IsCherry S u ∧ (∀ v, IsCherry S v → arcLen c u ≤ arcLen c v) ∧ S' = S.erase u

/-- The event of Thm-ArcPath (i), as a hypothesis (its probability stays in the text): with `P` the split set of `pi_f`
and `T` that of `s*`, `s*` refines `pi_f`, every split node of `s*` inside a leaf of `pi_f` has `|a - b| <= t`, and
every cross cherry, a node of `pi_f` whose two children are leaves of `pi_f`, has `|a - b| > t`. -/
def ArcEvent (c : CountMap) (P T : Finset Label) (t : ℝ) : Prop :=
  P ⊆ T ∧ (∀ u ∈ T, u ∉ P → arcLen c u ≤ t) ∧
    ∀ u ∈ P, (false :: u) ∉ P → (true :: u) ∉ P → t < arcLen c u

end ProveDog.DecisionTheory.L1MDE.ArcPath
