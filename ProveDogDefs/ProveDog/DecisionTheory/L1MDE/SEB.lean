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
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Notation

/-!
# Lem-SEB, SEBTreeMC reaches the threshold paving: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEB (the three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEB`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.SEB`). It holds no theorem.

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.SEB` (already at its home). The
two definitions are moved here verbatim, in source order, in the unchanged namespace
`ProveDog.DecisionTheory.L1MDE.SEB`: Dfn-SEB's count criterion `CountCrit`, and the priority `psiD` of the threshold
section (`ψ_D`: the count at depth `< D`, else `-1`), `noncomputable` as in the source (it reads `mass`). No
definition body uses a theorem. The labels, count maps and split sets are Labels', CountMap's and ThresholdPaving's
(`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...CountMap`, `...ThresholdPaving`), whose namespaces are opened in
place of the v4.32 development's `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving`; no definition here uses
Exact or PQThreshold, so this layer neither imports them nor opens their namespaces. Its Mathlib files are the ones the
bodies use (`Finset` and its membership, and the notation `ℤ`): the integers' `-1` and the cast from `ℕ` are core's.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.SEB

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

/-! ### The count criterion, and the proof's steps without (G) -/

/-- Dfn-SEB's count criterion at the paving with split set `S`: every splittable leaf (depth `< D`) holds at most
`cap` points. It holds vacuously when no leaf is splittable. -/
def CountCrit (D cap : ℕ) (c : CountMap) (S : Finset Label) : Prop :=
  ∀ v ∈ leavesOf S, v.length < D → mass c v ≤ cap

/-! ### Without (G): SEBTreeMC as the splitting queue of `ψ_D` -/

/-- The priority `ψ_D` of the threshold section: a node of depth `< D` has its count, a deeper node `-1`. -/
noncomputable def psiD (D : ℕ) (c : CountMap) (u : Label) : ℤ := if u.length < D then (mass c u : ℤ) else -1

end ProveDog.DecisionTheory.L1MDE.SEB
