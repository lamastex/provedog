/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Order.Basic

/-!
# Thm-Consistency, SEBTreeMC is `L_1`-consistent: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Consistency`) and the
proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency`). It holds no theorem.

Split from the v4.32 development's module at this home (which already declared in the namespace
`ProveDog.DecisionTheory.L1MDE.Consistency`). Its one definition is moved here verbatim, in the same namespace, inside
the source's `section Run` with its `variable` line: `SEBTerminal`, a terminal state of SEBTreeMC (the split set at the
stop of a run of the `ψ_D` queue from the root, any tie-breaking, either stop). It is a `Prop`, not marked
`noncomputable`, as in the source, and its body uses no theorem. The source's module-level `variable {d : ℕ} [NeZero d]`
and its `open scoped ENNReal Classical` are not needed by it and are not repeated here.

`SEBTerminal` names PQThreshold's `SplitRun`, SEB's count criterion `CountCrit` and priority `psiD`, ThresholdPaving's
`leavesOf`, CountMap's `CountMap` and Labels' `Label`, from their Defs layers, whose per-module namespaces this file
opens in place of the source's (ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap` and
`L1MDE.ThresholdPaving`; the selective opens of PQThreshold and SEB, which now name their definitions only). Its Mathlib
files are the ones the body uses: `Finset`, its empty set and `Finset.card`, and the linear order on `ℤ` at which
`SplitRun` reads the priority `psiD` (`Mathlib.Data.Int.Order.Basic`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Consistency

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)

/-! ### SEBTreeMC's terminal states, and how much a shallow leaf holds -/

section Run

variable {D cap mbar : ℕ} {c : CountMap}

/-- **A terminal state of SEBTreeMC** (Dfn-SEB, as SEB models it): `S` is the split set at the stop of a run of the
`ψ_D` queue from the root (any tie-breaking), which splits while the count criterion fails and the paving has fewer
than `mbar` leaves, and stops when the count criterion holds or the paving has `mbar` leaves. -/
def SEBTerminal (D cap mbar : ℕ) (c : CountMap) (S : Finset Label) : Prop :=
  ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) ∅ k θ x ∧
    (∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) ∧
    (CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) ∧ θ k = S

end Run

end ProveDog.DecisionTheory.L1MDE.Consistency
