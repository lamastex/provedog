/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card

/-!
# Lem-SEB with no depth cap: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite (the three layers: definitions, statements, proofs).
This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBInfinite`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite`). It holds no theorem.

Split from ProveDog's v4.32 development module `ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite` (already at its
home; the namespace `ProveDog.DecisionTheory.L1MDE.SEBInfinite` is unchanged). Its two definitions are moved here
verbatim, in source order: `CountCritInf`, Dfn-SEB's count criterion with no depth cap (every leaf holds at most `cap`
of the all-depth counts `N`), and `SEBTerminalInf`, a terminal state of SEBTreeMC with no depth cap (the split set at
the stop of a run of the splitting queue of `N` from the root, any tie-breaking, either stop). Both are `Prop`s, not
marked `noncomputable`, as in the source, and no body uses a theorem, so no theorem sits in this layer.

The bodies name PQThreshold's `SplitRun`, ThresholdPaving's `leavesOf` and Labels' `Label`, from their Defs layers,
whose namespaces this file opens in place of the source's: the v4.32 development's `L1MDE.Labels` and
`L1MDE.ThresholdPaving` become `ProveDog.RegularPaving.Labels` and `ProveDog.RegularPaving.ThresholdPaving`, and the
selective open of `SplitRun` moves from PQThreshold's old namespace `ProveDog.L1MDE.PQThreshold` (where the definition
has no alias) to `ProveDog.DecisionTheory.L1MDE.PQThreshold`. No body names a definition of Consistency, SEB, SEBLemma,
GDepthFinite or CountMap, so this layer neither imports nor opens them. Its Mathlib files are the ones the bodies use:
`Finset` and its empty set (`Mathlib.Data.Finset.Empty`) and `Finset.card` (`Mathlib.Data.Finset.Card`); the linear
order on `ℕ` at which `SplitRun N` reads the counts comes through the Defs layers imported.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.SEBInfinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun)

/-! ### SEBTreeMC with no depth cap -/

/-- Dfn-SEB's count criterion with no depth cap (`D = ∞`, every leaf splittable), for the all-depth counts `N`: every
leaf of the paving with split set `S` holds at most `cap` points. -/
def CountCritInf (N : Label → ℕ) (cap : ℕ) (S : Finset Label) : Prop :=
  ∀ v ∈ leavesOf S, N v ≤ cap

/-- **A terminal state of SEBTreeMC with no depth cap** (Dfn-SEB at `D = ∞`): `S` is the split set at the stop of a run
of the splitting queue of the counts `N` from the root (a leaf of largest count, any tie-breaking), which splits while
the count criterion fails and the paving has fewer than `mbar` leaves, and stops when the count criterion holds or the
paving has `mbar` leaves. -/
def SEBTerminalInf (N : Label → ℕ) (cap mbar : ℕ) (S : Finset Label) : Prop :=
  ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun N ∅ k θ x ∧
    (∀ j < k, ¬ CountCritInf N cap (θ j) ∧ (leavesOf (θ j)).card < mbar) ∧
    (CountCritInf N cap (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) ∧ θ k = S

end ProveDog.DecisionTheory.L1MDE.SEBInfinite
