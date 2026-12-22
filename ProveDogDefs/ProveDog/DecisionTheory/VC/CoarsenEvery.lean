/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Thm-CoarsenEvery, every density with a root box chosen from the data: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.CoarsenEvery (every declaration is ours; three layers: definitions,
statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.CoarsenEvery`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.CoarsenEvery`). It holds no theorem. Its ledger row is `L1MDE.CoarsenEvery`
(provedog/decision-universe.json); the home is in VC because the theorem holds for any finite partition of the root box
into boxes (the remark after Thm-CoarsenEvery's proof), not only for regular pavings, and VC never imports L1MDE.

New in the release: these are NEW statements' definitions, not split from the v4.32 development. The definitions, in
order, with the clause of Thm-CoarsenEvery each renders:
- `IsHalfOpenBox`: a half-open box `∏_j [a_j, b_j)` of `ℝ^d` (the root box `B_n` and the leaves of `π_n`), in Mathlib's
  form `Set.pi Set.univ (fun j => Set.Ico (a j) (b j))`;
- `window`: the closed bounded box `∏_j [a_j, b_j]`, the window `𝒦` of (U1) and (U2);
- `meetIdx`: the leaves of a partition that meet a set `K` (U1);
- `coarseMeetIdx`: the leaves that meet `K` and are not `γ`-small (U2), with HistogramConsistency's `smallCell` reused
  for "every two points closer than `γ`" (the release's form of a cell of small diameter, Lugosi and Nobel's condition
  (c)), so a leaf of diameter at least `γ` is a leaf that is not `γ`-small (see the Statements layer for why the two
  forms of (U2) agree).

The empirical measure is not redefined: it is `cnt C x / n` (`EmpiricalHoeffding.cnt`), and the histogram is
HistogramDev's `histo`, as in Cor-Coarsen and Lugosi and Nobel's Theorem 1.

`meetIdx` and `coarseMeetIdx` filter `Finset.univ` by a proposition, so each takes its decidability from `open scoped
Classical` and is `noncomputable`. Mathlib: `Set.pi`, `Set.Ico`, `Set.Icc` (`Mathlib.Order.Interval.Set.Pi`),
`Finset.univ` on `Fin m` and `Finset.filter` (`Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Filter`), and the
instances `smallCell` asks of `ℝ^d` (the sup metric, properness, the product σ-algebra and its Borel property:
`Mathlib.Topology.MetricSpace.Pseudo.Pi`, `...MetricSpace.Basic`, `...ProperSpace`, `...ProperSpace.Real`,
`Mathlib.MeasureTheory.MeasurableSpace.Constructions`, `...BorelSpace.Basic`, `...BorelSpace.Real`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.CoarsenEvery

open ProveDog.DecisionTheory.VC.HistogramConsistency

variable {d : ℕ}

/-- **A half-open box** of `ℝ^d` (Thm-CoarsenEvery: the root box `B_n` and the leaves of the partition `π_n`):
`S = ∏_j [a_j, b_j)` for some corners `a`, `b`. It is empty when `b_j ≤ a_j` on some axis. -/
def IsHalfOpenBox (S : Set (Fin d → ℝ)) : Prop :=
  ∃ a b : Fin d → ℝ, S = Set.pi Set.univ (fun j => Set.Ico (a j) (b j))

/-- **The window** `𝒦 = ∏_j [a_j, b_j]` (Thm-CoarsenEvery, (U1) and (U2): a bounded box fixed before the data are
seen), the closed box with corners `a`, `b`. Every bounded box lies in such a window. -/
def window (a b : Fin d → ℝ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun j => Set.Icc (a j) (b j))

open scoped Classical in
/-- **The leaves that meet `K`** (Thm-CoarsenEvery, (U1)): the indices `k` of the cells `A k` of the partition `A` with
`A k ∩ K` nonempty. -/
noncomputable def meetIdx {m : ℕ} (A : Fin m → Set (Fin d → ℝ)) (K : Set (Fin d → ℝ)) : Finset (Fin m) :=
  Finset.univ.filter fun k => (A k ∩ K).Nonempty

open scoped Classical in
/-- **The large leaves that meet `K`** (Thm-CoarsenEvery, (U2), the leaves that meet `𝒦` and have diameter at least
`γ`; `U_n` in its proof): the indices `k` with `A k ∩ K` nonempty and `A k` not `γ`-small (HistogramConsistency's
`smallCell`: not every two points of `A k` are closer than `γ`). -/
noncomputable def coarseMeetIdx {m : ℕ} (A : Fin m → Set (Fin d → ℝ)) (K : Set (Fin d → ℝ)) (γ : ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter fun k => (A k ∩ K).Nonempty ∧ ¬ smallCell A γ k

end ProveDog.DecisionTheory.VC.CoarsenEvery
