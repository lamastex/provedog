/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Schedules of a DAG on `p` processors: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule`). It holds no theorem.

Split after the fact, in TreeReduce's pattern, so its
rows are `legacy`, never `pre-registered`. `IsSchedule`, `place`, `offset`, `levelTime` and `levelLength` are moved
here verbatim from the proof module. `brent_schedule` (Brent 1974) is stated over them.

`S_brent_schedule` is that statement as a proposition (a statement is a `Prop`). It is a
definition, so it sits in this layer: the Statements module and the proof module never import each other,
and both state `brent_schedule : S_brent_schedule`. An equivalence proof to an independent formalisation imports
this layer and the Statements layer, never the proof module.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels

variable {n : ℕ}

/-- A schedule of `G` on `p` processors in `T` steps, at unit work: node `v` runs at step `t v < T`, each step runs
at most `p` nodes, and every edge goes forward in time. -/
structure IsSchedule (G : TopoDAG n) (p T : ℕ) (t : Fin n → ℕ) : Prop where
  step_lt : ∀ v, t v < T
  card_le : ∀ s, (Finset.univ.filter (fun v => t v = s)).card ≤ p
  edge_lt : ∀ u v, G.E u v → t u < t v

variable (G : TopoDAG n)

/-- `v`'s place in its level: the number of nodes of `v`'s level numbered below `v`. -/
def place (v : Fin n) : ℕ :=
  ((Finset.univ.filter (fun w : Fin n => level G w = level G v)).filter (fun w => w < v)).card

/-- The first step of level `i`'s block: the blocks of the levels below `i`, level `j` taking `⌈c_j/p⌉` steps. -/
def offset (p i : ℕ) : ℕ := ∑ j ∈ Finset.range i, cdiv (count G j) p

/-- The level schedule: `v` runs in its level's block, at step `place v / p` of it. -/
def levelTime (p : ℕ) (v : Fin n) : ℕ := offset G p (level G v) + place G v / p

/-- Its length, `Σᵢ ⌈cᵢ/p⌉` over the levels: the `T_p` of `BrentOnLevels.brent_on_levels`. -/
def levelLength (p : ℕ) : ℕ := ((counts G).map (fun c => cdiv c p)).sum

/-- **Brent's theorem at unit weights, as a proposition** (unit 0 sec 3; Brent, JACM 21(2), 1974): for every DAG `G`
on `n` unit-cost nodes and `p ≥ 1` processors, some schedule in `T` steps has `p · T ≤ n + H · (p − 1)`. -/
def S_brent_schedule : Prop :=
  ∀ {n : ℕ} (G : TopoDAG n) {p : ℕ}, 1 ≤ p →
    ∃ (T : ℕ) (t : Fin n → ℕ), IsSchedule G p T t ∧ p * T ≤ n + H G * (p - 1)

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
