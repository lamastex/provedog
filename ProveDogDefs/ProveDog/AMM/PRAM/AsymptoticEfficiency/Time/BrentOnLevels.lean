/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Brent bound on the actual levels of a DAG: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels`). It holds no theorem.

Split after the fact, in TreeReduce's pattern, so its
rows are `legacy`, never `pre-registered`. `top`, `H`, `count` and `counts` are moved here verbatim from the proof
module.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

variable {n : ℕ} (G : TopoDAG n)

/-- The top level (largest level of any node). -/
def top : ℕ := Finset.univ.sup (level G)

/-- The number of levels, `top + 1` (it is `1` for the empty DAG, whose `top` is `0`). -/
def H : ℕ := top G + 1

/-- The size of level `i`. -/
def count (i : ℕ) : ℕ := (Finset.univ.filter (fun v : Fin n => level G v = i)).card

/-- The per-level counts, levels `0, …, top`. -/
def counts : List ℕ := (List.range (H G)).map (count G)

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
