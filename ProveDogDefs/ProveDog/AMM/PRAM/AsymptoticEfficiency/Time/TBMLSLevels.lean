/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import Mathlib.Order.Lattice.Nat

/-!
# The ASAP levels of a finite DAG: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels`). It holds no theorem.

Split after the fact, in TreeReduce's pattern, so its
rows are `legacy`, never `pre-registered`. `TopoDAG`, `level` and `Chain` are moved here verbatim from the proof
module; `level`'s termination proof is part of its definition.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

/-- A finite DAG on `Fin n`, presented with a topological numbering: every edge goes forward. -/
structure TopoDAG (n : ℕ) where
  E : Fin n → Fin n → Prop
  [dec : DecidableRel E]
  forward : ∀ u v, E u v → u < v

attribute [instance] TopoDAG.dec

variable {n : ℕ}

/-- The ASAP / longest-path-from-sources level: 0 for a source, else one more than
the largest level of a predecessor. Well-founded on the topological numbering. -/
def level (G : TopoDAG n) (v : Fin n) : ℕ :=
  Finset.univ.sup (fun u : Fin n => if h : G.E u v then level G u + 1 else 0)
termination_by v.val
decreasing_by exact G.forward _ _ h

/-- A chain of `k` edges from `s` to `v`. -/
inductive Chain (G : TopoDAG n) : Fin n → Fin n → ℕ → Prop
  | refl (u : Fin n) : Chain G u u 0
  | step {u w v : Fin n} {k : ℕ} : Chain G u w k → G.E w v → Chain G u v (k + 1)

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
