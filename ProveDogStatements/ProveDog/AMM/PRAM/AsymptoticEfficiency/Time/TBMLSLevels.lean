/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import Mathlib.Order.Lattice.Nat

/-!
# The ASAP levels of a finite DAG: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement
here is `legacy`, never `pre-registered`.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

variable {n : ℕ} (G : TopoDAG n)

theorem level_def (v : Fin n) :
    level G v = Finset.univ.sup (fun u : Fin n => if h : G.E u v then level G u + 1 else 0) := by
  sorry

/-- An edge strictly raises the level. -/
theorem level_lt_of_edge {u v : Fin n} (h : G.E u v) : level G u < level G v := by
  sorry

/-- Each level is an antichain: two nodes on the same level are not joined by an edge. -/
theorem level_antichain {u v : Fin n} (hl : level G u = level G v) : ¬ G.E u v := by
  sorry

/-- A node is on level 0 exactly when it has no predecessor. -/
theorem level_zero_iff (v : Fin n) : level G v = 0 ↔ ∀ u, ¬ G.E u v := by
  sorry

/-- A node off level 0 has a tight predecessor, one exactly one level below. -/
theorem level_witness {v : Fin n} (hne : level G v ≠ 0) :
    ∃ u, G.E u v ∧ level G v = level G u + 1 := by
  sorry

/-- Every chain is bounded by the level: `k + level s ≤ level v`. -/
theorem chain_le_level {s v : Fin n} {k : ℕ} (hc : Chain G s v k) : k + level G s ≤ level G v := by
  sorry

/-- Some chain ending at `v` has exactly `level v` edges. -/
theorem exists_chain (v : Fin n) : ∃ s, Chain G s v (level G v) := by
  sorry

/-- `level v` is the length of a longest chain ending at `v` (the ASAP layering = depth). -/
theorem level_eq_longest (v : Fin n) :
    (∀ s k, Chain G s v k → k ≤ level G v) ∧ ∃ s, Chain G s v (level G v) := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
