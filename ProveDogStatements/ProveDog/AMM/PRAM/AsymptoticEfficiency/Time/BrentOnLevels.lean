/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Brent bound on the actual levels of a DAG: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement
here is `legacy`, never `pre-registered`. The slice rewrite (delta 1) drops `brent_on_levels`'
unused hypothesis `1 ≤ p`, with BMLSPar's.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

variable {n : ℕ} (G : TopoDAG n)

theorem level_le_top (v : Fin n) : level G v ≤ top G := by
  sorry

theorem list_sum_range (f : ℕ → ℕ) : ∀ m, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  sorry

/-- The level sizes sum to the number of nodes. -/
theorem counts_sum : (counts G).sum = n := by
  sorry

/-- Levels are downward closed: below any occupied level, every level is occupied. -/
theorem level_down (i : ℕ) : ∀ k (v : Fin n), level G v = i + k → ∃ u, level G u = i := by
  sorry

/-- Every level up to the top is inhabited (for a nonempty DAG). -/
theorem level_inhabited (hn : 0 < n) {i : ℕ} (hi : i ≤ top G) : ∃ u, level G u = i := by
  sorry

theorem count_pos (hn : 0 < n) {i : ℕ} (hi : i < H G) : 1 ≤ count G i := by
  sorry

/-- The number of levels is the number of nodes on a longest chain: some chain has `top` edges, and no chain
has more. -/
theorem depth_eq (hn : 0 < n) :
    (∀ s v k, Chain G s v k → k ≤ top G) ∧ ∃ s v, Chain G s v (top G) := by
  sorry

/-- **Brent on the levels.** `p · T_p ≤ n + H · (p − 1)` for the level-by-level cost `T_p = Σ ⌈cᵢ/p⌉`, for every
`p`; for a nonempty DAG, `n ≥ H` as well (`depth_le_work`). -/
theorem brent_on_levels (p : ℕ) :
    p * ((counts G).map (fun c => cdiv c p)).sum ≤ n + H G * (p - 1) := by
  sorry

/-- For a nonempty DAG, the truncated subtraction in `T_p ≤ H + (n − H)/p` is genuine: every level
carries a node. -/
theorem depth_le_work (hn : 0 < n) : H G ≤ n := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
