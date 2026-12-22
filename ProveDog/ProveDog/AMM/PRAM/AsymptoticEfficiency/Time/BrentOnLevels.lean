/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Brent bound on the actual levels of a DAG

`BMLSPar.bmls_parallel_bound` proves `p · Σ ⌈mᵢ/p⌉ ≤ Σ mᵢ + #levels · (p − 1)` for ANY list of per-level counts.
That the counts are the sizes of the ASAP levels, that they sum to the number of nodes, that every level up to the
top is inhabited, and that the number of levels is the depth, was the cited step. Here, for a finite DAG with a
topological numbering (`TopoDAG n`, for instance the condensation of a directed graph) and unit work per node:

* `counts_sum`       : the level sizes sum to `n`;
* `level_inhabited`  : for a nonempty DAG, every level `i ≤ top` has a node (so each count is `≥ 1`,
                       and `n ≥ H`: `depth_le_work`);
* `depth_eq`         : for a nonempty DAG, `H = top + 1` is the number of nodes on a longest chain;
* `brent_on_levels`  : on `p` agents, the level-by-level cost `T_p = Σᵢ ⌈cᵢ/p⌉` (`cᵢ` the size of level `i`)
                       has `p · T_p ≤ n + H · (p − 1)`, i.e. `T_p ≤ H + (n − H)/p` for `p > 0`.

`T_p` is DEFINED as that cost: no schedule object is modelled. That running the levels in order respects
precedence is argued in prose only, from levels being antichains with every edge going up a level
(`TBMLSLevels.level_antichain`, `level_lt_of_edge`). Scope: unit work per node; weighted nodes enter by
splitting a node of work `w` into a chain of `w` units, which is not formalised here. The acyclicity of the
condensation is `ProveDog.Mathlib.Order.Antisymmetrization`, but nothing yet turns its `Relation.CondensedEdge`
(on points, with no quotient) into a `TopoDAG n`: a named gap. The existence of a topological numbering of a
finite acyclic graph, and Tarjan's algorithm (Tarjan 1972), are cited.

Three layers: this is the
proof layer, split after the fact, so `legacy`. `top`, `H`, `count` and `counts` live in the Defs layer,
`ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels`, and each theorem below is stated, with the
same name and a `sorry` body, in the Statements layer,
`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels`, which this module never imports.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

variable {n : ℕ} (G : TopoDAG n)

theorem level_le_top (v : Fin n) : level G v ≤ top G :=
  Finset.le_sup (f := level G) (Finset.mem_univ v)

theorem list_sum_range (f : ℕ → ℕ) : ∀ m, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f m, Finset.sum_range_succ]
    simp

/-- The level sizes sum to the number of nodes. -/
theorem counts_sum : (counts G).sum = n := by
  unfold counts
  rw [list_sum_range]
  have h := Finset.card_eq_sum_card_fiberwise (f := level G) (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.range (H G)) (fun v _ =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (level_le_top G v))))
  simpa [count, Finset.card_univ, Fintype.card_fin] using h.symm

/-- Levels are downward closed: below any occupied level, every level is occupied. -/
theorem level_down (i : ℕ) : ∀ k (v : Fin n), level G v = i + k → ∃ u, level G u = i
  | 0, v, h => ⟨v, by simpa using h⟩
  | k + 1, v, h => by
    obtain ⟨u, -, hu⟩ := level_witness G (v := v) (by omega)
    exact level_down i k u (by omega)

/-- Every level up to the top is inhabited (for a nonempty DAG). -/
theorem level_inhabited (hn : 0 < n) {i : ℕ} (hi : i ≤ top G) : ∃ u, level G u = i := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (level G)
  have htop : top G = level G v := hv
  exact level_down G i (top G - i) v (by omega)

theorem count_pos (hn : 0 < n) {i : ℕ} (hi : i < H G) : 1 ≤ count G i := by
  obtain ⟨u, hu⟩ := level_inhabited G hn (i := i) (by unfold H at hi; omega)
  exact Finset.card_pos.mpr ⟨u, by simp [hu]⟩

/-- The number of levels is the number of nodes on a longest chain: some chain has `top` edges, and no chain
has more. -/
theorem depth_eq (hn : 0 < n) :
    (∀ s v k, Chain G s v k → k ≤ top G) ∧ ∃ s v, Chain G s v (top G) := by
  refine ⟨fun s v k hc => le_trans ((level_eq_longest G v).1 s k hc) (level_le_top G v), ?_⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (level G)
  obtain ⟨s, hs⟩ := exists_chain G v
  exact ⟨s, v, by unfold top; rw [hv]; exact hs⟩

/-- **Brent on the levels.** `p · T_p ≤ n + H · (p − 1)` for the level-by-level cost `T_p = Σ ⌈cᵢ/p⌉`, for every
`p`; for a nonempty DAG, `n ≥ H` as well (`depth_le_work`). -/
theorem brent_on_levels (p : ℕ) :
    p * ((counts G).map (fun c => cdiv c p)).sum ≤ n + H G * (p - 1) := by
  have h := bmls_parallel_bound (counts G) p
  rwa [counts_sum, show (counts G).length = H G by simp [counts]] at h

/-- For a nonempty DAG, the truncated subtraction in `T_p ≤ H + (n − H)/p` is genuine: every level
carries a node. -/
theorem depth_le_work (hn : 0 < n) : H G ≤ n := by
  have h1 : H G ≤ (counts G).sum := by
    unfold counts
    rw [list_sum_range]
    calc H G = ∑ _i ∈ Finset.range (H G), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (H G), count G i :=
          Finset.sum_le_sum fun i hi => count_pos G hn (Finset.mem_range.mp hi)
  exact le_trans h1 (le_of_eq (counts_sum G))

#print axioms counts_sum
#print axioms level_down
#print axioms level_inhabited
#print axioms count_pos
#print axioms depth_eq
#print axioms brent_on_levels
#print axioms depth_le_work
#print axioms level_le_top
#print axioms list_sum_range

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
