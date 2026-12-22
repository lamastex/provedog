/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Nat

/-!
# Governed work-depth: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth`). It holds no theorem.

Split after the fact, in BMLSPar's pattern, so its rows are `legacy`, never
`pre-registered`. The definitions are moved here verbatim from the proof module. The slice rewrite
(delta 2) makes it a Lean module and puts `lmax` on Mathlib's fold `l.foldr max ⊥`.
-/

@[expose] public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth

/-- Maximum of a list of naturals (`0` on the empty list): Mathlib's fold `l.foldr max ⊥`, with `⊥ = 0` on `ℕ`, whose
order lemmas are `List.le_max_of_le` and `List.max_le_of_forall_le`. The name stays because the paper cites it. -/
def lmax (l : List ℕ) : ℕ := l.foldr max ⊥

variable {α : Type} (w lam : α → ℕ)

/-- Work along a path: the sum of its nodes' work. -/
def work (π : List α) : ℕ := (π.map w).sum

/-- Governed length of a path: work plus gate latency at every node. -/
def gov (π : List α) : ℕ := (π.map fun v => w v + lam v).sum

/-- Ungoverned depth `D` of a family of paths. -/
def D (ps : List (List α)) : ℕ := lmax (ps.map (work w))

/-- Governed depth `Dβ` of a family of paths. -/
def Dβ (ps : List (List α)) : ℕ := lmax (ps.map (gov w lam))

/-! ### A worked example -/

/-- Chain A = nodes 0,1 (work 5 each); chain B = nodes 2,3 (work 1 each), one gate of latency 20 on node 2. -/
def exW : Fin 4 → ℕ
  | 0 => 5 | 1 => 5 | 2 => 1 | 3 => 1
def exLam : Fin 4 → ℕ
  | 0 => 0 | 1 => 0 | 2 => 20 | 3 => 0
def exPaths : List (List (Fin 4)) := [[0, 1], [2, 3]]

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
