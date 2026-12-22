/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Nat.Basic

/-!
# The Brent (1974) parallel-time bound: the statements (the Statements layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar. This is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side.

Written after the proofs, so every statement
here is `legacy`, never `pre-registered`. The slice rewrite (delta 1) drops the unused
hypothesis `1 ≤ p` and adds the division corollary under `0 < p`.
-/

public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar

/-- **Brent's bound, denominator-cleared.** For per-level work
`m` (a list whose length is the depth `T_∞` and whose sum is the work `T_1`) and
any number `p` of processors, the parallel time `T_p = Σ ⌈mᵢ/p⌉` satisfies
`p · T_p ≤ T_1 + T_∞·(p − 1)`. It holds for every `p` (at `p = 0` both sides are trivial);
dividing by `p > 0` is `bmls_parallel_bound_div`. -/
theorem bmls_parallel_bound (m : List ℕ) (p : ℕ) :
    p * (m.map (fun mi => cdiv mi p)).sum ≤ m.sum + m.length * (p - 1) := by
  sorry

/-- **Brent's bound, divided.** For `p > 0` processors, `T_p ≤ T_∞ + (T_1 − T_∞)/p`, with truncated subtraction
and floor division. When every level carries work (`T_1 ≥ T_∞`) the subtraction is genuine. -/
theorem bmls_parallel_bound_div (m : List ℕ) (p : ℕ) (hp : 0 < p) :
    (m.map (fun mi => cdiv mi p)).sum ≤ m.length + (m.sum - m.length) / p := by
  sorry

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
