/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Algebra.Order.Floor.Div

/-!
# The Brent (1974) parallel-time bound: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar`). It holds no theorem.

Split after the fact, in TreeReduce's pattern, so its
rows are `legacy`, never `pre-registered`. The slice rewrite (delta 1) makes it a Lean module
and puts `cdiv` on Mathlib's ceiling division.
-/

@[expose] public section

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar

/-- Per-level ceiling division `⌈a/p⌉` as a natural number: Mathlib's ceiling division `a ⌈/⌉ p`, which is
`(a + p - 1) / p` (`Nat.ceilDiv_eq_add_pred_div`). The name stays because the paper and the course exercise cite it;
the exercise keeps its own readable form `(a + (p - 1)) / p`, equal to this one for every `a` and `p`. -/
def cdiv (a p : ℕ) : ℕ := a ⌈/⌉ p

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
