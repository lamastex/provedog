/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Notation

/-!
# Lem-Raise, the code's raising is the modelled raising: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Raise (the three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Raise`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.Raise`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Raise`. The definitions are moved here verbatim, in source order,
into the namespace `ProveDog.DecisionTheory.L1MDE.Raise`: `clamp`, `deeper`, `raiseAt`, `midLoop`, `decreaseDepth` and
`StrictSorted`. No definition body uses a theorem of the module. They use only the definitions of Labels (`Label`,
`left`, `right`, `join`, `truncate`, `IsStrictLeftOf`; `ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace
is opened in place of the v4.32 development's `L1MDE.Labels`; no definition here uses MergeWalk, so this layer neither
imports it nor opens its namespace.

`decreaseDepth` models `maximalSubtreesDecreaseDepth` (SubtreePartitioner.scala lines 236--287 at c0a1837) on the
labels; the payloads ride along unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Raise

open ProveDog.RegularPaving.Labels

/-! ### The code: `maximalSubtreesDecreaseDepth` -/

/-- The depth-limit clamp (lines 246--248, 270--273, 279--282): keep `maxAnc` if it is not above the limit, else
truncate the subtree to the limit. -/
def clamp (δ : ℕ) (cand t : Label) : Label := if δ ≤ cand.length then cand else truncate δ t

/-- The deeper of the two candidates, `p1` on a tie (lines 265--268). -/
def deeper (p1 p2 : Label) : Label := if p1.length < p2.length then p2 else p1

/-- The `i`-th output for `S = ts.length >= 2`: the first (lines 244--250), the last (lines 278--282), or a middle
one (lines 254--273). Scala's `maxSubtrees(i)` is `ts.getD i []`. -/
def raiseAt (δ : ℕ) (ts : List Label) (i : ℕ) : Label :=
  if i = 0 then clamp δ (left (join (ts.getD 0 []) (ts.getD 1 []))) (ts.getD 0 [])
  else if i + 1 = ts.length then clamp δ (right (join (ts.getD (i - 1) []) (ts.getD i []))) (ts.getD i [])
  else clamp δ (deeper (right (join (ts.getD (i - 1) []) (ts.getD i [])))
    (left (join (ts.getD i []) (ts.getD (i + 1) [])))) (ts.getD i [])

/-- The loop (lines 253--276): `k` iterations from index `i`, each prepending its output. -/
def midLoop (δ : ℕ) (ts : List Label) : ℕ → ℕ → List Label → List Label
  | _, 0, acc => acc
  | i, k + 1, acc => midLoop δ ts (i + 1) k (raiseAt δ ts i :: acc)

/-- `maximalSubtreesDecreaseDepth` on the labels: the root for one subtree (lines 240--241); otherwise the first output,
the loop over `1 .. S - 2`, the last output prepended, and one reverse (lines 284--285). -/
def decreaseDepth (δ : ℕ) (ts : List Label) : List Label :=
  if ts.length = 1 then [[]]
  else (raiseAt δ ts (ts.length - 1) :: midLoop δ ts 1 (ts.length - 2) [raiseAt δ ts 0]).reverse

/-! ### Sorted inputs -/

/-- The subtrees are in strictly left-right order (the assumption of lines 234--236). -/
def StrictSorted (ts : List Label) : Prop :=
  ∀ i j, i < j → j < ts.length → IsStrictLeftOf (ts.getD i []) (ts.getD j [])

end ProveDog.DecisionTheory.L1MDE.Raise
