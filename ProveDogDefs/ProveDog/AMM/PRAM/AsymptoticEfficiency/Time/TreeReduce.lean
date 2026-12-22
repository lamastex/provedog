/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import Mathlib.Data.Tree.Basic
import Mathlib.Data.Nat.Init

/-!
# Tree reduction: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce. This is the `ProveDogDefs` layer:
the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce`) and the proof layer
(`ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce`). It holds no theorem.

TreeReduce, crunched in release mode on the v4.36 pin before this split, is split into
its three layers after the fact, so its rows are `legacy`, never `pre-registered`. The two definitions are moved
here verbatim from the proof module.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce

/-- The left fold on `n` inputs, `((x₁ + x₂) + x₃) + ⋯ + xₙ`: each addition takes the running sum (left) and the
next input, a leaf (right). `fold 0` is the one-leaf tree, a junk value: there is no sum of no inputs. -/
def fold : ℕ → BinaryTree Unit
  | 0 => BinaryTree.nil
  | 1 => BinaryTree.nil
  | n + 2 => BinaryTree.node () (fold (n + 1)) BinaryTree.nil

/-- The balanced bracketing of `n` inputs: for `n ≥ 2`, the first `⌈n/2⌉ = (n + 1) / 2` inputs are bracketed the
same way on the left, the last `⌊n/2⌋ = n / 2` on the right, and one addition joins the two sums. At `n = 8`
this is §3.1's picture. `balanced 0` is junk, as `fold 0` is. -/
def balanced (n : ℕ) : BinaryTree Unit :=
  if h : n ≤ 1 then BinaryTree.nil
  else BinaryTree.node () (balanced ((n + 1) / 2)) (balanced (n / 2))
decreasing_by all_goals omega

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
