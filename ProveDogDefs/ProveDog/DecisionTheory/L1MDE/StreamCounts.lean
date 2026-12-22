/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Notation

/-!
# Lem-Merge (iii) and Prop-OpCost (iv), the streaming walk's counts and tests: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts (the three layers: definitions, statements, proofs).
This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.StreamCounts`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.StreamCounts`. The definitions are moved here verbatim, in
source order, from the namespace `ProveDog.L1MDE.Stream.Counts` (nested in Stream's) into the namespace
`ProveDog.DecisionTheory.L1MDE.StreamCounts` (no longer nested in Stream's): `lookSum`, `streamWalkC` and
`streamTests`, each `noncomputable` as in the source. No definition body uses a theorem of the module. They use only
definitions: Stream's (`lookEnds`, `lookReads`, `runSum`), which the source reached through its parent namespace and
which are reached here by `open ProveDog.DecisionTheory.L1MDE.Stream`; Labels' (`Label`, `AncOrSelf` and its
decidability, `join`) and MergeWalk's (`overlapsLast`), whose Defs layers are imported and whose namespaces are opened
in place of the v4.32 development's `L1MDE.Labels` and `L1MDE.MergeWalk`. No definition here names a declaration of
CountMap or Raise, so their namespaces are not opened here (the source's open of `L1MDE.Raise` was unused, and is
dropped in every layer).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.StreamCounts

open ProveDog.RegularPaving.Labels ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.Stream

/-! ### The look-ahead's own running sum -/

/-- The running sum the look-ahead stops with (Lem-Merge (iii)), branch for branch with `lookEnds`: from `s`, it adds
the count of each record it reads below `A` while the sum is at most `cap`. -/
noncomputable def lookSum (κ : Label → ℕ) (cap : ℕ) (A : Label) : ℕ → List Label → ℕ
  | s, [] => s
  | s, y :: ys => if s ≤ cap then (if AncOrSelf A y then lookSum κ cap A (s + κ y) ys else s) else s

/-! ### The emitted counts -/

/-- **The streaming walk with its counts**: `streamWalk`, emitting each subtree with the count it carries; after an
extension the count is the look-ahead's own running sum. -/
noncomputable def streamWalkC (δ cap : ℕ) (κ : Label → ℕ) :
    Option Label → Label → ℕ → List Label → List (Label × ℕ)
  | _, w, n, [] => [(w, n)]
  | e, w, n, x :: rest =>
    if AncOrSelf w x then streamWalkC δ cap κ e w n rest
    else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
        lookEnds κ cap (join w x) (n + κ x) rest = true then
      streamWalkC δ cap κ e (join w x) (lookSum κ cap (join w x) (n + κ x) rest) rest
    else (w, n) :: streamWalkC δ cap κ (some w) x (κ x) rest

/-! ### The containment tests: Prop-OpCost (iv) -/

/-- The containment tests of the streaming walk, branch for branch with `streamAdds`: the test `w ⊒ x` at every
record; the overlap test `A ⊒ e°` at every record not dropped (charged also when the depth test refuses first); one
test `A ⊒ y` for each record a look-ahead reads. -/
noncomputable def streamTests (δ cap : ℕ) (κ : Label → ℕ) : Option Label → Label → ℕ → List Label → ℕ
  | _, _, _, [] => 0
  | e, w, n, x :: rest =>
    if AncOrSelf w x then 1 + streamTests δ cap κ e w n rest
    else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
      if lookEnds κ cap (join w x) (n + κ x) rest = true then
        2 + lookReads κ cap (join w x) (n + κ x) rest +
          streamTests δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
      else 2 + lookReads κ cap (join w x) (n + κ x) rest + streamTests δ cap κ (some w) x (κ x) rest
    else 2 + streamTests δ cap κ (some w) x (κ x) rest

end ProveDog.DecisionTheory.L1MDE.StreamCounts
