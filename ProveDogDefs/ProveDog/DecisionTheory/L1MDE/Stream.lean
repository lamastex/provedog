/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.Notation

/-!
# Lem-Merge (iii), the streaming merge walk: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Stream (the three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Stream`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.Stream`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Stream`. The definitions are moved here verbatim, in source
order, into the namespace `ProveDog.DecisionTheory.L1MDE.Stream`: `runOf`, `runSum`, `lookEnds`, `lookReads`,
`lookAdds`, `streamWalk`, `streamAdds`, `streamBuf`, the structure `StreamInv`, `raiseNb`, `delayRaise`, `raiseStream`,
`streamOutput` and `joinSlack`, each `noncomputable` as in the source. No definition body uses a theorem of the
module. They use only definitions: Labels' (`Label`, `AncOrSelf` and its decidability, `IsStrictLeftOf`, `join`,
`truncate`, `left`, `right`), CountMap's (`CountMap`, `mass`), MergeWalk's (`overlapsLast`) and Raise's (`clamp`,
`deeper`), whose Defs layers are imported and whose namespaces are opened in place of the v4.32 development's
`L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.MergeWalk` and `L1MDE.Raise`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Stream

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk
  ProveDog.DecisionTheory.L1MDE.Raise

/-! ### The look-ahead of one decision -/

/-- The run below `A`: the longest prefix of `ys` whose records lie at or below `A`. -/
noncomputable def runOf (A : Label) : List Label → List Label
  | [] => []
  | y :: ys => if AncOrSelf A y then y :: runOf A ys else []

/-- The running sum when the run below `A` ends: `s` plus the counts of the run. -/
noncomputable def runSum (κ : Label → ℕ) (A : Label) : ℕ → List Label → ℕ
  | s, [] => s
  | s, y :: ys => if AncOrSelf A y then runSum κ A (s + κ y) ys else s

/-- **The look-ahead's verdict** (Lem-Merge (iii)): from the running sum `s`, read the records while they lie below
`A` and the sum is at most `cap`; `true` exactly when the run below `A` ends first (at a record outside `A`, or at the
end of the stream). -/
noncomputable def lookEnds (κ : Label → ℕ) (cap : ℕ) (A : Label) : ℕ → List Label → Bool
  | s, [] => if s ≤ cap then true else false
  | s, y :: ys => if s ≤ cap then (if AncOrSelf A y then lookEnds κ cap A (s + κ y) ys else true) else false

/-- The records the look-ahead reads into the buffer: those below `A` while the sum is at most `cap`, and the first
record outside `A` if the sum is still at most `cap` when it comes. -/
noncomputable def lookReads (κ : Label → ℕ) (cap : ℕ) (A : Label) : ℕ → List Label → ℕ
  | _, [] => 0
  | s, y :: ys => if s ≤ cap then (if AncOrSelf A y then lookReads κ cap A (s + κ y) ys + 1 else 1) else 0

/-- The records the look-ahead adds to the running sum (one addition each). -/
noncomputable def lookAdds (κ : Label → ℕ) (cap : ℕ) (A : Label) : ℕ → List Label → ℕ
  | _, [] => 0
  | s, y :: ys => if s ≤ cap then (if AncOrSelf A y then lookAdds κ cap A (s + κ y) ys + 1 else 0) else 0

/-! ### The streaming walk -/

/-- **The streaming walk** of Lem-Merge (iii): last emitted subtree, current subtree, its count, remaining records;
returns the emitted subtrees in order. A record below the current subtree belongs to a run an extension absorbed and is
dropped. Otherwise, with `A = t ∧ x`, it refuses if `|A| < δ` or `A` contains the last emitted subtree, and else
extends to `A`, with the look-ahead's running sum as count, exactly when the look-ahead's run ended first. -/
noncomputable def streamWalk (δ cap : ℕ) (κ : Label → ℕ) : Option Label → Label → ℕ → List Label → List Label
  | _, w, _, [] => [w]
  | e, w, n, x :: rest =>
    if AncOrSelf w x then streamWalk δ cap κ e w n rest
    else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false ∧
        lookEnds κ cap (join w x) (n + κ x) rest = true then
      streamWalk δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
    else w :: streamWalk δ cap κ (some w) x (κ x) rest

/-- The additions of the streaming walk, branch for branch with `streamWalk`: a look-ahead makes one addition to form
`n + κ x` and one per record it adds; a refusal by depth or overlap, and a dropped record, make none. -/
noncomputable def streamAdds (δ cap : ℕ) (κ : Label → ℕ) : Option Label → Label → ℕ → List Label → ℕ
  | _, _, _, [] => 0
  | e, w, n, x :: rest =>
    if AncOrSelf w x then streamAdds δ cap κ e w n rest
    else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
      if lookEnds κ cap (join w x) (n + κ x) rest = true then
        1 + lookAdds κ cap (join w x) (n + κ x) rest +
          streamAdds δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest) rest
      else 1 + lookAdds κ cap (join w x) (n + κ x) rest + streamAdds δ cap κ (some w) x (κ x) rest
    else streamAdds δ cap κ (some w) x (κ x) rest

/-- The buffer's high-water mark, branch for branch with `streamWalk`: `a` records beyond the current one have been
read when the walk reaches it; the walk holds the current record and every record read and not yet passed (at least
what the buffer holds, since the walk drops a run's records at once). -/
noncomputable def streamBuf (δ cap : ℕ) (κ : Label → ℕ) : Option Label → Label → ℕ → ℕ → List Label → ℕ
  | _, _, _, _, [] => 0
  | e, w, n, a, x :: rest =>
    if AncOrSelf w x then max (a + 1) (streamBuf δ cap κ e w n (a - 1) rest)
    else if δ ≤ (join w x).length ∧ overlapsLast e (join w x) = false then
      if lookEnds κ cap (join w x) (n + κ x) rest = true then
        max (max a (lookReads κ cap (join w x) (n + κ x) rest) + 1)
          (streamBuf δ cap κ e (join w x) (runSum κ (join w x) (n + κ x) rest)
            (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) rest)
      else
        max (max a (lookReads κ cap (join w x) (n + κ x) rest) + 1)
          (streamBuf δ cap κ (some w) x (κ x) (max a (lookReads κ cap (join w x) (n + κ x) rest) - 1) rest)
    else max (a + 1) (streamBuf δ cap κ (some w) x (κ x) (a - 1) rest)

/-- The streaming walk's invariant (MergeWalk's `WalkInvD` with the bookkeeping the look-ahead needs): the count
carried is the subtree's count; the remaining records carry theirs; the current subtree is within `cap` and deep
enough, or it is a single atom (left of every remaining record); and every stored label lies below the current
subtree, below a remaining record, or at or left of the last emitted subtree. -/
structure StreamInv (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) (e : Option Label) (w : Label) (n : ℕ)
    (rest : List Label) : Prop where
  count_w : n = mass c w
  count_rest : ∀ y ∈ rest, κ y = mass c y
  w_ok : (mass c w ≤ cap ∧ δ ≤ w.length) ∨ ∀ y ∈ rest, IsStrictLeftOf w y
  rest_right : ∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y
  rest_sorted : rest.Pairwise IsStrictLeftOf
  last : ∀ e0, e = some e0 → IsStrictLeftOf e0 w
  cover : ∀ l ∈ c.support, AncOrSelf w l ∨ (∃ y ∈ rest, AncOrSelf y l) ∨
    ∃ e0, e = some e0 ∧ (AncOrSelf e0 l ∨ IsStrictLeftOf l e0)

/-! ### The raising, one subtree late -/

/-- Lem-CountWalk (d), the raising from the neighbours: with left neighbour `p` and right neighbour `n` (those that
exist), the deepest of `(p ∧ e) R`, `(e ∧ n) L` and `e|_δ`; with neither, `e|_δ`. -/
noncomputable def raiseNb (δ : ℕ) : Option Label → Label → Option Label → Label
  | none, e, none => truncate δ e
  | none, e, some n => clamp δ (left (join e n)) e
  | some p, e, none => clamp δ (right (join p e)) e
  | some p, e, some n => clamp δ (deeper (right (join p e)) (left (join e n))) e

/-- The raising with a one-subtree delay: it keeps the last two emitted subtrees (`p`, `e`) and raises `e` when the
next one `n` is emitted, or at the end. -/
noncomputable def delayRaise (δ : ℕ) : Option Label → Label → List Label → List Label
  | p, e, [] => [raiseNb δ p e none]
  | p, e, n :: es => raiseNb δ p e (some n) :: delayRaise δ (some e) n es

/-- The delayed raising of an emitted stream. -/
noncomputable def raiseStream (δ : ℕ) : List Label → List Label
  | [] => []
  | e :: es => delayRaise δ none e es

/-- The streaming walk's output: its emitted stream, raised one subtree late. -/
noncomputable def streamOutput (δ cap : ℕ) (κ : Label → ℕ) (x0 : Label) (rest : List Label) : List Label :=
  raiseStream δ (streamWalk δ cap κ none x0 (κ x0) rest)

/-! ### The additions: Prop-OpCost (iv) -/

/-- The slack of a record `y` against the current subtree `t`: `|y| - |t ∧ y|`, less one if `y` lies below `t`. The
sum over the records not yet passed is the potential that pays for the additions. -/
noncomputable def joinSlack (w y : Label) : ℕ := y.length - (join w y).length - (if AncOrSelf w y then 1 else 0)

end ProveDog.DecisionTheory.L1MDE.Stream
