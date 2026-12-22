/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Prop-Block (iv), left-right order below the deepest common ancestor: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.PropBlock. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers and Mathlib, never the proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. The module has no definition, so it has no Defs layer of its own:
its statements mention only the definitions of Labels, whose Defs layer (`ProveDogDefs.ProveDog.RegularPaving.Labels`)
is the one import here. The proof module imports no Mathlib file directly either (its Mathlib comes with Labels' proof
module), and no statement here names a Mathlib declaration or instance, so each statement elaborates to the same term
on both sides.

Split from ProveDog's v4.32 development module `L1MDE.PropBlock`. In the v4.32 development the module declared into
Labels' namespace (`L1MDE.Labels`); here it has its own namespace, `ProveDog.RegularPaving.PropBlock`, and opens
`ProveDog.RegularPaving.Labels`; the statements are unchanged. Its `ancOrSelf_iff_suffix` is not here: it duplicated
the one moved into Labels from the v4.32 development module `L1MDE.MergeWalk`
(`ProveDog.RegularPaving.Labels.ancOrSelf_iff_suffix`, the same statement up to binder names), so it is dropped, and
the proofs use Labels' one.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.PropBlock

open ProveDog.RegularPaving.Labels

/-- Left-right order passes to descendants: if `A ≺ B`, every node at or below `A` is left of every node at or
below `B`. -/
theorem strictLeft_of_ancOrSelf {A B u v : Label} (hAB : IsStrictLeftOf A B) (hu : AncOrSelf A u)
    (hv : AncOrSelf B v) : IsStrictLeftOf u v := by
  sorry

/-- The left child of a node is left of its right child. -/
theorem left_strictLeft_right (w : Label) : IsStrictLeftOf (false :: w) (true :: w) := by
  sorry

/-- Below the deepest common ancestor `w` of two disjoint nodes, each lies under one child of `w`: a node is at or
below `b :: w` for the turn `b` it takes right after `w`. -/
theorem exists_turn_below_join {u v : Label} (h : ¬ AncOrSelf u v) :
    ∃ b : Bool, (b :: join u v) <:+ u := by
  sorry

/-- Two disjoint nodes turn different ways right after their deepest common ancestor. -/
theorem turns_differ {u v : Label} {b c : Bool} (hb : (b :: join u v) <:+ u) (hc : (c :: join u v) <:+ v)
    (hbc : b = c) : False := by
  sorry

/-- A node has one ancestor at each depth: two turns right after `w` that both lie above `u` are the same turn. -/
theorem turn_unique {u w : Label} {b c : Bool} (hb : (b :: w) <:+ u) (hc : (c :: w) <:+ u) : b = c := by
  sorry

/-- **Prop-Block (iv).** For disjoint nodes `u, v` (neither at or below the other), `u` is left of `v` exactly when
`u` lies in the left subtree of their deepest common ancestor `join u v`. -/
theorem strictLeft_iff_left_join {u v : Label} (huv : ¬ AncOrSelf u v) (hvu : ¬ AncOrSelf v u) :
    IsStrictLeftOf u v ↔ AncOrSelf (false :: join u v) u := by
  sorry

end ProveDog.RegularPaving.PropBlock
