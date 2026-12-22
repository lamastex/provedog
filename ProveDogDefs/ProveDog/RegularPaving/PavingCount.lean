/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Tree.Basic

/-!
# Counting regular pavings: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.PavingCount (the module whole). Of the three layers (definitions,
statements, proofs), this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.RegularPaving.PavingCount`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.PavingCount`).

Split from ProveDog's v4.32 development module `L1MDE.PavingCount`: the definitions `sub` (the subtree of a
paving under a child of the root, re-rooted) and `toTree` (the Mathlib `BinaryTree Unit` of a paving) are moved here
verbatim, from the namespace `L1MDE.PavingCount` to `ProveDog.RegularPaving.PavingCount`. It holds
three theorems, because the definitions need them; each sits just before the first definition that needs it, with its
proof, and is not in the Statements layer: `append_singleton_inj` (the body of `sub` takes
`Finset.preimage`'s `InjOn` from it, an adaptation of `sub` to the newer Mathlib), then `mem_sub` and `card_sub_lt` (the
termination proof of `toTree` is `card_sub_lt`, whose proof uses `mem_sub`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.PavingCount

open ProveDog.RegularPaving.Labels

theorem append_singleton_inj (b : Bool) : Function.Injective (fun w : Label => w ++ [b]) := by
  intro w₁ w₂ h
  simpa using h

/-- The subtree of `I` under the root's child `b`, re-rooted: `w ∈ sub b I` iff `w ++ [b] ∈ I`. -/
noncomputable def sub (b : Bool) (I : Finset Label) : Finset Label :=
  I.preimage (fun w => w ++ [b]) (append_singleton_inj b).injOn

theorem mem_sub {b : Bool} {I : Finset Label} {w : Label} : w ∈ sub b I ↔ w ++ [b] ∈ I := by
  unfold sub
  rw [Finset.mem_preimage]

theorem card_sub_lt {b : Bool} {I : Finset Label} (h : [] ∈ I) : (sub b I).card < I.card := by
  have himg : (sub b I).image (fun w => w ++ [b]) ⊆ I.erase [] := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [Finset.mem_erase]
    exact ⟨by simp, mem_sub.1 hw⟩
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (append_singleton_inj b), Finset.card_erase_of_mem h] at hc
  have hpos : 0 < I.card := Finset.card_pos.2 ⟨[], h⟩
  omega

/-- The binary tree of a paving: a node when the root is internal, with the two re-rooted subtrees as children. -/
noncomputable def toTree (I : Finset Label) : BinaryTree Unit :=
  if h : [] ∈ I then BinaryTree.node () (toTree (sub false I)) (toTree (sub true I)) else BinaryTree.nil
termination_by I.card
decreasing_by
  all_goals exact card_sub_lt h

end ProveDog.RegularPaving.PavingCount
