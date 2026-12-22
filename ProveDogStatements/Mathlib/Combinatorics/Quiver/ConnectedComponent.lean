/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Combinatorics.Quiver.ConnectedComponent

/-!
# Paths and `ReflTransGen`, and cycles of every large length: the statements (the Statements layer)

Map home: ProveDog.Mathlib.Combinatorics.Quiver.ConnectedComponent (rule 3's three layers; new in
the slice rewrite, delta 4). This is the `ProveDogStatements` layer: every theorem of the proof
module, with the SAME name and statement and a `sorry` body. It imports only the Defs layer and
Mathlib, never the proof module, and it is never imported together with the proof module. It is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side.

Written before the proofs. Its statements are `pre-registered` only if `ias-claim freeze` and the
daily anchor are live when the proof is written (the slice rewrite's sec 3); otherwise `legacy`.
-/

public section

open Relation

namespace Quiver

section General

variable {V : Type*} [Quiver V]

/-- A path from `a` to `b` exists exactly when `b` is reachable from `a` along arrows. -/
theorem nonempty_path_iff_reflTransGen {a b : V} :
    Nonempty (Path a b) ↔ ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y)) a b := by
  sorry

/-- Padding with a loop: if `p` goes from `y` to `c`, `q` comes back and `e` is a loop at `c`, then
`y` lies on a cycle of every length `n ≥ p.length + q.length`. -/
theorem Path.exists_cycle_length_eq_of_loop {c y : V} (p : Path y c) (q : Path c y) (e : c ⟶ c)
    {n : ℕ} (hn : p.length + q.length ≤ n) : ∃ s : Path y y, s.length = n := by
  sorry

/-- Being strongly connected is lying in one class of reachability along arrows: each vertex
reaches the other. -/
theorem stronglyConnected_iff_antisymmRel {a b : V} :
    (stronglyConnectedSetoid V).r a b ↔
      AntisymmRel (ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y))) a b := by
  sorry

end General

namespace OfRel

variable {α : Type*} {r : α → α → Prop} {a b c y : OfRel r}

/-- In the quiver of `r`, a path from `a` to `b` exists exactly when `ReflTransGen r a b`. -/
protected theorem nonempty_path_iff_reflTransGen :
    Nonempty (Path a b) ↔ ReflTransGen r a b := by
  sorry

/-- **Aperiodicity of the closed class.** If every point reaches `c` and `c` has a self-loop, then
every `y` reachable from `c` (the closed class of `c`) lies on cycles of every length from some `N`
on: the class has period `1`, from the self-loop at the checkpoint `c`. The hypothesis `hy` is
needed: a point that `c` does not reach may lie on no cycle of positive length. -/
theorem exists_forall_ge_exists_cycle_length_eq (h : ∀ x, ReflTransGen r x c) (hc : r c c)
    (hy : ReflTransGen r c y) : ∃ N : ℕ, ∀ n ≥ N, ∃ s : Path y y, s.length = n := by
  sorry

/-- **Aperiodicity, from one return path.** If `y` reaches `c`, `c` has a self-loop and `c` reaches
`y`, then `y` lies on cycles of every length from some `N` on. Only `y` needs to reach `c`:
`exists_forall_ge_exists_cycle_length_eq` is the case `hyc := h y`. -/
theorem exists_forall_ge_exists_cycle_length_eq_of_reflTransGen (hyc : ReflTransGen r y c)
    (hc : r c c) (hy : ReflTransGen r c y) : ∃ N : ℕ, ∀ n ≥ N, ∃ s : Path y y, s.length = n := by
  sorry

/-- In the quiver of `r`, two points are strongly connected exactly when each reaches the other
under `r`. -/
protected theorem stronglyConnected_iff_antisymmRel :
    (stronglyConnectedSetoid (OfRel r)).r a b ↔ AntisymmRel (ReflTransGen r) a b := by
  sorry

end OfRel

end Quiver
