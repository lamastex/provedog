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
# Paths and `ReflTransGen`, and cycles of every large length

Let `V` be a quiver.

* `Quiver.nonempty_path_iff_reflTransGen`: a path from `a` to `b` exists exactly when `b` is
  reachable from `a` along arrows, that is, when `ReflTransGen` of "there is an arrow" holds;
* `Quiver.Path.exists_cycle_length_eq_of_loop`: if `p` goes from `y` to `c`, `q` comes back and
  `e` is a loop at `c`, then `y` lies on a cycle of every length `n ≥ p.length + q.length` (go
  along `p`, round `e` as often as needed, and back along `q`);
* `Quiver.stronglyConnected_iff_antisymmRel`: two vertices are related by Mathlib's
  `stronglyConnectedSetoid` exactly when each reaches the other, `AntisymmRel` of that
  `ReflTransGen` (the bridge to `Order.Antisymmetrization`).

For a relation `r` on `α`, `Quiver.OfRel r` is the quiver on `α` with an arrow from `a` to `b`
exactly when `r a b`:

* `Quiver.OfRel.nonempty_path_iff_reflTransGen`: a path from `a` to `b` exists exactly when
  `ReflTransGen r a b`;
* `Quiver.OfRel.stronglyConnected_iff_antisymmRel`: two points are strongly connected exactly
  when `AntisymmRel (ReflTransGen r)` holds;
* `Quiver.OfRel.exists_forall_ge_exists_cycle_length_eq_of_reflTransGen`: if `y` reaches `c`, `c`
  reaches `y` and `r c c`, then `y` lies on cycles of every length from some `N` on (no hypothesis
  on the other points);
* `Quiver.OfRel.exists_forall_ge_exists_cycle_length_eq`: if every point reaches `c` and
  `r c c`, then every `y` that `c` reaches lies on cycles of every length from some `N` on.

One reading: if `r` is the one-step support of a Markov chain, `c` is reached from every state
and the chain can stay at `c`, then the closed class of `c` has period `1`.

The declarations sit in Mathlib's `Quiver` namespace and follow Mathlib's naming conventions. An
upstream version would drop the `#print axioms` lines.

Map home: ProveDog.Mathlib.Combinatorics.Quiver.ConnectedComponent (new in
the slice rewrite, delta 4). This is the proof layer.
`Quiver.OfRel` and its quiver instance `Quiver.ofRelQuiver` live in the Defs layer,
`ProveDogDefs.Mathlib.Combinatorics.Quiver.ConnectedComponent`, and the theorems below are stated,
with the same names and `sorry` bodies, in the Statements layer,
`ProveDogStatements.Mathlib.Combinatorics.Quiver.ConnectedComponent`, which this module never
imports. Delta 4's statements were registered and frozen in the claim log, at the Statements
file's sha256 `a5d71db4...`, before their proofs were written. Delta 5 extended that file with the
two `stronglyConnected_iff_antisymmRel` bridges and the `_of_reflTransGen` cycle lemma; its sha256
is now `e459a7c3...`. The one helper,
`exists_path_length_eq_of_loop` (a loop at `c` gives a path from `c` to `c` of every length), is
private to this file.
-/

public section

open Relation

namespace Quiver

section General

variable {V : Type*} [Quiver V]

/-- A path from `a` to `b` exists exactly when `b` is reachable from `a` along arrows. -/
theorem nonempty_path_iff_reflTransGen {a b : V} :
    Nonempty (Path a b) ↔ ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y)) a b := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact ReflTransGen.refl
    | cons _ e ih => exact ReflTransGen.tail ih ⟨e⟩
  · intro h
    induction h with
    | refl => exact ⟨Path.nil⟩
    | tail _ hbc ih =>
      obtain ⟨e⟩ := hbc
      obtain ⟨p⟩ := ih
      exact ⟨p.cons e⟩

/-- A loop `e` at `c` gives a path from `c` to `c` of every length `k`: go round `e` `k` times. -/
private theorem exists_path_length_eq_of_loop {c : V} (e : c ⟶ c) (k : ℕ) :
    ∃ L : Path c c, L.length = k := by
  induction k with
  | zero => exact ⟨Path.nil, Path.length_nil⟩
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L.cons e, ?_⟩
    rw [Path.length_cons, hL]

/-- Padding with a loop: if `p` goes from `y` to `c`, `q` comes back and `e` is a loop at `c`, then
`y` lies on a cycle of every length `n ≥ p.length + q.length`. -/
theorem Path.exists_cycle_length_eq_of_loop {c y : V} (p : Path y c) (q : Path c y) (e : c ⟶ c)
    {n : ℕ} (hn : p.length + q.length ≤ n) : ∃ s : Path y y, s.length = n := by
  obtain ⟨L, hL⟩ := exists_path_length_eq_of_loop e (n - (p.length + q.length))
  refine ⟨(p.comp L).comp q, ?_⟩
  rw [Path.length_comp, Path.length_comp, hL]
  omega

/-- Being strongly connected is lying in one class of reachability along arrows: each vertex
reaches the other. -/
theorem stronglyConnected_iff_antisymmRel {a b : V} :
    (stronglyConnectedSetoid V).r a b ↔
      AntisymmRel (ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y))) a b := by
  show (Nonempty (Path a b) ∧ Nonempty (Path b a)) ↔
    (ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y)) a b ∧
      ReflTransGen (fun x y : V ↦ Nonempty (x ⟶ y)) b a)
  exact and_congr nonempty_path_iff_reflTransGen nonempty_path_iff_reflTransGen

end General

namespace OfRel

variable {α : Type*} {r : α → α → Prop} {a b c y : OfRel r}

/-- In the quiver of `r`, a path from `a` to `b` exists exactly when `ReflTransGen r a b`. -/
protected theorem nonempty_path_iff_reflTransGen :
    Nonempty (Path a b) ↔ ReflTransGen r a b := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact ReflTransGen.refl
    | cons _ e ih => exact ReflTransGen.tail ih (PLift.down e)
  · intro h
    induction h with
    | refl => exact ⟨Path.nil⟩
    | tail _ hbc ih =>
      obtain ⟨p⟩ := ih
      exact ⟨p.cons ⟨hbc⟩⟩

/-- **Aperiodicity of the closed class.** If every point reaches `c` and `c` has a self-loop, then
every `y` reachable from `c` (the closed class of `c`) lies on cycles of every length from some `N`
on: the class has period `1`, from the self-loop at the checkpoint `c`. The hypothesis `hy` is
needed: a point that `c` does not reach may lie on no cycle of positive length. -/
theorem exists_forall_ge_exists_cycle_length_eq (h : ∀ x, ReflTransGen r x c) (hc : r c c)
    (hy : ReflTransGen r c y) : ∃ N : ℕ, ∀ n ≥ N, ∃ s : Path y y, s.length = n := by
  have hp : Nonempty (Path y c) := Quiver.OfRel.nonempty_path_iff_reflTransGen.2 (h y)
  have hq : Nonempty (Path c y) := Quiver.OfRel.nonempty_path_iff_reflTransGen.2 hy
  obtain ⟨p⟩ := hp
  obtain ⟨q⟩ := hq
  have e : c ⟶ c := ⟨hc⟩
  refine ⟨p.length + q.length, fun n hn => ?_⟩
  exact Path.exists_cycle_length_eq_of_loop p q e hn

/-- **Aperiodicity, from one return path.** If `y` reaches `c`, `c` has a self-loop and `c` reaches
`y`, then `y` lies on cycles of every length from some `N` on. Only `y` needs to reach `c`:
`exists_forall_ge_exists_cycle_length_eq` is the case `hyc := h y`. -/
theorem exists_forall_ge_exists_cycle_length_eq_of_reflTransGen (hyc : ReflTransGen r y c)
    (hc : r c c) (hy : ReflTransGen r c y) : ∃ N : ℕ, ∀ n ≥ N, ∃ s : Path y y, s.length = n := by
  have hp : Nonempty (Path y c) := Quiver.OfRel.nonempty_path_iff_reflTransGen.2 hyc
  have hq : Nonempty (Path c y) := Quiver.OfRel.nonempty_path_iff_reflTransGen.2 hy
  obtain ⟨p⟩ := hp
  obtain ⟨q⟩ := hq
  have e : c ⟶ c := ⟨hc⟩
  refine ⟨p.length + q.length, fun n hn => ?_⟩
  exact Path.exists_cycle_length_eq_of_loop p q e hn

/-- In the quiver of `r`, two points are strongly connected exactly when each reaches the other
under `r`. -/
protected theorem stronglyConnected_iff_antisymmRel :
    (stronglyConnectedSetoid (OfRel r)).r a b ↔ AntisymmRel (ReflTransGen r) a b := by
  show (Nonempty (Path a b) ∧ Nonempty (Path b a)) ↔ (ReflTransGen r a b ∧ ReflTransGen r b a)
  exact and_congr Quiver.OfRel.nonempty_path_iff_reflTransGen
    Quiver.OfRel.nonempty_path_iff_reflTransGen

end OfRel

end Quiver

#print axioms Quiver.nonempty_path_iff_reflTransGen
#print axioms Quiver.Path.exists_cycle_length_eq_of_loop
#print axioms Quiver.stronglyConnected_iff_antisymmRel
#print axioms Quiver.OfRel.nonempty_path_iff_reflTransGen
#print axioms Quiver.OfRel.exists_forall_ge_exists_cycle_length_eq
#print axioms Quiver.OfRel.exists_forall_ge_exists_cycle_length_eq_of_reflTransGen
#print axioms Quiver.OfRel.stronglyConnected_iff_antisymmRel
