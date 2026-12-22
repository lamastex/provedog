/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Raise, the code's raising is the modelled raising: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Raise (the three layers: definitions, statements, proofs). This is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layers (this module's, and those of MergeWalk and Labels) and Mathlib, never a proof
module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. It imports the
same Mathlib files as the proof module, less the tactic files, so that each statement elaborates to the same term on
both sides. PropBlock has no Defs layer and no statement here names a declaration of it, so it is not imported.

Split from ProveDog's v4.32 development module `L1MDE.Raise`, after the proofs. The declarations move from the
namespace `L1MDE.Raise` to `ProveDog.DecisionTheory.L1MDE.Raise`; the statements are unchanged. The namespaces opened
move from the v4.32 development's `L1MDE.Labels` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels` and
`ProveDog.DecisionTheory.L1MDE.MergeWalk` (`Alone`, `raise` and `raiseD` are MergeWalk's).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Raise

open ProveDog.RegularPaving.Labels ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### Joins -/

/-- `join` is symmetric. -/
theorem join_swap (a b : Label) : join a b = join b a := by
  sorry

/-- If `a` is not at or above `b`, their join is strictly shallower than `a`. -/
theorem join_length_lt_left {a b : Label} (h : ¬ AncOrSelf a b) : (join a b).length < a.length := by
  sorry

/-- If `b` is not at or above `a`, their join is strictly shallower than `b`. -/
theorem join_length_lt_right {a b : Label} (h : ¬ AncOrSelf b a) : (join a b).length < b.length := by
  sorry

/-- **The two sides of a join.** If `a ≺ b`, the left child of `join a b` is the ancestor of `a` one level below the
join, and the right child is the ancestor of `b` one level below it (Scala `join(a, b).left`, `.right`). -/
theorem left_right_join {a b : Label} (h : IsStrictLeftOf a b) :
    left (join a b) = truncate ((join a b).length + 1) a ∧
    right (join a b) = truncate ((join a b).length + 1) b := by
  sorry

/-- In left-right order `x ≺ y ≺ z`, the join of `x` and `z` lies at or above the join of `y` and `z`. -/
theorem join_length_le_of_between {x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z) :
    (join x z).length ≤ (join y z).length := by
  sorry

/-- In left-right order `x ≺ y ≺ z`, the join of `x` and `z` lies at or above the join of `x` and `y`. -/
theorem join_length_le_of_between' {x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z) :
    (join x z).length ≤ (join x y).length := by
  sorry

/-- Left-right order passes to non-nested ancestors: if `a ≺ b`, `u` contains `a`, `v` contains `b`, and `u`, `v` are
not nested, then `u ≺ v`. -/
theorem strictLeft_of_desc {a b u v : Label} (h : IsStrictLeftOf a b) (hua : AncOrSelf u a)
    (hvb : AncOrSelf v b) (huv : ¬ AncOrSelf u v) (hvu : ¬ AncOrSelf v u) : IsStrictLeftOf u v := by
  sorry

/-! ### Raising, by depth -/

/-- Two ancestors-or-self of one label at the same depth are equal. -/
theorem eq_of_ancOrSelf_same_length {u w l : Label} (hu : AncOrSelf u l) (hw : AncOrSelf w l)
    (h : u.length = w.length) : u = w := by
  sorry

/-- The ancestor of `e` at depth `k <= |e|` contains `e'` exactly when `k <= |join e e'|`. -/
theorem ancOrSelf_truncate_iff {e e' : Label} {k : ℕ} (hk : k ≤ e.length) :
    AncOrSelf (truncate k e) e' ↔ k ≤ (join e e').length := by
  sorry

/-- **When an ancestor is alone.** In a non-nested family `E`, the ancestor of `e ∈ E` at depth `k` overlaps no other
member exactly when every join of `e` with another member is shallower than `k`. -/
theorem alone_truncate_iff {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (k : ℕ) :
    Alone E e (truncate k e) ↔ ∀ e' ∈ E, e' ≠ e → (join e e').length < k := by
  sorry

/-- **`raiseD` by depth.** If every join of `e` with another member of `E` has depth at most `m`, and one has depth
exactly `m`, then `raiseD δ E e` is `e` truncated to `max δ (m + 1)`. -/
theorem raiseD_eq_of_max {δ : ℕ} {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) {m : ℕ} (hbound : ∀ e' ∈ E, e' ≠ e → (join e e').length ≤ m)
    (hattain : ∃ e' ∈ E, e' ≠ e ∧ (join e e').length = m) :
    raiseD δ E e = truncate (max δ (m + 1)) e := by
  sorry

/-- With depth limit `0`, `raiseD` is `raise`. -/
theorem raiseD_zero (E : Set Label) (e : Label) : raiseD 0 E e = raise E e := by
  sorry

/-- A single emitted subtree is raised to the root. -/
theorem raise_singleton (t : Label) : raise {e | e ∈ [t]} t = [] := by
  sorry

/-! ### The code: `maximalSubtreesDecreaseDepth` -/

/-- For `K ≤ t.length`, clamping the candidate `truncate K t` at the depth limit `δ` gives `truncate (max δ K) t`. -/
theorem clamp_truncate {δ K : ℕ} {t : Label} (hK : K ≤ t.length) :
    clamp δ (truncate K t) t = truncate (max δ K) t := by
  sorry

/-- For `K ≤ t.length` and `L ≤ t.length`, the deeper of `truncate K t` and `truncate L t` is `truncate (max K L) t`. -/
theorem deeper_truncate {K L : ℕ} {t : Label} (hK : K ≤ t.length) (hL : L ≤ t.length) :
    deeper (truncate K t) (truncate L t) = truncate (max K L) t := by
  sorry

/-- `k` iterations of the loop from index `i` prepend to `acc` the outputs `raiseAt δ ts` at the indices
`i, ..., i + k - 1`, last first: `((List.range' i k).map (raiseAt δ ts)).reverse ++ acc`. -/
theorem midLoop_eq (δ : ℕ) (ts : List Label) :
    ∀ (k i : ℕ) (acc : List Label),
      midLoop δ ts i k acc = ((List.range' i k).map (raiseAt δ ts)).reverse ++ acc := by
  sorry

/-- **The loop and the reverse give the outputs in index order.** -/
theorem decreaseDepth_eq (δ : ℕ) {ts : List Label} (h2 : 2 ≤ ts.length) :
    decreaseDepth δ ts = (List.range ts.length).map (raiseAt δ ts) := by
  sorry

/-! ### Sorted inputs -/

/-- For `i < ts.length`, `ts.getD i []` is the entry `ts[i]`. -/
theorem getD_eq {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] = ts[i] := by
  sorry

/-- For `i < ts.length`, `ts.getD i []` is a member of `ts`. -/
theorem getD_mem {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] ∈ ts := by
  sorry

/-- For `i < ts.length`, `ts.getD i []` lies in the set `{e | e ∈ ts}`. -/
theorem getD_memS {ts : List Label} {i : ℕ} (hi : i < ts.length) : ts.getD i [] ∈ {e | e ∈ ts} := by
  sorry

/-- Every member `e` of `ts` is `ts.getD i []` for some index `i < ts.length`. -/
theorem exists_index {ts : List Label} {e : Label} (he : e ∈ ts) : ∃ i < ts.length, ts.getD i [] = e := by
  sorry

/-- If `StrictSorted ts`, two indices `i`, `j` below `ts.length` with `ts.getD i [] = ts.getD j []` are equal. -/
theorem getD_injective {ts : List Label} (hs : StrictSorted ts) {i j : ℕ} (hi : i < ts.length)
    (hj : j < ts.length) (h : ts.getD i [] = ts.getD j []) : i = j := by
  sorry

/-- If `StrictSorted ts`, distinct members of `ts` are never ancestor-or-self of one another. -/
theorem nonNested_of_sorted {ts : List Label} (hs : StrictSorted ts) :
    ∀ e ∈ {e | e ∈ ts}, ∀ e' ∈ {e | e ∈ ts}, e ≠ e' → ¬ AncOrSelf e e' := by
  sorry

/-- Among the subtrees left of `t_i`, the deepest join with `t_i` is the left neighbour's. -/
theorem join_le_left_neighbour {ts : List Label} (hs : StrictSorted ts) {i k : ℕ} (hki : k < i)
    (hi : i < ts.length) :
    (join (ts.getD i []) (ts.getD k [])).length ≤ (join (ts.getD i []) (ts.getD (i - 1) [])).length := by
  sorry

/-- Among the subtrees right of `t_i`, the deepest join with `t_i` is the right neighbour's. -/
theorem join_le_right_neighbour {ts : List Label} (hs : StrictSorted ts) {i k : ℕ} (hik : i < k)
    (hk : k < ts.length) :
    (join (ts.getD i []) (ts.getD k [])).length ≤ (join (ts.getD i []) (ts.getD (i + 1) [])).length := by
  sorry

/-- **Each output of the code is the modelled raising.** For `S >= 2` subtrees in strictly left-right order and any
depth limit `δ`, the `i`-th output of `maximalSubtreesDecreaseDepth` is `raiseD δ E t_i`. -/
theorem raiseAt_eq_raiseD (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length) {i : ℕ}
    (hi : i < ts.length) : raiseAt δ ts i = raiseD δ {e | e ∈ ts} (ts.getD i []) := by
  sorry

/-- **Lem-Raise, the code is the model.** For `S >= 2` subtrees in strictly left-right order and any depth limit `δ`,
`maximalSubtreesDecreaseDepth` returns `raiseD δ E` of each subtree, in order. -/
theorem decreaseDepth_eq_raiseD (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length) :
    decreaseDepth δ ts = ts.map (raiseD δ {e | e ∈ ts}) := by
  sorry

/-- **Lem-Raise with depth limit `0`** (the driver pass, `mergeLeavesRDD`): for `S >= 1` subtrees in strictly left-right
order, `maximalSubtreesDecreaseDepth` returns `raise E` of each subtree, in order; for `S = 1`, the root. -/
theorem lem_raise {ts : List Label} (hs : StrictSorted ts) (hne : ts ≠ []) :
    decreaseDepth 0 ts = ts.map (raise {e | e ∈ ts}) := by
  sorry

/-- **Lem-Raise, as stated.** For `S >= 2` subtrees `t_1 ≺ ... ≺ t_S` and a depth limit `δ` at or above every `t_j`,
the outputs `u_j` of `maximalSubtreesDecreaseDepth` satisfy `t_j ⊑ u_j`, no `u_j` contains `t_k` for `k ≠ j`, and
`u_1 ≺ ... ≺ u_S` (so they are pairwise disjoint, `Labels.leftRight_asymm`). -/
theorem lem_raise_props (δ : ℕ) {ts : List Label} (hs : StrictSorted ts) (h2 : 2 ≤ ts.length)
    (hδ : ∀ t ∈ ts, δ ≤ t.length) :
    (∀ i < ts.length, AncOrSelf (raiseAt δ ts i) (ts.getD i [])) ∧
    (∀ i < ts.length, ∀ k < ts.length, k ≠ i → ¬ AncOrSelf (raiseAt δ ts i) (ts.getD k [])) ∧
    (∀ i j, i < j → j < ts.length → IsStrictLeftOf (raiseAt δ ts i) (raiseAt δ ts j)) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Raise
