/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Defs.LinearOrder

/-!
# Cor-Safe (a), (b) and (c), the safe depth limits of range partitioning: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (its own, for `cutDepth`, and those of MergeWalk, for
`SafeDepth`, CountMap, for `CountMap` and `AtDepth`, and Labels) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's,
less the tactic file, so that each statement elaborates with the same instances on both sides. The `variable` line is
part of the statements and is kept.

Split from ProveDog's v4.32 development module `L1MDE.RangeSafe`, after the proofs. The names move from the namespace
`ProveDog.L1MDE.RangeSafe` to `ProveDog.DecisionTheory.L1MDE.RangeSafe`, and the namespaces opened from the v4.32
development's `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.DecisionTheory.L1MDE.MergeWalk`; the statements are otherwise
unchanged. No statement names a declaration of FindSubtree (the source's only import), so this layer does not import
it.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.RangeSafe

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {part : Label → ℕ} {ls : List Label}

/-- For `i < ls.length`, `ls.getD i []` is the entry `ls[i]`. -/
theorem getD_eq {i : ℕ} (h : i < ls.length) : ls.getD i [] = ls[i] := by
  sorry

theorem le_cutDepth {i : ℕ} (hi : i + 1 < ls.length)
    (hp : part (ls[i]'(by omega)) ≠ part ls[i + 1]) :
    (join (ls[i]'(by omega)) ls[i + 1]).length + 1 ≤ cutDepth part ls := by
  sorry

/-- If `ls.Pairwise IsStrictLeftOf`, then `ls[i]` is strictly left of `ls[j]` for all indices `i < j` below `ls.length`.
-/
theorem pairwise_idx (hs : ls.Pairwise IsStrictLeftOf) :
    ∀ (i j : ℕ) (hi : i < ls.length) (hj : j < ls.length), i < j → IsStrictLeftOf ls[i] ls[j] := by
  sorry

/-- Between two labels below `u`, every label of the sorted list is below `u` (`Labels.subtree_contiguous`). -/
theorem anc_between (hs : ls.Pairwise IsStrictLeftOf) {u : Label} {a b j : ℕ} (hb : b < ls.length)
    (haj : a ≤ j) (hjb : j ≤ b) (ha' : AncOrSelf u (ls[a]'(by omega))) (hb' : AncOrSelf u ls[b]) :
    AncOrSelf u (ls[j]'(by omega)) := by
  sorry

/-- A common ancestor-or-self of two labels is no deeper than their join. -/
theorem length_le_join {u x y : Label} (hx : AncOrSelf u x) (hy : AncOrSelf u y) : u.length ≤ (join x y).length := by
  sorry

/-- Walking right from `ls[a]` under a node of depth at least `delta`, no boundary is crossed. -/
theorem part_eq_of_below (hs : ls.Pairwise IsStrictLeftOf) {δ : ℕ} (hδ : cutDepth part ls ≤ δ) {u : Label}
    (hu : δ ≤ u.length) {a : ℕ} (ha : a < ls.length) (hua : AncOrSelf u (ls[a]'ha)) :
    ∀ k : ℕ, ∀ hk : a + k < ls.length, AncOrSelf u (ls[a + k]'hk) → part (ls[a]'ha) = part (ls[a + k]'hk) := by
  sorry

/-- **Cor-Safe (b), if.** Every depth limit at least `cutDepth` is safe. -/
theorem safe_of_cutDepth_le (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap}
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} (hδ : cutDepth part ls ≤ δ) : SafeDepth part δ c := by
  sorry

/-- **Cor-Safe (b), only if.** A safe depth limit is at least `cutDepth`: the join across a boundary holds labels of
two partitions. -/
theorem cutDepth_le_of_safe {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ}
    (hsafe : SafeDepth part δ c) : cutDepth part ls ≤ δ := by
  sorry

/-- **Cor-Safe (b).** For range partitioning (any partitioner, read along the sorted list), `delta` is safe exactly
when it exceeds the depth of every boundary's deepest common ancestor. -/
theorem safe_iff (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} :
    SafeDepth part δ c ↔ cutDepth part ls ≤ δ := by
  sorry

/-- `1 + max_i |c_i|` is safe ... -/
theorem safe_cutDepth (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) :
    SafeDepth part (cutDepth part ls) c := by
  sorry

/-- ... and no shallower depth limit is. -/
theorem not_safe_of_lt {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {δ : ℕ} (hδ : δ < cutDepth part ls) :
    ¬ SafeDepth part δ c := by
  sorry

/-- With one run (no boundary), every depth limit is safe. -/
theorem safe_of_no_boundary (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    (h1 : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) = part ls[i + 1]) (δ : ℕ) :
    SafeDepth part δ c := by
  sorry

/-- **Cor-Safe (c).** If every boundary falls between the blocks of two different depth-`delta_0` nodes, then
`1 + max_i |c_i| <= delta_0`. -/
theorem cutDepth_le_of_snapped {δ₀ : ℕ}
    (hsnap : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) ≠ part ls[i + 1] →
      truncate δ₀ (ls[i]'(by omega)) ≠ truncate δ₀ ls[i + 1]) :
    cutDepth part ls ≤ δ₀ := by
  sorry

/-- **Cor-Safe (a), general form.** A partitioner that reads only the depth-`delta` ancestor of each stored label makes
`delta` safe. -/
theorem safe_of_factor {c : CountMap} {δ : ℕ} (g : Label → ℕ) (hpart : ∀ l ∈ c.support, part l = g (truncate δ l)) :
    SafeDepth part δ c := by
  sorry

/-! ### Cor-Safe (c) as safety, and the bound by the depth `D` -/

/-- **Cor-Safe (c), safety.** If every boundary falls between the blocks of two different depth-`delta_0` nodes, then
`delta_0` is safe (through (b): `cutDepth <= delta_0`). -/
theorem safe_of_snapped (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap} (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls)
    {δ₀ : ℕ}
    (hsnap : ∀ (i : ℕ) (hi : i + 1 < ls.length), part (ls[i]'(by omega)) ≠ part ls[i + 1] →
      truncate δ₀ (ls[i]'(by omega)) ≠ truncate δ₀ ls[i + 1]) :
    SafeDepth part δ₀ c := by
  sorry

/-- The join of two labels in strictly left-right order lies strictly above the first: `|join a b| < |a|` (were it
as deep as `a`, it would be `a`, and `a` would lie above `b`). -/
theorem join_length_lt_left {a b : Label} (h : IsStrictLeftOf a b) : (join a b).length < a.length := by
  sorry

/-- **The depth bound.** For sorted labels of depth at most `D`, `1 + max_i |c_i| <= D`: each boundary's deepest
common ancestor `c_i` lies strictly above the labels across it. -/
theorem cutDepth_le_D (hs : ls.Pairwise IsStrictLeftOf) {D : ℕ} (hD : ∀ l ∈ ls, l.length ≤ D) :
    cutDepth part ls ≤ D := by
  sorry

/-- **Cor-Safe (b) at depth `D`.** When the sorted labels are the support of a count map at depth `D`, the least safe
depth limit `1 + max_i |c_i|` is at most `D`: Thm-Exact's hypothesis `delta <= D` holds at it. -/
theorem cutDepth_le_of_atDepth (hs : ls.Pairwise IsStrictLeftOf) {c : CountMap}
    (hsupp : ∀ l, l ∈ c.support ↔ l ∈ ls) {D : ℕ} (hc : AtDepth D c) : cutDepth part ls ≤ D := by
  sorry

end ProveDog.DecisionTheory.L1MDE.RangeSafe
