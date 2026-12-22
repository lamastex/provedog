/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GDepthFinite
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Nodup

/-!
# Lem-Threshold for points of `R^d`, and the finiteness of `D^G`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own, for `cmap`,
`nodeCount` and `IsGDepth`; Depth's, for `gDepth`; Locate's, for `locate` and `bookCell`; Aspect's, for `closedBox`;
ThresholdPaving's, CountMap's and Labels') and Mathlib, never a proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. Its Mathlib imports (`Real.logb`, from
`Mathlib.Analysis.SpecialFunctions.Log.Base`, and `Mathlib.Data.List.Nodup`) are among the proof module's, which imports
these and `Mathlib.Data.Finsupp.Basic` (no tactic file), so that each statement elaborates with the same instances on
both sides.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite` (already at its home; the
namespace `ProveDog.DecisionTheory.L1MDE.GDepthFinite` is unchanged). Each statement is the v4.32 development's
statement, unchanged; the `variable` lines, the `open` line and the `open scoped Classical in` before
`nodeCount_eq_card_cell` are part of the statements and are kept. The one change is the `open` line: the source opened
ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving` and Depth's old
namespace `ProveDog.L1MDE.Depth`; this file opens `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.Depth`, where the same definitions now
live, and it does not open `ProveDog.DecisionTheory.L1MDE.GDepthBound` (that module has no Defs layer, and no statement
names it). No theorem sits in the Defs layer, so all 27 are here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.GDepthFinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Depth ProveDog.RegularPaving.Aspect ProveDog.RegularPaving.Locate

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ} {xs : List (Fin d → ℝ)}

/-! ### The count maps of the located points -/

/-- The count map at depth `M` is at depth `M`. -/
theorem atDepth_cmap {M : ℕ} : AtDepth M (cmap xlo w0 xs M) := by
  sorry

/-- The count map holds the `n` points. -/
theorem total_cmap {M : ℕ} : total (cmap xlo w0 xs M) = xs.length := by
  sorry

/-- **Coarsening the located counts.** The depth-`M` counts coarsened to `D <= M` are the depth-`D` counts. -/
theorem coarsen_cmap {D M : ℕ} (h : D ≤ M) : coarsen D (cmap xlo w0 xs M) = cmap xlo w0 xs D := by
  sorry

/-- On the count map at a depth `M >= |u|`, `mass` is `#(u)`. -/
theorem mass_cmap {u : Label} {M : ℕ} (h : u.length ≤ M) :
    mass (cmap xlo w0 xs M) u = nodeCount xlo w0 xs u := by
  sorry

/-- `#(ρ) = n`. -/
theorem nodeCount_root : nodeCount xlo w0 xs [] = xs.length := by
  sorry

/-- **Monotonicity.** A node holds at most the points of each of its ancestors. -/
theorem nodeCount_le_truncate (k : ℕ) (u : Label) :
    nodeCount xlo w0 xs u ≤ nodeCount xlo w0 xs (truncate k u) := by
  sorry

/-- Under (G) at `D`, an over-full node has depth `< D`. -/
theorem length_lt_of_condG {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label}
    (h : cap < nodeCount xlo w0 xs u) : u.length < D := by
  sorry

/-- `S_{cap,D} = {u : #(u) > cap, |u| < D}`: the internal nodes of `s*_D` are the book's. -/
theorem mem_internalSet_cmap {cap D : ℕ} {u : Label} :
    u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u ∧ u.length < D := by
  sorry

/-- Under (G) at `D`, a node is over-full exactly when it is over-full on the depth-`D` counts. -/
theorem lt_nodeCount_iff {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label} :
    cap < nodeCount xlo w0 xs u ↔ cap < mass (cmap xlo w0 xs D) u := by
  sorry

/-- Under (G) at `D`, the leaves of `s*`, in the book's counts: not over-full, and the root or a child of an over-full
node. -/
theorem mem_leafSet_cmap_iff {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label} :
    u ∈ leafSet D cap (cmap xlo w0 xs D) ↔
      nodeCount xlo w0 xs u ≤ cap ∧ (u = [] ∨ cap < nodeCount xlo w0 xs (parent u)) := by
  sorry

/-- The leaves of the truncated threshold paving `s*_D` have depth at most `D` (any count map at depth `D`). -/
theorem length_le_of_mem_leafSet {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label}
    (hu : u ∈ leafSet D cap c) : u.length ≤ D := by
  sorry

/-! ### Distinct points: at most one point per deep cell -/

/-- A label not in the list has count `0`. -/
theorem countOf_apply_eq_zero (ys : List Label) {l : Label} (h : l ∉ ys) : countOf ys l = 0 := by
  sorry

/-- In a list without repetitions, every label has count at most `1`. -/
theorem countOf_apply_le_one (ys : List Label) (hnd : ys.Nodup) (l : Label) : countOf ys l ≤ 1 := by
  sorry

/-- Finitely many eventual properties hold together eventually: a common bound over a finite list (elementary; the
`Filter.atTop` form is Mathlib's `Filter.eventually_all_finset`, not used here). -/
theorem exists_bound_of_forall_mem {β : Type*} (Q : β → ℕ → Prop) :
    ∀ l : List β, (∀ b ∈ l, ∃ K, ∀ M, K ≤ M → Q b M) → ∃ K, ∀ b ∈ l, ∀ M, K ≤ M → Q b M := by
  sorry

/-- **Distinct points are separated, all at once.** For points of the closed root box (positive widths), from some
depth on, two points with one label are equal. -/
theorem exists_separating_depth (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) :
    ∃ K, ∀ M, K ≤ M → ∀ x ∈ xs, ∀ y ∈ xs, locate xlo w0 x M = locate xlo w0 y M → x = y := by
  sorry

/-- **Lem-Threshold (iii): if `cap >= 1` and the points are distinct, `D^G` is finite.** Distinct points of the
closed root box (positive widths) satisfy (G) at every depth `M >= K`, for some `K`: from some depth on each cell holds
at most one point. -/
theorem gDepth_finite (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (hnd : xs.Nodup)
    {cap : ℕ} (hcap : 1 ≤ cap) : ∃ K, ∀ M, K ≤ M → CondG M cap (cmap xlo w0 xs M) := by
  sorry

/-! ### The (G)-depth `D^G` -/

/-- For every `M` with (G) at `M`, Depth's `gDepth` of the depth-`M` counts is `D^G`, the least depth with (G). -/
theorem isGDepth_gDepth {cap M : ℕ} (hG : CondG M cap (cmap xlo w0 xs M)) :
    IsGDepth xlo w0 xs cap (gDepth cap (cmap xlo w0 xs M) M) := by
  sorry

/-- `D^G` is unique. -/
theorem isGDepth_unique {cap D D' : ℕ} (h : IsGDepth xlo w0 xs cap D) (h' : IsGDepth xlo w0 xs cap D') : D = D' := by
  sorry

/-- **`D^G` is finite** for distinct points of the closed root box and `cap >= 1`. -/
theorem exists_isGDepth (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (hnd : xs.Nodup)
    {cap : ℕ} (hcap : 1 ≤ cap) : ∃ D, IsGDepth xlo w0 xs cap D := by
  sorry

/-- At `D = D^G`, Depth's `gDepth` of the depth-`D` counts is `D`. -/
theorem gDepth_cmap_eq {cap D : ℕ} (hD : IsGDepth xlo w0 xs cap D) : gDepth cap (cmap xlo w0 xs D) D = D := by
  sorry

/-! ### Lem-Threshold -/

/-- **Lem-Threshold (i)**, at every depth `D`: `S_{cap,D} = {u : #(u) > cap, |u| < D}`; `s*_D` is a well-defined RP
of depth at most `D` (its internal nodes are ancestor-closed, its leaves have depth at most `D`, and every depth-`D`
cell lies below exactly one leaf); its leaves of depth `< D` hold at most `cap` points; and
`|L(s*_D)| = 1 + |S_{cap,D}| <= 1 + D floor(n / (cap + 1))`. -/
theorem lem_threshold_i (cap D : ℕ) :
    (∀ u : Label, u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u ∧ u.length < D) ∧
    AncClosed (· ∈ internalSet cap (cmap xlo w0 xs D) D) ∧
    (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length ≤ D) ∧
    (∀ l : Label, l.length = D → ∃ u ∈ leafSet D cap (cmap xlo w0 xs D), truncate u.length l = u ∧
      ∀ w ∈ leafSet D cap (cmap xlo w0 xs D), truncate w.length l = w → w = u) ∧
    (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length < D → nodeCount xlo w0 xs u ≤ cap) ∧
    (leafSet D cap (cmap xlo w0 xs D)).card = (internalSet cap (cmap xlo w0 xs D) D).card + 1 ∧
    (leafSet D cap (cmap xlo w0 xs D)).card ≤ 1 + D * (xs.length / (cap + 1)) := by
  sorry

/-- **Lem-Threshold (ii).** Under (G) at `D`: `S_{cap,D} = S_cap` (over the nodes of every depth); every leaf of `s*`
holds at most `cap` points; the root is a leaf exactly when `#(ρ) <= cap`, and a node `b :: v` below the root is a
leaf exactly when `#(b :: v) <= cap < #(v)`. -/
theorem lem_threshold_ii {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) :
    (∀ u : Label, u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u) ∧
    (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), nodeCount xlo w0 xs u ≤ cap) ∧
    ([] ∈ leafSet D cap (cmap xlo w0 xs D) ↔ nodeCount xlo w0 xs [] ≤ cap) ∧
    (∀ (b : Bool) (v : Label), b :: v ∈ leafSet D cap (cmap xlo w0 xs D) ↔
      nodeCount xlo w0 xs (b :: v) ≤ cap ∧ cap < nodeCount xlo w0 xs v) := by
  sorry

/-- **Lem-Threshold (iii), the first sentence.** If (G) holds at `D`, it holds at every `D' >= D`, and
`s*_{D'} = s*_D = s*` (every `D' >= D`: the located counts exist at every depth). -/
theorem condG_leafSet_mono {cap D D' : ℕ} (hD : D ≤ D') (hG : CondG D cap (cmap xlo w0 xs D)) :
    CondG D' cap (cmap xlo w0 xs D') ∧ leafSet D' cap (cmap xlo w0 xs D') = leafSet D cap (cmap xlo w0 xs D) := by
  sorry

/-- **Lem-Threshold (iii), at `D = D^G`.** `D^G = 0` exactly when `#(ρ) <= cap`; otherwise
`D^G = 1 + max {|u| : #(u) > cap}` (attained, over the nodes of every depth), the depth of `s*` (a leaf of depth `D^G`,
none deeper); with `cap >= 1`, `2^(D^G) >= n / cap` and `D^G >= log2(n / cap)`; and
`|L(s*)| <= 1 + D^G floor(n / (cap + 1))`. GDepthBound's theorems at the finest depth `M = D^G`. -/
theorem lem_threshold_iii_gDepth {cap D : ℕ} (hD : IsGDepth xlo w0 xs cap D) :
    (D = 0 ↔ nodeCount xlo w0 xs [] ≤ cap) ∧
    (cap < nodeCount xlo w0 xs [] → (∃ u : Label, cap < nodeCount xlo w0 xs u ∧ u.length + 1 = D) ∧
      ∀ u : Label, cap < nodeCount xlo w0 xs u → u.length + 1 ≤ D) ∧
    (∃ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length = D) ∧
    (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length ≤ D) ∧
    (1 ≤ cap → (xs.length : ℝ) / cap ≤ 2 ^ D ∧ Real.logb 2 ((xs.length : ℝ) / cap) ≤ (D : ℝ)) ∧
    (leafSet D cap (cmap xlo w0 xs D)).card ≤ 1 + D * (xs.length / (cap + 1)) := by
  sorry

/-- **Lem-Threshold, as written**, for points `xs` of the closed root box with positive
widths, `#(u) = nodeCount xlo w0 xs u`, `n = xs.length`, `s*_D = leafSet D cap (cmap xlo w0 xs D)`:
- (i) at every `D` (`lem_threshold_i`);
- (ii) under (G) at `D` (`lem_threshold_ii`);
- (iii) (G) at `D` gives (G) at every `D' >= D` and `s*_{D'} = s*` (`condG_leafSet_mono`); if the points are distinct
  and `cap >= 1`, `D^G` is finite (`exists_isGDepth`); `D^G` is Depth's `gDepth` of the counts at any depth with (G)
  (`isGDepth_gDepth`); and at `D = D^G` its value, the depth of `s*`, `2^(D^G) >= n / cap`, `D^G >= log2(n / cap)` and
  the leaf count (`lem_threshold_iii_gDepth`).

`#(u)` is the book's cell count: for these points it is the number of points in the book's cell of `u`
(`nodeCount_eq_card_cell`, from Locate's `locate_eq_iff`). -/
theorem lem_threshold (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (cap : ℕ) :
    (∀ D : ℕ,
      (∀ u : Label, u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u ∧ u.length < D) ∧
      AncClosed (· ∈ internalSet cap (cmap xlo w0 xs D) D) ∧
      (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length ≤ D) ∧
      (∀ l : Label, l.length = D → ∃ u ∈ leafSet D cap (cmap xlo w0 xs D), truncate u.length l = u ∧
        ∀ w ∈ leafSet D cap (cmap xlo w0 xs D), truncate w.length l = w → w = u) ∧
      (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length < D → nodeCount xlo w0 xs u ≤ cap) ∧
      (leafSet D cap (cmap xlo w0 xs D)).card = (internalSet cap (cmap xlo w0 xs D) D).card + 1 ∧
      (leafSet D cap (cmap xlo w0 xs D)).card ≤ 1 + D * (xs.length / (cap + 1))) ∧
    (∀ D : ℕ, CondG D cap (cmap xlo w0 xs D) →
      (∀ u : Label, u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u) ∧
      (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), nodeCount xlo w0 xs u ≤ cap) ∧
      ([] ∈ leafSet D cap (cmap xlo w0 xs D) ↔ nodeCount xlo w0 xs [] ≤ cap) ∧
      (∀ (b : Bool) (v : Label), b :: v ∈ leafSet D cap (cmap xlo w0 xs D) ↔
        nodeCount xlo w0 xs (b :: v) ≤ cap ∧ cap < nodeCount xlo w0 xs v)) ∧
    (∀ D D' : ℕ, D ≤ D' → CondG D cap (cmap xlo w0 xs D) →
      CondG D' cap (cmap xlo w0 xs D') ∧ leafSet D' cap (cmap xlo w0 xs D') = leafSet D cap (cmap xlo w0 xs D)) ∧
    (xs.Nodup → 1 ≤ cap → ∃ D, IsGDepth xlo w0 xs cap D) ∧
    (∀ M : ℕ, CondG M cap (cmap xlo w0 xs M) → IsGDepth xlo w0 xs cap (gDepth cap (cmap xlo w0 xs M) M)) ∧
    (∀ D : ℕ, IsGDepth xlo w0 xs cap D →
      (D = 0 ↔ nodeCount xlo w0 xs [] ≤ cap) ∧
      (cap < nodeCount xlo w0 xs [] → (∃ u : Label, cap < nodeCount xlo w0 xs u ∧ u.length + 1 = D) ∧
        ∀ u : Label, cap < nodeCount xlo w0 xs u → u.length + 1 ≤ D) ∧
      (∃ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length = D) ∧
      (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), u.length ≤ D) ∧
      (1 ≤ cap → (xs.length : ℝ) / cap ≤ 2 ^ D ∧ Real.logb 2 ((xs.length : ℝ) / cap) ≤ (D : ℝ)) ∧
      (leafSet D cap (cmap xlo w0 xs D)).card ≤ 1 + D * (xs.length / (cap + 1))) := by
  sorry

/-! ### `#(u)` is the count of the book's cell of `u` -/

/-- The count at `l` of the labels `f y` of a list `ys` is the number of its entries passing a test `p` that holds on
`ys` exactly when `f y = l`. -/
theorem countOf_map_eq_length_filter {β : Type*} (f : β → Label) (l : Label) (p : β → Bool) :
    ∀ ys : List β, (∀ y ∈ ys, p y = true ↔ f y = l) → countOf (ys.map f) l = (ys.filter p).length := by
  sorry

open scoped Classical in
/-- **`#(u)` is the book's cell count.** For points of the closed root box (positive widths), `#(u)`, the number of
points whose depth-`|u|` label is `u`, is the number of points in the book's cell of `u` (Locate's `bookCell`: sec-rp's
half-open cells, closed where they reach the upper end of the root box), by Locate's `locate_eq_iff`. -/
theorem nodeCount_eq_card_cell (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (u : Label) :
    nodeCount xlo w0 xs u = (xs.filter fun x => decide (x ∈ bookCell xlo w0 u)).length := by
  sorry

end ProveDog.DecisionTheory.L1MDE.GDepthFinite
