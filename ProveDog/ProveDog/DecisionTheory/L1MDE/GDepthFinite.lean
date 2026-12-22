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
public import ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthBound
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDog.ProveDog.RegularPaving.Locate
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finsupp.Basic

/-!
# Lem-Threshold for points of `R^d`, and the finiteness of `D^G`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite. Of the three layers (definitions, statements, proofs),
this is the proof layer. The definitions (`cmap`, `nodeCount`, `IsGDepth`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GDepthFinite`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GDepthFinite`, which this module never imports. It imports the Defs
layers of GDepthFinite, Depth, Locate, Aspect, ThresholdPaving, CountMap and Labels; the proof modules of GDepthBound
(for `condG_of_cells_le_one`, `gDepth_eq_one_add_max`, `div_cap_le_two_pow_gDepth`, `logb_div_cap_le_gDepth`,
`card_leafSet_le_gDepth`), Depth (for `gDepth_le`, `condG_gDepth`, `condG_iff_gDepth_le`, `gDepth_eq_zero_iff`,
`condG_mono`, `leafSet_coarsen`, `exists_leaf_length_eq_gDepth`, `leaf_length_le_gDepth`), ThresholdPaving (for
`ancClosed_internalSet`, `leafD_cover`, `card_leafSet`, `card_leafSet_le`, `mem_internalSet_iff`, `mem_leafSet`,
`isLeafD_iff`, `leaf_depth_le`, `leaf_mass_le`, `internal_depth_lt`, `mass_le_mass_truncate`, `mass_root`), CountMap
(for `countOf_nil`, `countOf_cons`, `atDepth_countOf`, `total_countOf`, `coarsen_countOf`) and Labels (for
`truncate_length`), cited under their frozen Statements names, never re-proved; Locate's proof module
(`ProveDog.ProveDog.RegularPaving.Locate`, ported in parallel and landed green before this module) is imported and
cited by its frozen Statements names (`locate_separates`, `length_locate`, `truncate_locate`, `locate_eq_iff`); and
narrow Mathlib (`Mathlib.Analysis.SpecialFunctions.Log.Base` for `Real.logb`, `Mathlib.Data.List.Nodup` for
`xs.Nodup`, both the Statements' own, plus `Mathlib.Data.Finsupp.Basic` for `Finsupp.add_apply` /
`Finsupp.single_apply`, used directly below as the source does).

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
- the root box has POSITIVE widths (`hw`, Dfn-RP's root box). A box computed from the sample, such as its box hull,
  can have a zero width (one point, or all points equal in one coordinate); such a box is outside this statement;
- `#(u)` is the number of points whose depth-`|u|` label (`locate`) is `u`. `locate` follows the book's rule (the
  right child exactly when the midpoint is at most the coordinate), and this is the number of points in the book's
  cell of `u` (Locate's `bookCell`): `nodeCount_eq_card_cell`, from
  Locate's `locate_eq_iff`, for points of the closed root box with positive widths (CorCoarsen's `mass_cmap` is the
  cube's form of it);
- "a well-defined RP of depth at most `D`" is stated as: `S_{cap,D}` is ancestor-closed (an RP by Lem-Internal (i),
  ThresholdPaving's trees), its leaves have depth at most `D`, and every depth-`D` cell lies below exactly one leaf;
- `D^G` is a depth with the property `IsGDepth` (the least depth with (G)), not a function value: "finite" is
  `∃ D, IsGDepth xlo w0 xs cap D`, and the "whenever `D^G` is finite" clauses are stated for every such `D`;
- `log_2(n/cap)` is Mathlib's `Real.logb 2` (at `n = 0` it reads `logb 2 0 = 0`, as in GDepthBound);
- the root box and the points' membership in it (`hw`, `hin`) are used only by the finiteness; (i), (ii) and (iii)'s
  first sentence hold for any list of points.
Not here: `D = ∞`.
Setting, not extra hypotheses: `d >= 1` (`NeZero d`), the positive root widths (`hw`) and the points in the root box
(`hin`) are the statement's setting; `xs.Nodup` ("the points are distinct") and `1 <= cap` are the statement's own,
inside the finiteness clause.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/GDepthFinite.lean` (namespace `ProveDog.DecisionTheory.L1MDE.GDepthFinite`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving` and
`ProveDog.L1MDE.Depth` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.Depth`. The source's own definitions
(`cmap`, `nodeCount`, `IsGDepth`) are in the Defs layer; this module defines nothing. The statements are unchanged and
in the Statements layer's order. Every hypothesis is the statement's own. Where a proof departs from the source's:
- OPEN: this module keeps the Statements' exact `open` line (so `GDepthBound` is NOT opened by it, matching the
  Statements' own docstring: GDepthBound has no Defs layer and no statement of this module names it), and ADDS one
  further `open ProveDog.DecisionTheory.L1MDE.GDepthBound` line (not in the Statements) so that
  `condG_of_cells_le_one`, `gDepth_eq_one_add_max`, `div_cap_le_two_pow_gDepth`, `logb_div_cap_le_gDepth` and
  `card_leafSet_le_gDepth` are cited unqualified exactly as the v4.32 source's own `open` line (which did open
  GDepthBound) already does.
- `length_lt_of_condG`: the source's `by_contra` + `not_lt.1` becomes a `Nat.lt_or_ge` case split (`by_contra` needs a
  tactic file this module does not import; as the green ThresholdPaving port's `internal_depth_lt` already does).
- `nodeCount_root`, `nodeCount_le_truncate`, `exists_isGDepth`, `condG_leafSet_mono`: the source's `le_rfl` on `ℕ`
  becomes `Nat.le_refl _` (as the green GDepthBound / ThresholdPaving ports already do for `le_rfl` on `ℕ`).
- `mem_internalSet_cmap`, `lt_nodeCount_iff`, `lem_threshold_i`: the source's `le_of_lt` on `ℕ` becomes
  `show _ ≤ _ by omega` (as the green ThresholdPaving port's `mem_internalSet` / `mem_internalSet_iff` already do).
- `isGDepth_gDepth`: the source's `le_total` / `le_trans` on `ℕ` becomes a `Nat.lt_or_ge` case split and
  `Nat.le_trans`.
- `isGDepth_unique`: the source's `le_antisymm` on `ℕ` becomes `Nat.le_antisymm` (as the green Depth port's
  `exists_leaf_length_eq_gDepth` already does).
- `lt_nodeCount_iff`, `lem_threshold_i`, `lem_threshold_ii`: the source's `mass_cmap (xlo := xlo) (w0 := w0) (xs := xs)`
  drops its three named arguments (`mass_cmap h`, with `xlo`, `w0` and `xs` unified from the goal, as the source's own
  `mem_internalSet_cmap` already does); `nodeCount_root` keeps them.
- `exists_bound_of_forall_mem`: the source's `le_trans (le_max_left Ka Kl) hM` / `le_trans (le_max_right Ka Kl) hM`
  become `by omega` (`omega` decides `Nat.max` directly), dropping three generic order-lemma names on `ℕ`.
- Four private helpers, never in Defs:
  - `gdepthFinite_map_truncate_locate_aux` stands behind `coarsen_cmap`'s `List.map_map` / `List.map_congr_left`
    step: that exact step is used directly in the green `Depth.lean`'s `yCount_truncate`, but even there it sits
    behind a `first` with a re-proved fallback, so it is wrapped the same way here, the source's step first;
  - `gdepthFinite_nodup_map_aux` stands behind `gDepth_finite`'s `List.Nodup.map_on`: confirmed nowhere in a green
    release module (only the Statements' own `Mathlib.Data.List.Nodup` import, which supplies `xs.Nodup` itself,
    gives any basis for trusting the name), so it is wrapped, the source's step first;
  - `gdepthFinite_filter_cons_pos_aux` / `gdepthFinite_filter_cons_neg_aux` stand behind
    `countOf_map_eq_length_filter`'s `List.filter_cons_of_pos` / `_of_neg`: confirmed only inside a private-aux
    `first` in the green `PathRefine.lean` (never used bare there either), so the same three-way `first`
    (the Mathlib name, `List.filter_cons` unfolded with `if_pos` / `if_neg`, `simp`) is copied here verbatim under
    new names.
- `countOf_apply_eq_zero`, `countOf_apply_le_one`, `countOf_map_eq_length_filter`: otherwise unchanged from the
  source; their `if_pos` / `if_neg` steps compile with a deprecation warning only (the writer template's own HARD
  RULE note), so they are kept bare rather than wrapped.
- `nodeCount_eq_card_cell`: unchanged from the source; `decide_eq_true` and `of_decide_eq_true` are both confirmed
  used directly (not merely as a `first` fallback) in the green `Thresholds.lean` and `Numbers.lean`.
- Every other proof step is the source's own, read against the release Depth / ThresholdPaving / CountMap / Labels
  proof modules' confirmed signatures (their namespaces unchanged by the move).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.GDepthFinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Depth ProveDog.RegularPaving.Aspect ProveDog.RegularPaving.Locate

open ProveDog.DecisionTheory.L1MDE.GDepthBound

variable {d : ℕ} [NeZero d]

variable {xlo w0 : Fin d → ℝ} {xs : List (Fin d → ℝ)}

/-! ### Helpers (private to this proof module) -/

/-- The depth-`D` labels of a mapped-then-truncated sample are the depth-`D` labels directly (the source's
`List.map_map` / `List.map_congr_left` step of `coarsen_cmap`, re-proved by induction on the list). -/
private theorem gdepthFinite_map_truncate_locate_aux {D M : ℕ} (h : D ≤ M) :
    ∀ ys : List (Fin d → ℝ),
      (ys.map fun x => locate xlo w0 x M).map (truncate D) = ys.map fun x => locate xlo w0 x D
  | [] => rfl
  | y :: ys => by
    show truncate D (locate xlo w0 y M) :: (ys.map fun x => locate xlo w0 x M).map (truncate D) =
      locate xlo w0 y D :: ys.map fun x => locate xlo w0 x D
    rw [truncate_locate y h, gdepthFinite_map_truncate_locate_aux h ys]

/-- A list mapped along an injective-on-it function stays without repetition (the source's `List.Nodup.map_on`,
re-proved by induction on the list). -/
private theorem gdepthFinite_nodup_map_aux {α β : Type*} (f : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hinj, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, gdepthFinite_nodup_map_aux f l
      (fun x hx y hy hxy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hxy) hnd.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.1 hmem
    have hay : a = y := hinj a (List.Mem.head l) y (List.Mem.tail a hy) hfy.symm
    have hal : a ∈ l := by rw [hay]; exact hy
    exact hnd.1 hal

/-- `filter` on a cons whose head passes the test (core's `List.filter_cons_of_pos`). -/
private theorem gdepthFinite_filter_cons_pos_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : q a = true) :
    (a :: l).filter q = a :: l.filter q := by
  first
  | exact List.filter_cons_of_pos h
  | (rw [List.filter_cons, if_pos h]; done)
  | (simp [h]; done)

/-- `filter` on a cons whose head fails the test (core's `List.filter_cons_of_neg`). -/
private theorem gdepthFinite_filter_cons_neg_aux {α : Type*} (q : α → Bool) (a : α) (l : List α)
    (h' : ¬ q a = true) : (a :: l).filter q = l.filter q := by
  first
  | exact List.filter_cons_of_neg h'
  | (rw [List.filter_cons, if_neg h']; done)
  | (simp [h']; done)

/-! ### The count maps of the located points -/

/-- The count map at depth `M` is at depth `M`. -/
theorem atDepth_cmap {M : ℕ} : AtDepth M (cmap xlo w0 xs M) := by
  apply atDepth_countOf
  intro l hl
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hl
  exact length_locate x M

/-- The count map holds the `n` points. -/
theorem total_cmap {M : ℕ} : total (cmap xlo w0 xs M) = xs.length := by
  unfold cmap
  rw [total_countOf, List.length_map]

/-- **Coarsening the located counts.** The depth-`M` counts coarsened to `D <= M` are the depth-`D` counts. -/
theorem coarsen_cmap {D M : ℕ} (h : D ≤ M) : coarsen D (cmap xlo w0 xs M) = cmap xlo w0 xs D := by
  unfold cmap
  rw [coarsen_countOf]
  first
  | (rw [List.map_map]
     congr 1
     apply List.map_congr_left
     intro x _
     show truncate D (locate xlo w0 x M) = locate xlo w0 x D
     exact truncate_locate x h)
  | exact congrArg countOf (gdepthFinite_map_truncate_locate_aux h xs)

/-- On the count map at a depth `M >= |u|`, `mass` is `#(u)`. -/
theorem mass_cmap {u : Label} {M : ℕ} (h : u.length ≤ M) :
    mass (cmap xlo w0 xs M) u = nodeCount xlo w0 xs u := by
  unfold mass nodeCount
  rw [coarsen_cmap h]

/-- `#(ρ) = n`. -/
theorem nodeCount_root : nodeCount xlo w0 xs [] = xs.length := by
  rw [← mass_cmap (xlo := xlo) (w0 := w0) (xs := xs) (u := []) (M := 0) (Nat.le_refl _), mass_root, total_cmap]

/-- **Monotonicity.** A node holds at most the points of each of its ancestors. -/
theorem nodeCount_le_truncate (k : ℕ) (u : Label) :
    nodeCount xlo w0 xs u ≤ nodeCount xlo w0 xs (truncate k u) := by
  have hc : AtDepth u.length (cmap xlo w0 xs u.length) := atDepth_cmap
  have hk : (truncate k u).length ≤ u.length := by
    rw [truncate_length]
    omega
  calc nodeCount xlo w0 xs u = mass (cmap xlo w0 xs u.length) u :=
        (mass_cmap (u := u) (M := u.length) (Nat.le_refl _)).symm
    _ ≤ mass (cmap xlo w0 xs u.length) (truncate k u) := mass_le_mass_truncate hc k u
    _ = nodeCount xlo w0 xs (truncate k u) := mass_cmap hk

/-- Under (G) at `D`, an over-full node has depth `< D`. -/
theorem length_lt_of_condG {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label}
    (h : cap < nodeCount xlo w0 xs u) : u.length < D := by
  rcases Nat.lt_or_ge u.length D with hlt | hge
  · exact hlt
  · exfalso
    have hlen : (truncate D u).length = D := by
      rw [truncate_length]
      omega
    have h1 : nodeCount xlo w0 xs u ≤ nodeCount xlo w0 xs (truncate D u) := nodeCount_le_truncate D u
    have h2 : nodeCount xlo w0 xs (truncate D u) = cmap xlo w0 xs D (truncate D u) := by
      unfold nodeCount
      rw [hlen]
    have h3 : cmap xlo w0 xs D (truncate D u) ≤ cap := hG (truncate D u) hlen
    omega

/-- `S_{cap,D} = {u : #(u) > cap, |u| < D}`: the internal nodes of `s*_D` are the book's. -/
theorem mem_internalSet_cmap {cap D : ℕ} {u : Label} :
    u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u ∧ u.length < D := by
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  rw [mem_internalSet_iff hc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : cap < mass (cmap xlo w0 xs D) u := h1
    rw [mass_cmap (show u.length ≤ D by omega)] at h1'
    exact ⟨h1', h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    show cap < mass (cmap xlo w0 xs D) u
    rw [mass_cmap (show u.length ≤ D by omega)]
    exact h1

/-- Under (G) at `D`, a node is over-full exactly when it is over-full on the depth-`D` counts. -/
theorem lt_nodeCount_iff {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label} :
    cap < nodeCount xlo w0 xs u ↔ cap < mass (cmap xlo w0 xs D) u := by
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  constructor
  · intro h
    have hlt : u.length < D := length_lt_of_condG hG h
    rw [mass_cmap (show u.length ≤ D by omega)]
    exact h
  · intro h
    have hlt : u.length < D := internal_depth_lt hc hG h
    rw [mass_cmap (show u.length ≤ D by omega)] at h
    exact h

/-- Under (G) at `D`, the leaves of `s*`, in the book's counts: not over-full, and the root or a child of an over-full
node. -/
theorem mem_leafSet_cmap_iff {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) {u : Label} :
    u ∈ leafSet D cap (cmap xlo w0 xs D) ↔
      nodeCount xlo w0 xs u ≤ cap ∧ (u = [] ∨ cap < nodeCount xlo w0 xs (parent u)) := by
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  rw [mem_leafSet hc, isLeafD_iff hc hG]
  unfold IsLeaf Internal
  rw [← lt_nodeCount_iff hG, ← lt_nodeCount_iff hG, not_lt]

/-- The leaves of the truncated threshold paving `s*_D` have depth at most `D` (any count map at depth `D`). -/
theorem length_le_of_mem_leafSet {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {u : Label}
    (hu : u ∈ leafSet D cap c) : u.length ≤ D := by
  rw [mem_leafSet hc] at hu
  rcases hu.2 with h0 | hp
  · rw [h0]
    exact Nat.zero_le _
  · cases u with
    | nil => exact Nat.zero_le _
    | cons b v =>
      have h : v.length < D := hp.2
      show v.length + 1 ≤ D
      omega

/-! ### Distinct points: at most one point per deep cell -/

/-- A label not in the list has count `0`. -/
theorem countOf_apply_eq_zero (ys : List Label) {l : Label} (h : l ∉ ys) : countOf ys l = 0 := by
  induction ys with
  | nil => simp [countOf_nil]
  | cons a ys ih =>
    rw [List.mem_cons, not_or] at h
    rw [countOf_cons, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h.1), zero_add]
    exact ih h.2

/-- In a list without repetitions, every label has count at most `1`. -/
theorem countOf_apply_le_one (ys : List Label) (hnd : ys.Nodup) (l : Label) : countOf ys l ≤ 1 := by
  induction ys with
  | nil => simp [countOf_nil]
  | cons a ys ih =>
    rw [List.nodup_cons] at hnd
    rw [countOf_cons, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hal : a = l
    · have h0 : countOf ys l = 0 := countOf_apply_eq_zero ys (by rw [← hal]; exact hnd.1)
      rw [if_pos hal]
      omega
    · rw [if_neg hal, zero_add]
      exact ih hnd.2

/-- Finitely many eventual properties hold together eventually: a common bound over a finite list (elementary; the
`Filter.atTop` form is Mathlib's `Filter.eventually_all_finset`, not used here). -/
theorem exists_bound_of_forall_mem {β : Type*} (Q : β → ℕ → Prop) :
    ∀ l : List β, (∀ b ∈ l, ∃ K, ∀ M, K ≤ M → Q b M) → ∃ K, ∀ b ∈ l, ∀ M, K ≤ M → Q b M
  | [], _ => ⟨0, fun b hb => by simp at hb⟩
  | a :: l, h => by
    obtain ⟨Ka, hKa⟩ := h a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨Kl, hKl⟩ := exists_bound_of_forall_mem Q l (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))
    refine ⟨max Ka Kl, fun b hb M hM => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hKa M (by omega)
    · exact hKl b hb' M (by omega)

/-- **Distinct points are separated, all at once.** For points of the closed root box (positive widths), from some
depth on, two points with one label are equal. -/
theorem exists_separating_depth (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) :
    ∃ K, ∀ M, K ≤ M → ∀ x ∈ xs, ∀ y ∈ xs, locate xlo w0 x M = locate xlo w0 y M → x = y := by
  have hpair : ∀ x ∈ xs, ∃ K, ∀ M, K ≤ M → ∀ y ∈ xs, locate xlo w0 x M = locate xlo w0 y M → x = y := by
    intro x hx
    obtain ⟨K, hK⟩ := exists_bound_of_forall_mem (fun y M => locate xlo w0 x M = locate xlo w0 y M → x = y) xs
      (fun y hy => by
        by_cases hxy : x = y
        · exact ⟨0, fun _ _ _ => hxy⟩
        · obtain ⟨K, hK⟩ := locate_separates hw (hin x hx) (hin y hy) hxy
          exact ⟨K, fun M hM he => absurd he (hK M hM)⟩)
    exact ⟨K, fun M hM y hy => hK y hy M hM⟩
  obtain ⟨K, hK⟩ := exists_bound_of_forall_mem
    (fun x M => ∀ y ∈ xs, locate xlo w0 x M = locate xlo w0 y M → x = y) xs hpair
  exact ⟨K, fun M hM x hx => hK x hx M hM⟩

/-- **Lem-Threshold (iii): if `cap >= 1` and the points are distinct, `D^G` is finite.** Distinct points of the
closed root box (positive widths) satisfy (G) at every depth `M >= K`, for some `K`: from some depth on each cell holds
at most one point. -/
theorem gDepth_finite (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (hnd : xs.Nodup)
    {cap : ℕ} (hcap : 1 ≤ cap) : ∃ K, ∀ M, K ≤ M → CondG M cap (cmap xlo w0 xs M) := by
  obtain ⟨K, hK⟩ := exists_separating_depth hw hin
  refine ⟨K, fun M hM => condG_of_cells_le_one (fun l _ => ?_) hcap⟩
  have hnd' : (xs.map fun x => locate xlo w0 x M).Nodup := by
    first
    | exact List.Nodup.map_on (hK M hM) hnd
    | exact gdepthFinite_nodup_map_aux _ xs (hK M hM) hnd
  exact countOf_apply_le_one _ hnd' l

/-! ### The (G)-depth `D^G` -/

/-- For every `M` with (G) at `M`, Depth's `gDepth` of the depth-`M` counts is `D^G`, the least depth with (G). -/
theorem isGDepth_gDepth {cap M : ℕ} (hG : CondG M cap (cmap xlo w0 xs M)) :
    IsGDepth xlo w0 xs cap (gDepth cap (cmap xlo w0 xs M) M) := by
  have hc : AtDepth M (cmap xlo w0 xs M) := atDepth_cmap
  have hle : gDepth cap (cmap xlo w0 xs M) M ≤ M := gDepth_le hc
  refine ⟨?_, fun D' hD' => ?_⟩
  · have h := condG_gDepth hc hG
    rw [coarsen_cmap hle] at h
    exact h
  · rcases Nat.lt_or_ge D' M with hlt | hge
    · have hD'M : D' ≤ M := by omega
      have h0 : CondG D' cap (coarsen D' (cmap xlo w0 xs M)) := by
        rw [coarsen_cmap hD'M]
        exact hD'
      exact (condG_iff_gDepth_le hc hG hD'M).1 h0
    · exact Nat.le_trans hle hge

/-- `D^G` is unique. -/
theorem isGDepth_unique {cap D D' : ℕ} (h : IsGDepth xlo w0 xs cap D) (h' : IsGDepth xlo w0 xs cap D') : D = D' :=
  Nat.le_antisymm (h.2 D' h'.1) (h'.2 D h.1)

/-- **`D^G` is finite** for distinct points of the closed root box and `cap >= 1`. -/
theorem exists_isGDepth (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (hnd : xs.Nodup)
    {cap : ℕ} (hcap : 1 ≤ cap) : ∃ D, IsGDepth xlo w0 xs cap D := by
  obtain ⟨K, hK⟩ := gDepth_finite hw hin hnd hcap
  exact ⟨_, isGDepth_gDepth (hK K (Nat.le_refl _))⟩

/-- At `D = D^G`, Depth's `gDepth` of the depth-`D` counts is `D`. -/
theorem gDepth_cmap_eq {cap D : ℕ} (hD : IsGDepth xlo w0 xs cap D) : gDepth cap (cmap xlo w0 xs D) D = D :=
  isGDepth_unique (isGDepth_gDepth hD.1) hD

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
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  refine ⟨fun u => mem_internalSet_cmap, ancClosed_internalSet hc, fun u hu => length_le_of_mem_leafSet hc hu,
    fun l hl => ?_, fun u hu hlt => ?_, card_leafSet hc, ?_⟩
  · obtain ⟨u, hu, hul, huniq⟩ := leafD_cover (cap := cap) hc hl
    exact ⟨u, (mem_leafSet hc).2 hu, hul, fun w hw hwl => huniq w ((mem_leafSet hc).1 hw) hwl⟩
  · rw [mem_leafSet hc] at hu
    have hnot : ¬ InternalD D cap (cmap xlo w0 xs D) u := hu.1
    rw [← mass_cmap (show u.length ≤ D by omega)]
    exact not_lt.1 (fun h => hnot ⟨h, hlt⟩)
  · have h := card_leafSet_le (cap := cap) hc
    rw [total_cmap] at h
    exact h

/-- **Lem-Threshold (ii).** Under (G) at `D`: `S_{cap,D} = S_cap` (over the nodes of every depth); every leaf of `s*`
holds at most `cap` points; the root is a leaf exactly when `#(ρ) <= cap`, and a node `b :: v` below the root is a
leaf exactly when `#(b :: v) <= cap < #(v)`. -/
theorem lem_threshold_ii {cap D : ℕ} (hG : CondG D cap (cmap xlo w0 xs D)) :
    (∀ u : Label, u ∈ internalSet cap (cmap xlo w0 xs D) D ↔ cap < nodeCount xlo w0 xs u) ∧
    (∀ u ∈ leafSet D cap (cmap xlo w0 xs D), nodeCount xlo w0 xs u ≤ cap) ∧
    ([] ∈ leafSet D cap (cmap xlo w0 xs D) ↔ nodeCount xlo w0 xs [] ≤ cap) ∧
    (∀ (b : Bool) (v : Label), b :: v ∈ leafSet D cap (cmap xlo w0 xs D) ↔
      nodeCount xlo w0 xs (b :: v) ≤ cap ∧ cap < nodeCount xlo w0 xs v) := by
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  refine ⟨fun u => ?_, fun u hu => ?_, ?_, fun b v => ?_⟩
  · rw [mem_internalSet_cmap]
    exact ⟨fun h => h.1, fun h => ⟨h, length_lt_of_condG hG h⟩⟩
  · have hL : IsLeaf cap (cmap xlo w0 xs D) u := (isLeafD_iff hc hG).1 ((mem_leafSet hc).1 hu)
    rw [← mass_cmap (leaf_depth_le hc hG hL)]
    exact leaf_mass_le hL
  · rw [mem_leafSet_cmap_iff hG]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl rfl⟩⟩
  · rw [mem_leafSet_cmap_iff hG]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 (List.cons_ne_nil b v)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩

/-- **Lem-Threshold (iii), the first sentence.** If (G) holds at `D`, it holds at every `D' >= D`, and
`s*_{D'} = s*_D = s*` (every `D' >= D`: the located counts exist at every depth). -/
theorem condG_leafSet_mono {cap D D' : ℕ} (hD : D ≤ D') (hG : CondG D cap (cmap xlo w0 xs D)) :
    CondG D' cap (cmap xlo w0 xs D') ∧ leafSet D' cap (cmap xlo w0 xs D') = leafSet D cap (cmap xlo w0 xs D) := by
  have hc : AtDepth D' (cmap xlo w0 xs D') := atDepth_cmap
  have hco : coarsen D (cmap xlo w0 xs D') = cmap xlo w0 xs D := coarsen_cmap hD
  have hco' : coarsen D' (cmap xlo w0 xs D') = cmap xlo w0 xs D' := coarsen_cmap (Nat.le_refl _)
  have hG0 : CondG D cap (coarsen D (cmap xlo w0 xs D')) := by
    rw [hco]
    exact hG
  have hG' : CondG D' cap (cmap xlo w0 xs D') := by
    have h := condG_mono hc hD hG0
    rw [hco'] at h
    exact h
  refine ⟨hG', ?_⟩
  have hgD : gDepth cap (cmap xlo w0 xs D') D' ≤ D := (condG_iff_gDepth_le hc hG' hD).1 hG0
  have h := leafSet_coarsen hc hgD hD
  rw [hco] at h
  exact h.symm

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
  have hc : AtDepth D (cmap xlo w0 xs D) := atDepth_cmap
  have hG : CondG D cap (cmap xlo w0 xs D) := hD.1
  have hg : gDepth cap (cmap xlo w0 xs D) D = D := gDepth_cmap_eq hD
  have hn : total (cmap xlo w0 xs D) = xs.length := total_cmap
  have hroot : mass (cmap xlo w0 xs D) [] = nodeCount xlo w0 xs [] := mass_cmap (u := []) (Nat.zero_le D)
  refine ⟨?_, fun hr => ?_, ?_, fun u hu => ?_, fun hcap => ?_, ?_⟩
  · have e := gDepth_eq_zero_iff hc hG
    rw [hg, hroot] at e
    exact e
  · have hr' : cap < mass (cmap xlo w0 xs D) [] := by
      rw [hroot]
      exact hr
    obtain ⟨⟨u, hu1, hu2⟩, hall⟩ := gDepth_eq_one_add_max hc hG hr'
    rw [hg] at hu2
    refine ⟨⟨u, (lt_nodeCount_iff hG).2 hu1, hu2⟩, fun v hv => ?_⟩
    have h := hall v ((lt_nodeCount_iff hG).1 hv)
    rw [hg] at h
    exact h
  · have h := exists_leaf_length_eq_gDepth (cap := cap) hc
    rw [hg] at h
    exact h
  · have h := leaf_length_le_gDepth hc hu
    rw [hg] at h
    exact h
  · have h1 := div_cap_le_two_pow_gDepth hc hG hcap
    have h2 := logb_div_cap_le_gDepth hc hG hcap
    rw [hg, hn] at h1
    rw [hg, hn] at h2
    exact ⟨h1, h2⟩
  · have h := card_leafSet_le_gDepth (cap := cap) hc
    rw [hg, hn] at h
    exact h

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
      (leafSet D cap (cmap xlo w0 xs D)).card ≤ 1 + D * (xs.length / (cap + 1))) :=
  ⟨fun D => lem_threshold_i cap D, fun _ hG => lem_threshold_ii hG,
    fun _ _ hDD' hG => condG_leafSet_mono hDD' hG, fun hnd hcap => exists_isGDepth hw hin hnd hcap,
    fun _ hG => isGDepth_gDepth hG, fun _ hD => lem_threshold_iii_gDepth hD⟩

/-! ### `#(u)` is the count of the book's cell of `u` -/

/-- The count at `l` of the labels `f y` of a list `ys` is the number of its entries passing a test `p` that holds on
`ys` exactly when `f y = l`. -/
theorem countOf_map_eq_length_filter {β : Type*} (f : β → Label) (l : Label) (p : β → Bool) :
    ∀ ys : List β, (∀ y ∈ ys, p y = true ↔ f y = l) → countOf (ys.map f) l = (ys.filter p).length
  | [], _ => by simp [countOf_nil]
  | y :: ys, hp => by
    have ih := countOf_map_eq_length_filter f l p ys fun z hz => hp z (List.mem_cons.2 (Or.inr hz))
    have hy := hp y (List.mem_cons.2 (Or.inl rfl))
    rw [List.map_cons, countOf_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases h : f y = l
    · rw [if_pos h, gdepthFinite_filter_cons_pos_aux p y ys (hy.2 h), List.length_cons]
      omega
    · have hn : ¬ p y = true := fun e => h (hy.1 e)
      rw [if_neg h, gdepthFinite_filter_cons_neg_aux p y ys hn, zero_add]

open scoped Classical in
/-- **`#(u)` is the book's cell count.** For points of the closed root box (positive widths), `#(u)`, the number of
points whose depth-`|u|` label is `u`, is the number of points in the book's cell of `u` (Locate's `bookCell`: sec-rp's
half-open cells, closed where they reach the upper end of the root box), by Locate's `locate_eq_iff`. -/
theorem nodeCount_eq_card_cell (hw : ∀ i, 0 < w0 i) (hin : ∀ x ∈ xs, x ∈ closedBox xlo w0 []) (u : Label) :
    nodeCount xlo w0 xs u = (xs.filter fun x => decide (x ∈ bookCell xlo w0 u)).length := by
  unfold nodeCount cmap
  exact countOf_map_eq_length_filter (fun x => locate xlo w0 x u.length) u
    (fun x => decide (x ∈ bookCell xlo w0 u)) xs fun x hx =>
      ⟨fun e => (locate_eq_iff hw (hin x hx) u).2 (of_decide_eq_true e),
        fun e => decide_eq_true ((locate_eq_iff hw (hin x hx) u).1 e)⟩

end ProveDog.DecisionTheory.L1MDE.GDepthFinite

#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.atDepth_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.total_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.coarsen_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.mass_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.nodeCount_root
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.nodeCount_le_truncate
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.length_lt_of_condG
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.mem_internalSet_cmap
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.lt_nodeCount_iff
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.mem_leafSet_cmap_iff
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.length_le_of_mem_leafSet
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.countOf_apply_eq_zero
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.countOf_apply_le_one
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.exists_bound_of_forall_mem
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.exists_separating_depth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.gDepth_finite
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.isGDepth_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.isGDepth_unique
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.exists_isGDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.gDepth_cmap_eq
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.lem_threshold_i
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.lem_threshold_ii
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.condG_leafSet_mono
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.lem_threshold_iii_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.lem_threshold
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.countOf_map_eq_length_filter
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthFinite.nodeCount_eq_card_cell
