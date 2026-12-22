/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Locate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Defs.PartialOrder

/-!
# Thm-DSSC as written: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem. Of the three layers (definitions, statements, proofs), this is
the proof layer. The definitions (`roundRows`, `roundTotal`, `countA`, `kstar`, `devTerm`, `deltaTau`) live in the Defs
layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCTheorem`, and each theorem below is stated, with the same name,
the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCTheorem`, which this module never imports. It imports the Defs
layers the Statements layer imports (its own, and those of DSSCConditions, MergeNoG, PathRefine, Scan, DSSC,
SparseUnion, Canonical, ThresholdPaving, CountMap, Labels, Locate and Aspect) and MergeWalk's; the proof modules of
DSSCConditions (`count_points`, `sortRecs_perm`, `sortRecs_sorted`, `thm_dssc_iii`), MergeNoG (`ancClosed_internalOf`,
`lem_mergeNoG`), MergeWalk (`exists_of_mass_pos`), PathRefine (`kappa_perm`, `inSet_rows`, `thm_dssc_i`, `thm_dssc_ii`,
`thm_dssc_iii_R`, `thm_dssc_iii_first`, `thm_dssc_iv`), Scan (`scanCount_eq_yCount`, `scan_finds_leaf`), DSSC
(`dssc_partition_invariant`, `dssc_deviation_invariant`), ThresholdPaving (`mem_leavesOf`, `exists_leafOf`,
`leafOf_unique`, `mem_internalSet_iff`, `ancClosed_internalSet`, `card_leavesOf`, `card_internalSet_le`), Labels
(`ancOrSelf_refl`, `ancOrSelf_trans`, `ancOrSelf_truncate`, `ancOrSelf_of_truncate_eq`, `leftRight_irrefl`) and Locate
(`length_locate`, `truncate_locate`, `locate_eq_iff`), all green in the release and cited under their frozen Statements
names, never re-proved; and exactly the Statements layer's Mathlib files (no tactic file: every tactic used here is Lean
core's).

THE MODEL (the v4.32 module's, unchanged) is PathRefine's (the paving, the states, the round) with DSSCConditions'
records and points.
- The count table is `c` at depth `D` (`AtDepth D c`), `n' = total c`. The paving `S` (its internal nodes) is `s*`
  (`internalSet cap c D`: the truncated threshold paving `s*_D`, which is `s*` under (G)) or `π*_D` (the paving the
  merge walk returns, `internalOf (outFinset cap c x0 rest)`, Lem-MergeNoG). Both are ancestor-closed with internal
  nodes of depth `< D` holding more than `cap` points (`sStar_piStar_setting`).
- The training sample is PathRefine's `pts`, here `trn`: labels of depth `>= D`, every stored depth-`D` cell holding
  one. `ptPaving_of_mass`: `S` and `trn` satisfy PathRefine's `PtPaving` (every internal node holds a point).
- The states `T i` (`States`), their histograms `f` (`Hist`), `C` listing `cl(N)`, the chain `θ_c ⊆ T k ⊆ θ_f`, the
  skip `keep`: PathRefine's. The round's cells `c_1 ≺ ... ≺ c_M` are the rows after MinimiseLeaves (`roundRows`), sorted
  (`hcs`, the round's setup); the scan reads their values `g` (`hg`; such a `g` exists, `exists_rowFun`).
- The validation points are a list `pts : List X` (`φn = pts.length`, all of them), `inBox x` when `x` lies in the root
  box, `lab x` its depth-`D` label; `x` lies in the cell `x_v` when `AncOrSelf v (lab x)` (for points of `R^d` labelled
  by Locate's `locate`, this is the book's cell: `points_in_cell`, `point_leaf`). `N_{θ,ϑ}` is `countA`, `κ*(ℓ)` is
  `kstar`. Records, (C) (`CondC`), (S) (Scan's `Sorted`, per partition) are DSSCConditions' and Scan's; (R) is `hR`.
- (E): a partitioning is a list `parts` of record lists whose concatenation is a reordering of the records; the total
  `roundTotal` adds each partition's scan entry (Scan's `scanCount` from pointer `0`) once. (N): the driver divides by
  `φn = pts.length`; `φn < 2^63` bounds every partition entry and the total (`total_le_phin`; in `ℕ` there is no
  overflow, and the sum is exact in any order: DSSC's `dssc_partition_invariant`).
- (ii): `∫_{A_{θ,ϑ}} f_τ` is PathRefine's cell sum `rowsInt` (exact arithmetic); `Δ_τ` is `deltaTau`, the largest
  `|∫ f_τ - N_{θ,ϑ}/φn|` over a list of the round's ordered pairs. Floating point is an arbitrary function `fl` of the
  count matrix (the refinement fixed).

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
- (ii)'s integral is the cell sum `rowsInt`, not a Lebesgue integral (see "Not here"); `Δ_τ`'s maximum is over a
  list of pairs (`foldr max 0`); floating point enters only as an arbitrary function of the counts.
- "s* or π*_D" is a hypothesis naming the two pavings (`hSstar`); the `s*` branch is `s*_D`, so it needs no (G).
- The cells `c_1 ≺ ... ≺ c_M` being sorted (`hcs`) and the scan's values `g` agreeing with the rows (`hg`) are the
  round's setup ("Call the result `c_1 ≺ ... ≺ c_M`"), as hypotheses.
- (S) is Scan's `Sorted` (left-right order, repeats allowed; two labels in strict left-right order are never nested,
  which is (S)'s antichain clause). (iii)'s sort needs the records' depths `<= D` (the sort key, `Labels.lo D`).
- (iii)'s first round needs a nonempty training sample (`trn.Nonempty`), implicit in the book ("the root, which holds
  a point"). Its records "returned before MinimiseLeaves" are modelled as the pushforward to the leaves (as in
  DSSCConditions); the scan returns a record at the leaf above it (`scan_finds_leaf`).
- The leaf map "the leaf of `s*` containing it" is any `toLeaf` with that property (one exists: `exists_toLeaf`).
- `κ*` is a function on the leaves (`kstar`), at most `|L(S)| <= 1 + D floor(n'/(cap+1))` entries (`card_leaves_le`:
  ThresholdPaving's `card_leafSet_le` argument for any `S` inside `S_#` cut at `D`, so also for `π*_D`).
Not here: the Lebesgue integral `∫_{A_{θ,ϑ}} f_τ` and its identification with the cell sum (a FRAGMENT: the cell sum
is what is certified); (E) as a statement about Spark; floating-point arithmetic itself; the binary search of
Prop-PointImage in (iv) (PathRefine's `point_location` is the merge form); the aggregated `κ*` records (merging records
of one label); the code's TimSort; Lem-Scan's cost bound.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/DSSCTheorem.lean` (namespace `ProveDog.DecisionTheory.L1MDE.DSSCTheorem`,
unchanged; importing `ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions`, `IasCert.L1MDE.MergeNoG` and
`ProveDog.ProveDog.RegularPaving.Locate`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving` and `IasCert.L1MDE.SparseUnion` read as the release's `ProveDog.RegularPaving.Labels`,
`.CountMap`, `.ThresholdPaving` and `.SparseUnion`, `ProveDog.L1MDE.Canonical` as `ProveDog.RegularPaving.Canonical`,
`IasCert.L1MDE.DSSC`, `IasCert.L1MDE.Scan`, `IasCert.L1MDE.MergeNoG` and `IasCert.L1MDE.MergeWalk` as
`ProveDog.DecisionTheory.L1MDE.DSSC`, `.Scan`, `.MergeNoG` and `.MergeWalk`, and `ProveDog.L1MDE.PathRefine` as
`ProveDog.DecisionTheory.L1MDE.PathRefine`. The source's six definitions are in the Defs layer and are not repeated; its
header comment is this docstring; its 24 `#print axioms` lines are kept, one per Statements theorem. The statements are
unchanged and in the Statements layer's order. Every hypothesis is the statement's own. Where a proof departs from the
source's:
- OPEN: the Statements layer's `open` lines are kept exactly; one further block of selective `open` lines (not in the
  Statements) names the cited theorems the source's opens named: MergeWalk's `exists_of_mass_pos`, MergeNoG's
  `ancClosed_internalOf` and `lem_mergeNoG`, Scan's `scanCount_eq_yCount` and `scan_finds_leaf`, PathRefine's
  `kappa_perm`, `inSet_rows`, `thm_dssc_i`, `thm_dssc_ii`, `thm_dssc_iii_R`, `thm_dssc_iii_first` and `thm_dssc_iv`,
  DSSCConditions' `count_points`, `sortRecs_perm`, `sortRecs_sorted` and `thm_dssc_iii`, and Locate's `length_locate`,
  `truncate_locate` and `locate_eq_iff`. The source's selective open of MergeWalk's label lemmas (`ancOrSelf_trans`,
  `ancOrSelf_truncate`, `ancOrSelf_of_truncate_eq`) is dropped: they are Labels' now (port plan sec 3), unqualified
  through the opened Labels namespace, as is `leftRight_irrefl`.
- Private helpers (prefix `dsscThm_`, suffix `_aux`), never in Defs: `dsscThm_ite_pos_aux` and `dsscThm_ite_neg_aux`
  (core's deprecated `if_pos` / `if_neg`, as ThmExact's); `dsscThm_filter_cons_pos_aux` and
  `dsscThm_filter_cons_neg_aux` (core's `List.filter_cons_of_pos` / `_of_neg`, confirmed only inside a `first` in the
  green PathRefine and GDepthFinite, so GDepthFinite's three-way `first` is copied verbatim: the core name,
  `List.filter_cons` with `if_pos` / `if_neg`, `simp`); `dsscThm_mem_append_left_aux`, `dsscThm_mem_append_right_aux`
  and `dsscThm_mem_flatten_aux` (core's `List.mem_flatten`, one way, as in DSSCConditions); `dsscThm_map_congr_aux`
  (core's `List.map_congr_left`, re-proved as ThmExact's); `dsscThm_map_map_aux` (the source's `List.comp_map`, used in
  no green release module; re-proved as DSSCConditions' `dsscCond_map_map_aux`).
- `if_pos` / `if_neg` (deprecated at the pin; PORT LESSON 8): `exists_rowFun`'s `exact if_pos rfl` and
  `rw [if_neg hne]` use the `if` helpers outright; `total_eq_count_A` and `kappa_pushforward` drop the source's first
  alternative (`simp only [if_pos ..]` / `[if_neg ..]`) and keep its second, `simp [..]`, first (closed by `done`),
  against `rw` with the `if` helpers.
- `sum_filter_le_length`: `List.filter_cons_of_pos` / `_of_neg` become the filter helpers; the empty case's `simp` is
  closed by `done`, against `Nat.le_refl 0`.
- Order lemmas: `lt_of_le_of_lt` on `ℕ` (`ptPaving_of_mass`, `total_le_phin`) becomes `Nat.lt_of_le_of_lt`.
- Restated steps: `roundTotal_eq` states its per-partition equation (`hpt`, with the flatten membership `hrf` typed
  first) and its mapped equation (`hmap`) as `have`s, as ThmExact's `distCount_eq_seqCount` does, and closes by
  `unfold roundTotal` and `rw [hmap]` in place of the source's `congrArg List.sum` term; `delta_congr` states its
  per-pair equation (`hpt`: the source's `unfold devTerm` and `rw`) and its mapped equation (`hmap`) as `have`s, and
  closes by `unfold deltaTau` and `rw [hmap]` in place of the source's `congrArg (List.foldr max 0)` and `show`;
  `countA_eq` and `kappa_depth`, term proofs in the source, are tactic proofs that `exact` the source's term inside a
  `first`, as is `kappa_pushforward`'s `hc`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `sum_filter_le_length` (the empty case: `simp` against `Nat.le_refl 0`); `roundTotal_eq` (`List.mem_flatten` against
  `dsscThm_mem_flatten_aux`; `List.map_congr_left` against `dsscThm_map_congr_aux`; `unfold roundTotal` against a
  `show`); `total_eq_count_A` and `kappa_pushforward` (the `refine` through `List.map_congr_left` against the same
  through `dsscThm_map_congr_aux`; `simp` against `rw` with the `if` helpers); `delta_congr` (`List.map_congr_left`
  against `dsscThm_map_congr_aux`; `unfold deltaTau` against a `show`); `countA_eq`, `kappa_depth` and
  `kappa_pushforward`'s `hc` (`List.comp_map` against `dsscThm_map_map_aux`, against `unfold` with `rw` by
  `dsscThm_map_map_aux` and `all_goals rfl`); and the filter helpers.
- Every other proof step is the source's own, read against the cited theorems' release Statements signatures (each
  takes the source's arguments in the source's order).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSCTheorem

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.DSSC
open ProveDog.DecisionTheory.L1MDE.MergeNoG (outFinset internalOf)
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted scanCount before)
open ProveDog.RegularPaving.SparseUnion (InCl)
open ProveDog.RegularPaving.Canonical (minimiseStack)
open ProveDog.DecisionTheory.L1MDE.PathRefine (PtPaving States Hist rowsInt kappa)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (CondC sortRecs)
open ProveDog.RegularPaving.Aspect (closedBox)
open ProveDog.RegularPaving.Locate (locate bookCell)

open ProveDog.DecisionTheory.L1MDE.MergeWalk (exists_of_mass_pos)
open ProveDog.DecisionTheory.L1MDE.MergeNoG (ancClosed_internalOf lem_mergeNoG)
open ProveDog.DecisionTheory.L1MDE.Scan (scanCount_eq_yCount scan_finds_leaf)
open ProveDog.DecisionTheory.L1MDE.PathRefine (kappa_perm inSet_rows thm_dssc_i thm_dssc_ii thm_dssc_iii_R
  thm_dssc_iii_first thm_dssc_iv)
open ProveDog.DecisionTheory.L1MDE.DSSCConditions (count_points sortRecs_perm sortRecs_sorted thm_dssc_iii)
open ProveDog.RegularPaving.Locate (length_locate truncate_locate locate_eq_iff)

variable {X ι : Type*}

/-! ### Helpers (private to this proof module) -/

/-- An `if` whose condition holds is its first branch (core's deprecated `if_pos`, as ThmExact's). -/
private theorem dsscThm_ite_pos_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ic with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- An `if` whose condition fails is its second branch (core's deprecated `if_neg`, as ThmExact's). -/
private theorem dsscThm_ite_neg_aux {p : Prop} {ic : Decidable p} {α : Type*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ic with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- `filter` on a cons whose head passes the test (core's `List.filter_cons_of_pos`, as GDepthFinite's). -/
private theorem dsscThm_filter_cons_pos_aux {α : Type*} (q : α → Bool) (a : α) (l : List α) (h : q a = true) :
    (a :: l).filter q = a :: l.filter q := by
  first
  | exact List.filter_cons_of_pos h
  | (rw [List.filter_cons, if_pos h]; done)
  | (simp [h]; done)

/-- `filter` on a cons whose head fails the test (core's `List.filter_cons_of_neg`, as GDepthFinite's). -/
private theorem dsscThm_filter_cons_neg_aux {α : Type*} (q : α → Bool) (a : α) (l : List α)
    (h' : ¬ q a = true) : (a :: l).filter q = l.filter q := by
  first
  | exact List.filter_cons_of_neg h'
  | (rw [List.filter_cons, if_neg h']; done)
  | (simp [h']; done)

/-- A member of the left part is a member of the append (as in DSSCConditions). -/
private theorem dsscThm_mem_append_left_aux {α : Type*} {a : α} (l₂ : List α) :
    ∀ l₁ : List α, a ∈ l₁ → a ∈ l₁ ++ l₂
  | [], h => by cases h
  | b :: l₁, h => by
    show a ∈ b :: (l₁ ++ l₂)
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (dsscThm_mem_append_left_aux l₂ l₁ h')

/-- A member of the right part is a member of the append (as in DSSCConditions). -/
private theorem dsscThm_mem_append_right_aux {α : Type*} {a : α} {l₂ : List α} (h : a ∈ l₂) :
    ∀ l₁ : List α, a ∈ l₁ ++ l₂
  | [] => by
    show a ∈ l₂
    exact h
  | b :: l₁ => by
    show a ∈ b :: (l₁ ++ l₂)
    exact List.Mem.tail _ (dsscThm_mem_append_right_aux h l₁)

/-- A member of a member of `ps` is a member of `ps.flatten` (core's `List.mem_flatten`, one way, as in
DSSCConditions). -/
private theorem dsscThm_mem_flatten_aux {α : Type*} {a : α} {q : List α} (ha : a ∈ q) :
    ∀ ps : List (List α), q ∈ ps → a ∈ ps.flatten
  | [], h => by cases h
  | p :: ps, h => by
    show a ∈ p ++ ps.flatten
    cases h with
    | head => exact dsscThm_mem_append_left_aux _ _ ha
    | tail _ h' => exact dsscThm_mem_append_right_aux (dsscThm_mem_flatten_aux ha ps h') p

/-- Two maps that agree on a list map it alike (core's `List.map_congr_left`, re-proved as ThmExact's). -/
private theorem dsscThm_map_congr_aux {α β : Type*} {f g : α → β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    have h1 : f a = g a := h a (List.Mem.head _)
    have h2 : l.map f = l.map g := dsscThm_map_congr_aux l (fun b hb => h b (List.Mem.tail _ hb))
    show f a :: l.map f = g a :: l.map g
    rw [h1, h2]

/-- Mapping twice is mapping the composite (the source's `List.comp_map`, re-proved as DSSCConditions'
`dsscCond_map_map_aux`). -/
private theorem dsscThm_map_map_aux {α β γ : Type*} (f : α → β) (g : β → γ) :
    ∀ l : List α, (l.map f).map g = l.map fun x => g (f x)
  | [] => rfl
  | a :: l => by
    show g (f a) :: (l.map f).map g = g (f a) :: l.map fun x => g (f x)
    rw [dsscThm_map_map_aux f g l]

/-! ### Elementary bounds -/

/-- An entry of a list of naturals is at most their sum (a partition's entry is at most the total). -/
theorem le_sum_map {α : Type*} (w : α → ℕ) : ∀ (l : List α) (a : α), a ∈ l → w a ≤ (l.map w).sum
  | [], _, h => by cases h
  | b :: l, a, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with e | h'
    · rw [e]
      omega
    · have := le_sum_map w l a h'
      omega

/-- A sum of `0`/`1` weights over a filtered list is at most the length of the list. -/
theorem sum_filter_le_length {α : Type*} (p : α → Bool) (w : α → ℕ) (hw : ∀ a, w a ≤ 1) :
    ∀ l : List α, ((l.filter p).map w).sum ≤ l.length
  | [] => by
    first
    | (simp; done)
    | exact Nat.le_refl 0
  | a :: l => by
    have ih := sum_filter_le_length p w hw l
    have ha := hw a
    by_cases h : p a = true
    · rw [dsscThm_filter_cons_pos_aux p a l h, List.map_cons, List.sum_cons, List.length_cons]
      omega
    · rw [dsscThm_filter_cons_neg_aux p a l h, List.length_cons]
      omega

/-- `N_{θ,ϑ} <= φn`: at most all the validation points. -/
theorem countA_le (pts : List X) (inBox : X → Bool) (lab : X → Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ ≤ pts.length := by
  unfold countA
  exact sum_filter_le_length inBox _ (fun x => by by_cases h : f ϑ (lab x) < f θ (lab x) <;> simp [h]) pts

/-! ### `s*` and `π*_D` -/

/-- A label of depth `D` lies at or below a leaf of a paving whose internal nodes have depth `< D`. -/
theorem below_leaf_of_depth {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    {v : Label} (hv : v.length = D) : ∃ l ∈ leavesOf S, AncOrSelf l v := by
  have hvS : v ∉ S := fun h => by
    have := hint v h
    omega
  obtain ⟨k, -, hk⟩ := exists_leafOf hS hvS
  exact ⟨truncate k v, (mem_leavesOf hS).2 hk, ancOrSelf_truncate k v⟩

/-- The leaves of a paving whose internal nodes have depth `< D` have depth at most `D`. -/
theorem leaf_length_le {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D)
    {l : Label} (hl : l ∈ leavesOf S) : l.length ≤ D := by
  rcases ((mem_leavesOf hS).1 hl).2 with h0 | hp
  · rw [h0]
    exact Nat.zero_le _
  · have h : (parent l).length < D := hint _ hp
    cases l with
    | nil => exact Nat.zero_le _
    | cons b v =>
      have h' : v.length < D := h
      show v.length + 1 ≤ D
      omega

/-- **`s*` and `π*_D`** (Thm-DSSC's last sentence; Lem-PathRefine's "such as `s*` or `π*_D`"). The truncated threshold
paving `s*_D` (`s*` under (G)) and the paving the merge walk returns (`π*_D`, Lem-MergeNoG) are ancestor-closed, and
each internal node has depth `< D` and holds more than `cap` points (MergeNoG's `lem_mergeNoG` (i)). -/
theorem sStar_piStar_setting {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label}
    (hSstar : S = internalSet cap c D ∨ ∃ (x0 : Label) (rest : List Label), (x0 :: rest).Pairwise IsStrictLeftOf ∧
      (∀ x ∈ x0 :: rest, 0 < mass c x) ∧ (∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) ∧
      S = internalOf (outFinset cap c x0 rest)) :
    AncClosed (· ∈ S) ∧ ∀ u ∈ S, InternalD D cap c u := by
  rcases hSstar with rfl | ⟨x0, rest, hsort, hposA, hcovA, rfl⟩
  · exact ⟨ancClosed_internalSet hc, fun u hu => (mem_internalSet_iff hc).1 hu⟩
  · exact ⟨ancClosed_internalOf _, (lem_mergeNoG (cap := cap) hc x0 rest hsort hposA hcovA).2.2.1⟩

/-- **`s*` and `π*_D` in PathRefine's model.** A paving whose internal nodes have depth `< D` and hold more than
`cap >= 0` points, with training labels of depth `>= D` one in each stored depth-`D` cell, is a `PtPaving`: every
internal node holds a training point, and no training label is an internal node. -/
theorem ptPaving_of_mass {D cap : ℕ} {c : CountMap} {S : Finset Label} (hS : AncClosed (· ∈ S))
    (hint : ∀ u ∈ S, InternalD D cap c u) {trn : Finset Label} (htrnD : ∀ y ∈ trn, D ≤ y.length)
    (htrn : ∀ l ∈ c.support, ∃ y ∈ trn, AncOrSelf l y) : PtPaving S trn := by
  refine ⟨hS, fun y hy hyS => ?_, fun u hu => ?_⟩
  · have h1 := (hint y hyS).2
    have h2 := htrnD y hy
    omega
  · have hcap : cap < mass c u := (hint u hu).1
    have hpos : 0 < mass c u := Nat.lt_of_le_of_lt (Nat.zero_le cap) hcap
    obtain ⟨l, hl, hul⟩ := exists_of_mass_pos hpos
    obtain ⟨y, hy, hly⟩ := htrn l hl
    exact ⟨y, hy, ancOrSelf_trans (ancOrSelf_of_truncate_eq hul) hly⟩

/-- **Thm-DSSC (iv), the entries.** Such a paving has at most `1 + D floor(n'/(cap+1))` leaves (ThresholdPaving's
`card_leafSet_le` argument: its internal nodes lie in `S_#` cut at `D`). -/
theorem card_leaves_le {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label} (hS : AncClosed (· ∈ S))
    (hint : ∀ u ∈ S, InternalD D cap c u) : (leavesOf S).card ≤ 1 + D * (total c / (cap + 1)) := by
  have h1 : S.card ≤ (internalSet cap c D).card :=
    Finset.card_le_card fun u hu => (mem_internalSet_iff hc).2 (hint u hu)
  have h2 := card_internalSet_le cap c D
  rw [card_leavesOf hS]
  omega

/-- "The leaf of `s*` containing it" exists for every depth-`D` label (the pushforward map of (iii) and (iv)). -/
theorem exists_toLeaf {S : Finset Label} (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) :
    ∃ toLeaf : Label → Label, ∀ v : Label, v.length = D → toLeaf v ∈ leavesOf S ∧ AncOrSelf (toLeaf v) v := by
  have h : ∀ v : Label, ∃ w : Label, v.length = D → w ∈ leavesOf S ∧ AncOrSelf w v := by
    intro v
    by_cases hv : v.length = D
    · obtain ⟨l, hl, hlv⟩ := below_leaf_of_depth hS hint hv
      exact ⟨l, fun _ => ⟨hl, hlv⟩⟩
    · exact ⟨v, fun h' => absurd h' hv⟩
  exact ⟨fun v => Classical.choose (h v), fun v hv => Classical.choose_spec (h v) hv⟩

/-- The scan's values: rows with pairwise distinct cells (sorted strictly left to right) are read by some `g`. -/
theorem exists_rowFun : ∀ F : List (Label × (ι → ℝ)), (F.map Prod.fst).Pairwise IsStrictLeftOf →
    ∃ g : ι → Label → ℝ, ∀ p ∈ F, ∀ k, g k p.1 = p.2 k
  | [], _ => ⟨fun _ _ => 0, fun p hp => by cases hp⟩
  | p :: F, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    obtain ⟨g, hg⟩ := exists_rowFun F h.2
    refine ⟨fun k u => if u = p.1 then p.2 k else g k u, fun q hq k => ?_⟩
    rcases List.mem_cons.1 hq with e | hq'
    · rw [e]
      show (if p.1 = p.1 then p.2 k else g k p.1) = p.2 k
      exact dsscThm_ite_pos_aux rfl
    · have h1 : IsStrictLeftOf p.1 q.1 := h.1 q.1 (List.mem_map.2 ⟨q, hq', rfl⟩)
      have hne : q.1 ≠ p.1 := fun e => leftRight_irrefl p.1 (by
        rw [e] at h1
        exact h1)
      show (if q.1 = p.1 then p.2 k else g k q.1) = q.2 k
      rw [dsscThm_ite_neg_aux hne]
      exact hg q hq' k

/-! ### Thm-DSSC (i) and (N) -/

/-- **Lem-Scan, every partition.** Under (S) for each partition and (R), the total is the sum of the partitions'
counts `yCount` (Scan's `scanCount_eq_yCount`, partition by partition). -/
theorem roundTotal_eq {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (g : ι → Label → ℝ)
    {recs : List (Label × ℕ)} (hR : ∀ r ∈ recs, ∀ u ∈ cs, ¬ IsAncestorOf r.1 u) {parts : List (List (Label × ℕ))}
    (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1))) (θ ϑ : ι) :
    roundTotal cs g θ ϑ parts = (parts.map (yCount cs g θ ϑ)).sum := by
  have hpt : ∀ p ∈ parts, scanCount cs g θ ϑ 0 p = yCount cs g θ ϑ p := by
    intro p hp
    have hRp : ∀ r ∈ p, ∀ u ∈ cs, ¬ IsAncestorOf r.1 u := by
      intro r hr u hu
      have hrf : r ∈ parts.flatten := by
        first
        | exact List.mem_flatten.2 ⟨p, hp, hr⟩
        | exact dsscThm_mem_flatten_aux hr parts hp
      exact hR r (hE.mem_iff.1 hrf) u hu
    exact scanCount_eq_yCount hcs g θ ϑ (hSrt p hp) hRp
  have hmap : (parts.map fun p => scanCount cs g θ ϑ 0 p) = parts.map (yCount cs g θ ϑ) := by
    first
    | exact List.map_congr_left hpt
    | exact dsscThm_map_congr_aux parts hpt
  first
  | (unfold roundTotal
     rw [hmap])
  | (show (parts.map fun p => scanCount cs g θ ϑ 0 p).sum = (parts.map (yCount cs g θ ϑ)).sum
     rw [hmap])

/-- **Thm-DSSC (i).** In one round, under (C), (S), (R) and (E), the total for every ordered pair is `N_{θ,ϑ}`, the
number of validation points in `A_{θ,ϑ}`, whatever the number of partitions and the spread of the records: the scan's
entries (Lem-Scan, `scanCount_eq_yCount`) add up to the count over all records (`dssc_partition_invariant`), which
under (C) and (R) counts each point of the root box once at its label (`count_points`), and a point's label lies in a
row with `f_θ > f_ϑ` exactly when it lies in `A_{θ,ϑ}` (`inSet_rows`, `thm_dssc_i`: the skipping and MinimiseLeaves
keep every Yatracos set). -/
theorem total_eq_count_A [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f)
    {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf)
    {keep : Label → Bool} (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x))
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    {parts : List (List (Label × ℕ))} (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1)))
    (θ ϑ : ι) :
    roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts = countA pts inBox lab f θ ϑ := by
  rw [roundTotal_eq hcs g hR hE hSrt θ ϑ,
    dssc_partition_invariant ((roundRows f C keep).map Prod.fst) g θ ϑ recs parts hE, count_points g θ ϑ hCC hR]
  unfold countA
  first
  | refine congrArg List.sum (List.map_congr_left fun x hx' => ?_)
  | refine congrArg List.sum (dsscThm_map_congr_aux _ fun x hx' => ?_)
  have hiff : InSet ((roundRows f C keep).map Prod.fst) g θ ϑ (lab x) ↔ f ϑ (lab x) < f θ (lab x) :=
    (inSet_rows hg θ ϑ (lab x)).trans (thm_dssc_i P H hf hC hch hkeep (hx x hx') θ ϑ).2.2
  by_cases h : f ϑ (lab x) < f θ (lab x)
  · first
    | (simp [h, hiff.2 h]; done)
    | rw [dsscThm_ite_pos_aux (hiff.2 h), dsscThm_ite_pos_aux h]
  · first
    | (simp [h, fun h' => h (hiff.1 h')]; done)
    | rw [dsscThm_ite_neg_aux (fun h' => h (hiff.1 h')), dsscThm_ite_neg_aux h]

/-- **Thm-DSSC (N).** When the total is `N_{θ,ϑ}`: every partition's entry is at most the total, the total is at most
`φn`, and with `φn < 2^63` every entry and the total are below `2^63` (the sum of nonnegative integers below `2^63`). -/
theorem total_le_phin {cs : List Label} {g : ι → Label → ℝ} {θ ϑ : ι} {parts : List (List (Label × ℕ))}
    {pts : List X} {inBox : X → Bool} {lab : X → Label} {f : ι → Label → ℝ}
    (htot : roundTotal cs g θ ϑ parts = countA pts inBox lab f θ ϑ) (hN : pts.length < 2 ^ 63) :
    (∀ p ∈ parts, scanCount cs g θ ϑ 0 p ≤ roundTotal cs g θ ϑ parts) ∧ roundTotal cs g θ ϑ parts ≤ pts.length ∧
      roundTotal cs g θ ϑ parts < 2 ^ 63 := by
  have h1 : roundTotal cs g θ ϑ parts ≤ pts.length := by
    rw [htot]
    exact countA_le pts inBox lab f θ ϑ
  exact ⟨fun p hp => le_sum_map (fun p => scanCount cs g θ ϑ 0 p) parts p hp, h1, Nat.lt_of_le_of_lt h1 hN⟩

/-! ### Thm-DSSC (ii) -/

/-- **Thm-DSSC (ii), one fixed computation.** Any function `fl` of the count matrix (the driver's floating-point
operations, the refinement fixed) gives on the totals what it gives on the counts over all records (Lem-Scan per
partition, then DSSC's `dssc_deviation_invariant`), whatever the partitioning. -/
theorem fl_total_eq {β : Type*} {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (g : ι → Label → ℝ)
    {recs : List (Label × ℕ)} (hR : ∀ r ∈ recs, ∀ u ∈ cs, ¬ IsAncestorOf r.1 u) {parts : List (List (Label × ℕ))}
    (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1))) (fl : (ι → ι → ℕ) → β) :
    fl (fun θ ϑ => roundTotal cs g θ ϑ parts) = fl (fun θ ϑ => yCount cs g θ ϑ recs) := by
  have h : (fun θ ϑ => roundTotal cs g θ ϑ parts) = fun θ ϑ => (parts.map (yCount cs g θ ϑ)).sum := by
    funext θ ϑ
    exact roundTotal_eq hcs g hR hE hSrt θ ϑ
  exact (congrArg fl h).trans (dssc_deviation_invariant cs g recs parts hE fl)

/-- `Δ_τ` depends on the rows only through the cell sums and on the counts only through their values. -/
theorem delta_congr {V : ℝ} {n : ℕ} {F F' : List (Label × (ι → ℝ))} {Ncnt Ncnt' : ι → ι → ℕ}
    (prs : List (ι × ι)) (τ : ι) (h : ∀ θ ϑ, rowsInt V θ ϑ τ F = rowsInt V θ ϑ τ F' ∧ Ncnt θ ϑ = Ncnt' θ ϑ) :
    deltaTau V n F Ncnt prs τ = deltaTau V n F' Ncnt' prs τ := by
  have hpt : ∀ pr ∈ prs, devTerm V n F Ncnt pr.1 pr.2 τ = devTerm V n F' Ncnt' pr.1 pr.2 τ := by
    intro pr _
    unfold devTerm
    rw [(h pr.1 pr.2).1, (h pr.1 pr.2).2]
  have hmap : (prs.map fun pr => devTerm V n F Ncnt pr.1 pr.2 τ) =
      prs.map fun pr => devTerm V n F' Ncnt' pr.1 pr.2 τ := by
    first
    | exact List.map_congr_left hpt
    | exact dsscThm_map_congr_aux prs hpt
  first
  | (unfold deltaTau
     rw [hmap])
  | (show List.foldr max 0 (prs.map fun pr => devTerm V n F Ncnt pr.1 pr.2 τ) =
         List.foldr max 0 (prs.map fun pr => devTerm V n F' Ncnt' pr.1 pr.2 τ)
     rw [hmap])

/-- **Thm-DSSC (ii), in exact arithmetic.** For any counts, `Δ_τ` is unchanged by MinimiseLeaves and by the skipping
(PathRefine's `thm_dssc_ii`: the cell sums are). -/
theorem delta_skip_minimise [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {C : List Label} {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc)) (n : ℕ) (prs : List (ι × ι))
    (τ : ι) (Ncnt : ι → ι → ℕ) :
    deltaTau V n (roundRows f C keep) Ncnt prs τ =
        deltaTau V n ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ ∧
      deltaTau V n ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ =
        deltaTau V n (C.map fun u => (u, fun k => f k u)) Ncnt prs τ :=
  ⟨delta_congr prs τ fun θ ϑ => ⟨(thm_dssc_ii H hf hch hkeep θ ϑ τ).2, rfl⟩,
    delta_congr prs τ fun θ ϑ => ⟨(thm_dssc_ii H hf hch hkeep θ ϑ τ).1, rfl⟩⟩

/-- **Thm-DSSC (ii).** Under (C), (S), (R), (E), the driver's `Δ_τ` (from the round's rows and the totals over `φn`)
is the score of `τ` over the Yatracos class of the states: the cell sums over all of `cl(N)` (nothing skipped or
merged, `thm_dssc_ii`) against `μ_{φn}(A_{θ,ϑ}) = N_{θ,ϑ}/φn`, the empirical measure of all validation points
(`total_eq_count_A`). -/
theorem delta_eq_score [DecidableEq (ι → ℝ)] {S trn N : Finset Label} {T : ι → Finset Label}
    (P : PtPaving S trn) (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f)
    {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf)
    {keep : Label → Bool} (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x))
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    {parts : List (List (Label × ℕ))} (hE : parts.flatten.Perm recs) (hSrt : ∀ p ∈ parts, Sorted (p.map (·.1)))
    (prs : List (ι × ι)) (τ : ι) :
    deltaTau V pts.length (roundRows f C keep)
        (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) prs τ =
      deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ :=
  delta_congr prs τ fun θ ϑ =>
    ⟨(thm_dssc_ii H hf hch hkeep θ ϑ τ).2.trans (thm_dssc_ii H hf hch hkeep θ ϑ τ).1,
      total_eq_count_A P H hf hC hch hkeep hg hcs hx hCC hR hE hSrt θ ϑ⟩

/-! ### Thm-DSSC (iv) -/

/-- `N_{θ,ϑ}` as the count over the depth-`D` records (one record `(lab x, 1)` per point of the root box). -/
theorem countA_eq (pts : List X) (inBox : X → Bool) (lab : X → Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ =
      (((pts.filter inBox).map fun x => (lab x, 1)).map fun r => if f ϑ r.1 < f θ r.1 then r.2 else 0).sum := by
  first
  | exact congrArg List.sum (List.comp_map (fun r : Label × ℕ => if f ϑ r.1 < f θ r.1 then r.2 else 0)
      (fun x => (lab x, 1)) (pts.filter inBox))
  | exact (congrArg List.sum (dsscThm_map_map_aux (fun x => ((lab x, 1) : Label × ℕ))
      (fun r : Label × ℕ => if f ϑ r.1 < f θ r.1 then r.2 else 0) (pts.filter inBox))).symm
  | (unfold countA
     rw [dsscThm_map_map_aux]
     all_goals rfl)

/-- PathRefine's `κ*` of the depth-`D` records is `kstar`. -/
theorem kappa_depth (pts : List X) (inBox : X → Bool) (lab : X → Label) (l : Label) :
    kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l := by
  first
  | exact (congrArg List.sum (List.comp_map (fun r : Label × ℕ => if AncOrSelf l r.1 then r.2 else 0)
      (fun x => (lab x, 1)) (pts.filter inBox))).symm
  | exact congrArg List.sum (dsscThm_map_map_aux (fun x => ((lab x, 1) : Label × ℕ))
      (fun r : Label × ℕ => if AncOrSelf l r.1 then r.2 else 0) (pts.filter inBox))
  | (unfold kappa kstar
     rw [dsscThm_map_map_aux]
     all_goals rfl)

/-- **Thm-DSSC (iv), `κ*` is the pushforward.** At every leaf `ℓ` of `S`, the count of the depth-`D` validation labels
in `ℓ`, and the count of their pushforward by "the leaf of `S` containing it", are both `κ*(ℓ)`, the number of
validation points in `ℓ`. -/
theorem kappa_pushforward {S : Finset Label} (hS : AncClosed (· ∈ S)) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (toLeaf : Label → Label)
    (htoLeaf : ∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x))
    {l : Label} (hl : l ∈ leavesOf S) :
    kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l ∧
      kappa ((pts.filter inBox).map fun x => (toLeaf (lab x), 1)) l = kstar pts inBox lab l := by
  refine ⟨kappa_depth pts inBox lab l, ?_⟩
  have hc : kappa ((pts.filter inBox).map fun x => (toLeaf (lab x), 1)) l =
      ((pts.filter inBox).map fun x => if AncOrSelf l (toLeaf (lab x)) then 1 else 0).sum := by
    first
    | exact (congrArg List.sum (List.comp_map (fun r : Label × ℕ => if AncOrSelf l r.1 then r.2 else 0)
        (fun x => (toLeaf (lab x), 1)) (pts.filter inBox))).symm
    | exact congrArg List.sum (dsscThm_map_map_aux (fun x => ((toLeaf (lab x), 1) : Label × ℕ))
        (fun r : Label × ℕ => if AncOrSelf l r.1 then r.2 else 0) (pts.filter inBox))
    | (unfold kappa
       rw [dsscThm_map_map_aux]
       all_goals rfl)
  rw [hc]
  unfold kstar
  first
  | refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  | refine congrArg List.sum (dsscThm_map_congr_aux _ fun x hx => ?_)
  have hiff : AncOrSelf l (toLeaf (lab x)) ↔ AncOrSelf l (lab x) := by
    constructor
    · intro h
      exact ancOrSelf_trans h (htoLeaf x hx).2
    · intro h
      have e : l = toLeaf (lab x) := leafOf_unique hS ((mem_leavesOf hS).1 hl)
        ((mem_leavesOf hS).1 (htoLeaf x hx).1) h.2 (htoLeaf x hx).2.2
      rw [e]
      exact ancOrSelf_refl _
  by_cases h : AncOrSelf l (lab x)
  · first
    | (simp [h, hiff.2 h]; done)
    | rw [dsscThm_ite_pos_aux (hiff.2 h), dsscThm_ite_pos_aux h]
  · first
    | (simp [h, fun h' => h (hiff.1 h')]; done)
    | rw [dsscThm_ite_neg_aux (fun h' => h (hiff.1 h')), dsscThm_ite_neg_aux h]

/-- **Thm-DSSC (iv), the counts from the leaf counts.** `N_{θ,ϑ} = Σ {κ*(ℓ) : ℓ ∈ L(S), f_θ(ℓ) > f_ϑ(ℓ)}`
(PathRefine's `thm_dssc_iv` on the depth-`D` records). -/
theorem countA_eq_sum_kstar {S trn N : Finset Label} {T : ι → Finset Label} (hS : AncClosed (· ∈ S))
    (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist trn V T f) {pts : List X} {inBox : X → Bool}
    {lab : X → Label} (hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x)) (θ ϑ : ι) :
    countA pts inBox lab f θ ϑ = ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kstar pts inBox lab l else 0 := by
  have hrec : ∀ r ∈ (pts.filter inBox).map (fun x => (lab x, 1)), ∃ l ∈ leavesOf S, AncOrSelf l r.1 := by
    intro r hr
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hr
    exact hx x hx'
  rw [countA_eq, (thm_dssc_iv hS H hf hrec θ ϑ).1]
  exact Finset.sum_congr rfl fun l _ => by simp only [kappa_depth pts inBox lab l]

/-! ### Points of `R^d`: the book's cells -/

section Points

variable {d : ℕ} [NeZero d] {xlo w0 : Fin d → ℝ}

/-- **(C)'s "lies in `x_v`".** For a point of the closed root box (positive widths) labelled at depth `D` by Locate's
`locate`, `v` is at or above the label exactly when `|v| <= D` and the point lies in the book's cell of `v`. -/
theorem points_in_cell (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) (D : ℕ) (v : Label) :
    AncOrSelf v (locate xlo w0 x D) ↔ v.length ≤ D ∧ x ∈ bookCell xlo w0 v := by
  have hlen : (locate xlo w0 x D).length = D := length_locate x D
  constructor
  · intro h
    have hvD : v.length ≤ D := by
      have h1 := h.1
      rw [hlen] at h1
      exact h1
    refine ⟨hvD, (locate_eq_iff hw hx v).1 ?_⟩
    rw [← truncate_locate (xlo := xlo) (w0 := w0) x hvD]
    exact h.2
  · rintro ⟨hvD, hv⟩
    refine ⟨?_, ?_⟩
    · rw [hlen]
      exact hvD
    · rw [truncate_locate (xlo := xlo) (w0 := w0) x hvD]
      exact (locate_eq_iff hw hx v).2 hv

/-- **"The leaf of `s*` containing it".** A point of the closed root box lies in the book's cell of exactly one leaf
of a paving whose internal nodes have depth `< D` (`s*` or `π*_D`), the leaf at or above its depth-`D` label. -/
theorem point_leaf (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ closedBox xlo w0 []) {S : Finset Label}
    (hS : AncClosed (· ∈ S)) {D : ℕ} (hint : ∀ u ∈ S, u.length < D) :
    ∃ l ∈ leavesOf S, AncOrSelf l (locate xlo w0 x D) ∧ x ∈ bookCell xlo w0 l ∧
      ∀ l' ∈ leavesOf S, x ∈ bookCell xlo w0 l' → l' = l := by
  obtain ⟨l, hl, hll⟩ := below_leaf_of_depth hS hint (length_locate (xlo := xlo) (w0 := w0) x D)
  refine ⟨l, hl, hll, ((points_in_cell hw hx D l).1 hll).2, fun l' hl' hxl' => ?_⟩
  have h' := (points_in_cell hw hx D l').2 ⟨leaf_length_le hS hint hl', hxl'⟩
  exact leafOf_unique hS ((mem_leavesOf hS).1 hl') ((mem_leavesOf hS).1 hl) h'.2 hll.2

end Points

/-! ### Thm-DSSC, as written -/

/-- **Thm-DSSC, as written** (Exactness of the distributed Yatracos-set count), for `s*` and for `π*_D` (`hSstar`).
In one round (the states `T` refined by `S`, histograms `f`, `C` listing `cl(N)`, the chain `θ_c ⊆ T k ⊆ θ_f`, the skip
`keep`, the rows after MinimiseLeaves with sorted cells `c_1 ≺ ... ≺ c_M` read by the scan as `g`), with the validation
points `pts` at their depth-`D` labels, assume (C) (`hCC`), (R) (`hR`) and (N) (`hN`, `φn = pts.length`); (S) and
(E) are the hypotheses on each partitioning `parts`. Then:
- (i) for every partitioning with (S) and (E), the total for each ordered pair is `N_{θ,ϑ}`, the number of validation
  points in `A_{θ,ϑ}` (so it does not depend on `q` or on the spread); every entry and the total are at most `φn` and
  below `2^63` (`total_eq_count_A`, `total_le_phin`);
- (ii) the driver's `Δ_τ` is the score of `τ` over the Yatracos class with `μ_{φn}` (`delta_eq_score`); in exact
  arithmetic it is unchanged by MinimiseLeaves and by the skipping (`delta_skip_minimise`); any fixed computation from
  the counts (floating point, the winner) gives the same result for every partitioning, one partition included
  (`fl_total_eq`);
- (iii) a record label at or below a leaf of `S` meets (R) for every family of states `S` refines, with or without
  skipping and MinimiseLeaves (`thm_dssc_iii_R`); one sort puts a partition whose distinct labels form an antichain in
  (S) (`sortRecs_sorted`); the depth-`D` labels and their pushforward to the leaves meet (C), lie at or below the
  leaves, and after one sort per partition meet (S) for every round (`thm_dssc_iii`); in the first round (`s*` and the
  root among the states, a nonempty training sample) `C = L(S)` and a skipped cell forces `S` to be the root paving
  (`thm_dssc_iii_first`); and the scan returns a record at the leaf of `S` above it (`scan_finds_leaf`);
- (iv) `N_{θ,ϑ} = Σ {κ*(ℓ) : ℓ ∈ L(S), f_θ(ℓ) > f_ϑ(ℓ)}` for every round (`thm_dssc_iv`, `countA_eq_sum_kstar`);
  `κ*` is the pushforward of the depth-`D` labels by the leaf map (`kappa_pushforward`), partition-invariant
  (`kappa_perm`), with at most `|L(S)| <= 1 + D floor(n'/(cap+1))` entries (`card_leaves_le`). -/
theorem thm_dssc_book [DecidableEq (ι → ℝ)] {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {S : Finset Label}
    (hSstar : S = internalSet cap c D ∨ ∃ (x0 : Label) (rest : List Label), (x0 :: rest).Pairwise IsStrictLeftOf ∧
      (∀ x ∈ x0 :: rest, 0 < mass c x) ∧ (∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) ∧
      S = internalOf (outFinset cap c x0 rest))
    {trn : Finset Label} (htrnD : ∀ y ∈ trn, D ≤ y.length) (htrn : ∀ l ∈ c.support, ∃ y ∈ trn, AncOrSelf l y)
    {N : Finset Label} {T : ι → Finset Label} (H : States S trn N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist trn V T f) {C : List Label} (hC : ∀ u, u ∈ C ↔ InCl N u) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ u ∈ C, keep u = false → u ∈ leavesOf (T jf) ∧ u ∈ leavesOf (T jc))
    {g : ι → Label → ℝ} (hg : ∀ p ∈ roundRows f C keep, ∀ k, g k p.1 = p.2 k)
    (hcs : ((roundRows f C keep).map Prod.fst).Pairwise IsStrictLeftOf)
    {pts : List X} {inBox : X → Bool} {lab : X → Label} (hlab : ∀ x ∈ pts.filter inBox, (lab x).length = D)
    {recs : List (Label × ℕ)} (hCC : CondC pts inBox lab recs)
    (hR : ∀ r ∈ recs, ∀ u ∈ (roundRows f C keep).map Prod.fst, ¬ IsAncestorOf r.1 u)
    (hN : pts.length < 2 ^ 63) :
    -- (i)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ θ ϑ : ι, roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts = countA pts inBox lab f θ ϑ ∧
        (∀ p ∈ parts, scanCount ((roundRows f C keep).map Prod.fst) g θ ϑ 0 p ≤
          roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) ∧
        roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts ≤ pts.length ∧
        roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts < 2 ^ 63) ∧
    -- (ii)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ (prs : List (ι × ι)) (τ : ι),
        deltaTau V pts.length (roundRows f C keep)
            (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) prs τ =
          deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) (fun θ ϑ => countA pts inBox lab f θ ϑ) prs τ) ∧
    (∀ (prs : List (ι × ι)) (τ : ι) (Ncnt : ι → ι → ℕ),
      deltaTau V pts.length (roundRows f C keep) Ncnt prs τ =
          deltaTau V pts.length ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ ∧
        deltaTau V pts.length ((C.filter keep).map fun u => (u, fun k => f k u)) Ncnt prs τ =
          deltaTau V pts.length (C.map fun u => (u, fun k => f k u)) Ncnt prs τ) ∧
    (∀ parts parts' : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      parts'.flatten.Perm recs → (∀ p ∈ parts', Sorted (p.map (·.1))) → ∀ (β : Type) (fl : (ι → ι → ℕ) → β),
        fl (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts) =
          fl (fun θ ϑ => roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts')) ∧
    -- (iii)
    (∀ v : Label, (∃ l ∈ leavesOf S, AncOrSelf l v) →
      ∀ (κ : Type) (T' : κ → Finset Label) (N' : Finset Label), States S trn N' T' →
        ∀ C' : List Label, (∀ u ∈ C', InCl N' u) →
          ∀ (keep' : Label → Bool) (A : Type) [DecidableEq A] (val : Label → A),
            (∀ i, ∀ u ∈ leavesOf (T' i), ¬ IsAncestorOf v u) ∧ (∀ u ∈ C'.filter keep', ¬ IsAncestorOf v u) ∧
              ∀ p ∈ minimiseStack ((C'.filter keep').map fun u => (u, val u)), ¬ IsAncestorOf v p.1) ∧
    (∀ p : List (Label × ℕ), (∀ r ∈ p, r.1.length ≤ D) → (∀ a ∈ p, ∀ b ∈ p, AncOrSelf a.1 b.1 → a.1 = b.1) →
      (sortRecs D p).Perm p ∧ Sorted ((sortRecs D p).map (·.1))) ∧
    (∀ toLeaf : Label → Label,
      (∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x)) →
      ∀ recs' : List (Label × ℕ), (recs' = (pts.filter inBox).map (fun x => (lab x, 1)) ∨
          recs' = (pts.filter inBox).map (fun x => (toLeaf (lab x), 1))) →
        ∀ (R : Type) (rparts : R → List (List (Label × ℕ))), (∀ Θ, (rparts Θ).flatten.Perm recs') →
          CondC pts inBox lab recs' ∧ (∀ r ∈ recs', ∃ l ∈ leavesOf S, AncOrSelf l r.1) ∧
            (∀ Θ, ((rparts Θ).map (sortRecs D)).flatten.Perm recs') ∧
            ∀ Θ, ∀ p ∈ (rparts Θ).map (sortRecs D), Sorted (p.map (·.1))) ∧
    (trn.Nonempty → (∃ i, T i = S) → (∃ j, T j = ∅) →
      (∀ u, u ∈ C ↔ u ∈ leavesOf S) ∧ ∀ u ∈ leavesOf S, u ∈ leavesOf (∅ : Finset Label) → u = [] ∧ S = ∅) ∧
    (∀ cs' : List Label, cs'.Pairwise IsStrictLeftOf → (∀ u, u ∈ cs' ↔ u ∈ leavesOf S) →
      ∀ v l : Label, l ∈ leavesOf S → AncOrSelf l v → ∃ h : before cs' v < cs'.length, cs'[before cs' v]'h = l) ∧
    -- (iv)
    (∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ θ ϑ : ι, roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts =
        ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kstar pts inBox lab l else 0) ∧
    (∀ toLeaf : Label → Label,
      (∀ x ∈ pts.filter inBox, toLeaf (lab x) ∈ leavesOf S ∧ AncOrSelf (toLeaf (lab x)) (lab x)) →
      (∀ l ∈ leavesOf S, kappa ((pts.filter inBox).map fun x => (lab x, 1)) l = kstar pts inBox lab l ∧
        kappa ((pts.filter inBox).map fun x => (toLeaf (lab x), 1)) l = kstar pts inBox lab l) ∧
      ∀ r ∈ (pts.filter inBox).map (fun x => (toLeaf (lab x), 1)), r.1 ∈ leavesOf S) ∧
    (∀ (parts' : List (List (Label × ℕ))) (recs' : List (Label × ℕ)), parts'.flatten.Perm recs' →
      ∀ l, kappa parts'.flatten l = kappa recs' l) ∧
    (leavesOf S).card ≤ 1 + D * (total c / (cap + 1)) := by
  obtain ⟨hS, hint⟩ := sStar_piStar_setting hc hSstar
  have P : PtPaving S trn := ptPaving_of_mass hS hint htrnD htrn
  have hint' : ∀ u ∈ S, u.length < D := fun u hu => (hint u hu).2
  have hx : ∀ x ∈ pts.filter inBox, ∃ l ∈ leavesOf S, AncOrSelf l (lab x) :=
    fun x hx' => below_leaf_of_depth hS hint' (hlab x hx')
  have htot : ∀ parts : List (List (Label × ℕ)), parts.flatten.Perm recs → (∀ p ∈ parts, Sorted (p.map (·.1))) →
      ∀ θ ϑ : ι, roundTotal ((roundRows f C keep).map Prod.fst) g θ ϑ parts = countA pts inBox lab f θ ϑ :=
    fun parts hE hSrt θ ϑ => total_eq_count_A P H hf hC hch hkeep hg hcs hx hCC hR hE hSrt θ ϑ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (i)
  · intro parts hE hSrt θ ϑ
    have h := htot parts hE hSrt θ ϑ
    exact ⟨h, total_le_phin h hN⟩
  -- (ii)
  · intro parts hE hSrt prs τ
    exact delta_eq_score P H hf hC hch hkeep hg hcs hx hCC hR hE hSrt prs τ
  · intro prs τ Ncnt
    exact delta_skip_minimise H hf hch hkeep pts.length prs τ Ncnt
  · intro parts parts' hE hSrt hE' hSrt' β fl
    exact (fl_total_eq hcs g hR hE hSrt fl).trans (fl_total_eq hcs g hR hE' hSrt' fl).symm
  -- (iii)
  · intro v hv κ T' N' H' C' hC' keep' A _ val
    exact thm_dssc_iii_R hS H' hC' keep' val hv
  · intro p hD hA
    exact ⟨sortRecs_perm D p, sortRecs_sorted D p hD hA⟩
  · intro toLeaf htoLeaf recs' hrecs' R rparts hperm
    exact thm_dssc_iii hS hlab toLeaf htoLeaf hrecs' rparts hperm
  · intro hne hs hroot
    obtain ⟨h1, h2⟩ := thm_dssc_iii_first P H hne hs hroot
    exact ⟨fun u => (hC u).trans (h1 u), h2⟩
  · intro cs' hcs' hmem v l hl hlv
    exact scan_finds_leaf hcs' ((hmem l).2 hl) hlv
  -- (iv)
  · intro parts hE hSrt θ ϑ
    rw [htot parts hE hSrt θ ϑ]
    exact countA_eq_sum_kstar hS H hf hx θ ϑ
  · intro toLeaf htoLeaf
    refine ⟨fun l hl => kappa_pushforward hS toLeaf htoLeaf hl, fun r hr => ?_⟩
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hr
    exact (htoLeaf x hx').1
  · intro parts' recs' hE' l
    exact kappa_perm hE' l
  · exact card_leaves_le hc hS hint

end ProveDog.DecisionTheory.L1MDE.DSSCTheorem

#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.le_sum_map
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.sum_filter_le_length
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.countA_le
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.below_leaf_of_depth
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.leaf_length_le
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.sStar_piStar_setting
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.ptPaving_of_mass
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.card_leaves_le
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.exists_toLeaf
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.exists_rowFun
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.roundTotal_eq
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.total_eq_count_A
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.total_le_phin
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.fl_total_eq
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.delta_congr
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.delta_skip_minimise
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.delta_eq_score
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.countA_eq
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.kappa_depth
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.kappa_pushforward
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.countA_eq_sum_kstar
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.points_in_cell
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.point_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.DSSCTheorem.thm_dssc_book
