/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lem-PathRefine, Thm-DSSC (iii)-(iv) and Prop-OpCost (vii) on Scan: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine (beside DSSC and Scan; the three layers: definitions,
statements, proofs). This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only Defs layers (its own, and those of Scan, DSSC,
Canonical, SparseUnion, ThresholdPaving and Labels) and Mathlib, never a proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. Its Mathlib imports are the proof module's, less the tactic files,
so that each statement elaborates with the same instances on both sides.

Split from ProveDog's v4.32 development module `L1MDE.PathRefine`, after the proofs. The names move from the
namespace `ProveDog.L1MDE.PathRefine` to `ProveDog.DecisionTheory.L1MDE.PathRefine`, and the namespaces opened from
the v4.32 development's `L1MDE.Labels`,
`L1MDE.ThresholdPaving`, `L1MDE.SparseUnion`, `L1MDE.DSSC` and `L1MDE.Canonical` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.RegularPaving.SparseUnion`, `ProveDog.DecisionTheory.L1MDE.DSSC`
and `ProveDog.RegularPaving.Canonical`; the statements are otherwise unchanged. Scan's `advance` and `before` are
written `Scan.advance` and `Scan.before`, as in the source, and resolve through the sibling namespace
`ProveDog.DecisionTheory.L1MDE.Scan`. No statement names a declaration of Union or of the v4.32 development's
`L1MDE.MergeWalk`, so this layer neither imports nor opens them (the proof layer opens Union for its proofs).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.PathRefine

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving ProveDog.RegularPaving.SparseUnion
  ProveDog.DecisionTheory.L1MDE.DSSC ProveDog.RegularPaving.Canonical

variable {ι A : Type*}

variable {S pts N : Finset Label} {T : ι → Finset Label}

/-! ### Lem-PathRefine (i) -/

/-- A cell no leaf of `S` strictly contains is a node of `S`, internal or a leaf: a union of leaves of `S`. -/
theorem onLeaves_node (hS : AncClosed (· ∈ S)) {c : Label} (h : OnLeaves S c) : c ∈ S ∨ c ∈ leavesOf S := by
  sorry

/-- Merging keeps Lem-PathRefine (i): a cell containing a cell that no leaf of `S` strictly contains is again one. -/
theorem onLeaves_up {m c : Label} (hc : OnLeaves S c) (hmc : AncOrSelf m c) : OnLeaves S m := by
  sorry

/-- **Lem-PathRefine (i), leaves.** A leaf of a paving `R` with `I(R) ⊆ I(s)` lies in no leaf of `s` strictly. -/
theorem onLeaves_leaf (hS : AncClosed (· ∈ S)) {R : Finset Label} (hR : AncClosed (· ∈ R)) (hRS : R ⊆ S)
    {c : Label} (hc : c ∈ leavesOf R) : OnLeaves S c := by
  sorry

/-- For an ancestor-closed `S` and states `T` that `S` refines, with `N` the leaves of the `T i` that hold a point of
`pts` (`States S pts N T`), no leaf of `S` lies strictly above an `n ∈ N` (`OnLeaves S n`). -/
theorem onLeaves_N (hS : AncClosed (· ∈ S)) (H : States S pts N T) {n : Label} (hn : n ∈ N) : OnLeaves S n := by
  sorry

/-- **Lem-PathRefine (i), cells.** If no leaf of `S` strictly contains an element of `N`, none strictly contains a cell
of `cl(N)`. -/
theorem onLeaves_cl (hN : ∀ n ∈ N, OnLeaves S n) {c : Label} (hc : InCl N c) : OnLeaves S c := by
  sorry

/-- **Lem-PathRefine (i).** Let `s` refine every state (`I(T i) ⊆ I(s)`) and `N` be the union of the states' stored
leaves. Every leaf of every state, and every cell of the common refinement `cl(N)`, is a union of leaves of `s`: no leaf
of `s` strictly contains it, and it is a node of `s`. -/
theorem lem_pathRefine_i (hS : AncClosed (· ∈ S)) (H : States S pts N T) :
    (∀ i, ∀ c ∈ leavesOf (T i), OnLeaves S c ∧ (c ∈ S ∨ c ∈ leavesOf S)) ∧
      ∀ c, InCl N c → OnLeaves S c ∧ (c ∈ S ∨ c ∈ leavesOf S) := by
  sorry

/-! ### Lem-PathRefine (ii) -/

/-- An internal node holding a point lies strictly above a leaf holding that point (the points lie below the leaves). -/
theorem exists_stored_below {R : Finset Label} (hR : AncClosed (· ∈ R)) (hout : ∀ x ∈ pts, x ∉ R) {u : Label}
    (hu : u ∈ R) (hh : Holds pts u) : ∃ l ∈ leavesOf R, Holds pts l ∧ Below u l := by
  sorry

/-- A cell of `cl(N)` is internal in no state: an internal node of a state holds a point, so a stored leaf of the state,
an element of `N`, lies strictly below it. -/
theorem cl_not_mem (P : PtPaving S pts) (H : States S pts N T) {c : Label} (hc : InCl N c) (k : ι) : c ∉ T k := by
  sorry

/-- **Lem-PathRefine (ii).** If the states include `s` and the root paving (and the sample is nonempty), then
`cl(N) = L(s)`: all leaves of `s`, holding points or not. -/
theorem lem_pathRefine_ii (P : PtPaving S pts) (H : States S pts N T) (hne : pts.Nonempty) (hs : ∃ i, T i = S)
    (hroot : ∃ j, T j = ∅) (c : Label) : InCl N c ↔ c ∈ leavesOf S := by
  sorry

/-! ### Lem-PathRefine (iii) -/

/-- **Lem-PathRefine (iii).** A function constant on every leaf of a paving `R` with `I(R) ⊆ I(s)` (`g u = g l` at
every node `u` at or below the leaf `l`, as a histogram is) is constant on every leaf of `s`. -/
theorem lem_pathRefine_iii (hS : AncClosed (· ∈ S)) {R : Finset Label} (hR : AncClosed (· ∈ R)) (hRS : R ⊆ S)
    {β : Type*} {g : Label → β} (hg : ∀ l ∈ leavesOf R, ∀ u, AncOrSelf l u → g u = g l) :
    ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g u = g l := by
  sorry

/-- **Lem-PathRefine (iii), the densities.** Every state is constant on every leaf of `s`; so every Yatracos set
`{f_θ > f_ϑ}` of the states is a union of leaves of `s`. -/
theorem hist_const (hS : AncClosed (· ∈ S)) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) (k : ι) : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → f k u = f k l := by
  sorry

/-! ### MinimiseLeaves merges only sibling cells -/

/-- One push of the stack pass with its while loop keeps a property `Q` of cells that passes to ancestors, and keeps the
sum of a weight `w` that adds over every merge of two sibling entries with `Q`. -/
theorem reduce_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) :
    ∀ (St : List (Label × A)) (q : Label × A), Q q.1 → (∀ p ∈ St, Q p.1) →
      (∀ p ∈ stackReduce q St, Q p.1) ∧ ((stackReduce q St).map w).sum = w q + (St.map w).sum := by
  sorry

/-- If `Q` passes to ancestors, `w` adds over every merge of two sibling entries with `Q`, and every entry of `St` and
`xs` has `Q`, then so does every entry of `stackPass St xs`, and its `w`-sum is that of `St` plus that of `xs`. -/
theorem pass_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) :
    ∀ (St xs : List (Label × A)), (∀ p ∈ St, Q p.1) → (∀ r ∈ xs, Q r.1) →
      (∀ p ∈ stackPass St xs, Q p.1) ∧ ((stackPass St xs).map w).sum = (St.map w).sum + (xs.map w).sum := by
  sorry

/-- **MinimiseLeaves on a sorted leaf list** keeps `Q` and the sum of `w` (Canonical's `minimiseStack`). -/
theorem minimise_sum [DecidableEq A] {M : Type*} [AddCommMonoid M] {Q : Label → Prop}
    (hQ : ∀ m c, Q c → AncOrSelf m c → Q m) (w : Label × A → M)
    (hw : ∀ p q, SibEq p q → Q p.1 → Q q.1 → w (parent q.1, q.2) = w p + w q) (L : List (Label × A))
    (hL : ∀ r ∈ L, Q r.1) : (∀ p ∈ minimiseStack L, Q p.1) ∧ ((minimiseStack L).map w).sum = (L.map w).sum := by
  sorry

/-- **Lem-PathRefine (iii), merging and dropping keep (i).** If no leaf of `s` strictly contains a cell of `C`, none
strictly contains a kept cell, nor an entry MinimiseLeaves returns on the kept cells (with any values). -/
theorem lem_pathRefine_iii_keep [DecidableEq A] {C : List Label} (hC : ∀ c ∈ C, OnLeaves S c) (keep : Label → Bool)
    (val : Label → A) :
    (∀ c ∈ C.filter keep, OnLeaves S c) ∧
      ∀ p ∈ minimiseStack ((C.filter keep).map fun c => (c, val c)), OnLeaves S p.1 := by
  sorry

/-! ### Thm-DSSC (i): the round's cells give the Yatracos sets -/

/-- A cell that is a leaf of the finest state and of the coarsest is a leaf of every state between them. -/
theorem leaf_between {Rc R Rf : Finset Label} (hc : AncClosed (· ∈ Rc)) (h : AncClosed (· ∈ R))
    (hf : AncClosed (· ∈ Rf)) (hcR : Rc ⊆ R) (hRf : R ⊆ Rf) {c : Label} (hcf : c ∈ leavesOf Rf)
    (hcc : c ∈ leavesOf Rc) : c ∈ leavesOf R := by
  sorry

/-- **Thm-DSSC (i)-(ii), the skipping.** A cell that is a leaf of `θ_f` and of `θ_c` is a leaf of every state between
them, where each state has the value of one count and one volume: all states agree on it. -/
theorem skip_flat (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {c : Label} (hcf : c ∈ leavesOf (T jf)) (hcc : c ∈ leavesOf (T jc))
    (θ ϑ : ι) : f θ c = f ϑ c := by
  sorry

/-- A leaf holding no point has histogram value `0`. -/
theorem histVal_eq_zero {V : ℝ} {l : Label} (h : ¬ Holds pts l) : histVal pts V l = 0 := by
  sorry

/-- **Thm-DSSC (i), the common refinement.** At a validation point `x` (below a leaf of `s`), `f_θ > f_ϑ` exactly
when `x` lies in a cell of `cl(N)` with `f_θ > f_ϑ` there: outside the stored leaves every state is `0`, the cells
cover the stored leaves, and no cell is internal in a state, so each state is constant on each cell. -/
theorem yatracos_cl (P : PtPaving S pts) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f)
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    f ϑ x < f θ x ↔ ∃ c, InCl N c ∧ AncOrSelf c x ∧ f ϑ c < f θ c := by
  sorry

/-- Dropping cells on which `f_θ > f_ϑ` fails changes no membership. -/
theorem inSet_filter {C : List Label} {keep : Label → Bool} {f : ι → Label → ℝ} {θ ϑ : ι}
    (hdrop : ∀ c ∈ C, keep c = false → ¬ f ϑ c < f θ c) (x : Label) :
    InSet (C.filter keep) f θ ϑ x ↔ InSet C f θ ϑ x := by
  sorry

/-- The rows of cells, read with their vectors, give DSSC's `InSet`. -/
theorem inRows_map (L : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (x : Label) :
    InRows (L.map fun c => (c, fun k => f k c)) θ ϑ x ↔ InSet L f θ ϑ x := by
  sorry

/-- The scan over rows `F` (Scan's `InSet` on their cells, with any `g` agreeing with their vectors) reads `InRows`. -/
theorem inSet_rows {F : List (Label × (ι → ℝ))} {g : ι → Label → ℝ} (hg : ∀ p ∈ F, ∀ k, g k p.1 = p.2 k)
    (θ ϑ : ι) (x : Label) : InSet (F.map Prod.fst) g θ ϑ x ↔ InRows F θ ϑ x := by
  sorry

/-- **Thm-DSSC (i), the records.** Under (R) for the record `v` (it strictly contains no cell), every point `x` it
represents (`x` at or below `v`) lies in a cell with `f_θ > f_ϑ` exactly when `v` does. -/
theorem inSet_record {cs : List Label} (f : ι → Label → ℝ) (θ ϑ : ι) {v x : Label}
    (hR : ∀ c ∈ cs, ¬ IsAncestorOf v c) (hvx : AncOrSelf v x) : InSet cs f θ ϑ x ↔ InSet cs f θ ϑ v := by
  sorry

/-- An indicator adds over a disjoint union of two events. -/
theorem ind_add {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h1 : P ↔ Q ∨ R) (h2 : ¬ (Q ∧ R)) :
    (if P then 1 else 0 : ℕ) = (if Q then 1 else 0) + (if R then 1 else 0) := by
  sorry

/-- Some element satisfies `P` exactly when its `0`/`1` indicator sums to a nonzero count. -/
theorem exists_iff_sum_ne {α : Type*} (P : α → Prop) (w : α → ℕ) (hw : ∀ a, (P a → w a = 1) ∧ (¬ P a → w a = 0)) :
    ∀ F : List α, (∃ a ∈ F, P a) ↔ (F.map w).sum ≠ 0 := by
  sorry

/-- **Thm-DSSC (i), MinimiseLeaves.** On rows whose cells lie in no leaf of `s` strictly, MinimiseLeaves keeps every
Yatracos set at every validation point: it merges only two sibling rows with equal vectors. -/
theorem inRows_minimise [DecidableEq (ι → ℝ)] {L : List (Label × (ι → ℝ))} (hL : ∀ r ∈ L, OnLeaves S r.1)
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    InRows (minimiseStack L) θ ϑ x ↔ InRows L θ ϑ x := by
  sorry

/-- **Thm-DSSC (i), skipping and MinimiseLeaves.** In one round (`C` lists `cl(N)`; the states lie between `θ_c` and
`θ_f`; `keep` drops only cells that are leaves of both), a validation point lies in `A_{θ,ϑ}` exactly when it lies in a
cell with `f_θ > f_ϑ` of `cl(N)`, of the kept cells, and of the rows after MinimiseLeaves: the three steps of the round
keep every Yatracos set. -/
theorem thm_dssc_i [DecidableEq (ι → ℝ)] (P : PtPaving S pts) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) {C : List Label} (hC : ∀ c, c ∈ C ↔ InCl N c) {jf jc : ι}
    (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ c ∈ C, keep c = false → c ∈ leavesOf (T jf) ∧ c ∈ leavesOf (T jc))
    {x : Label} (hx : ∃ l ∈ leavesOf S, AncOrSelf l x) (θ ϑ : ι) :
    (InSet C f θ ϑ x ↔ f ϑ x < f θ x) ∧ (InSet (C.filter keep) f θ ϑ x ↔ f ϑ x < f θ x) ∧
      (InRows (minimiseStack ((C.filter keep).map fun c => (c, fun k => f k c))) θ ϑ x ↔ f ϑ x < f θ x) := by
  sorry

/-! ### Thm-DSSC (ii), in exact arithmetic -/

/-- Dropping cells of weight `0` keeps a sum over the cells. -/
theorem sum_filter_of_zero {M : Type*} [AddCommMonoid M] (keep : Label → Bool) (w : Label → M) :
    ∀ C : List Label, (∀ c ∈ C, keep c = false → w c = 0) → ((C.filter keep).map w).sum = (C.map w).sum := by
  sorry

/-- The two children of a cell halve its volume. -/
theorem cellVol_split (V : ℝ) (u : Label) : cellVol V (false :: u) + cellVol V (true :: u) = cellVol V u := by
  sorry

/-- The integral's term adds over a merge of two sibling rows with equal vectors. -/
theorem rowW_add (V : ℝ) (θ ϑ τ : ι) (p q : Label × (ι → ℝ)) (hpq : SibEq p q) :
    rowW V θ ϑ τ (parent q.1, q.2) = rowW V θ ϑ τ p + rowW V θ ϑ τ q := by
  sorry

/-- **Thm-DSSC (ii), in exact arithmetic.** `∫_{A_{θ,ϑ}} f_τ = Σ vol(c) f_τ(c)` over the rows with `f_θ > f_ϑ` is
unchanged by the skipping and by MinimiseLeaves. With the counts (`thm_dssc_i`) the score `Δ_τ`, a function of these
integrals and counts, is unchanged. -/
theorem thm_dssc_ii [DecidableEq (ι → ℝ)] (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ} (hf : Hist pts V T f)
    {C : List Label} {jf jc : ι} (hch : ∀ k, T jc ⊆ T k ∧ T k ⊆ T jf) {keep : Label → Bool}
    (hkeep : ∀ c ∈ C, keep c = false → c ∈ leavesOf (T jf) ∧ c ∈ leavesOf (T jc)) (θ ϑ τ : ι) :
    rowsInt V θ ϑ τ ((C.filter keep).map fun c => (c, fun k => f k c)) =
        rowsInt V θ ϑ τ (C.map fun c => (c, fun k => f k c)) ∧
      rowsInt V θ ϑ τ (minimiseStack ((C.filter keep).map fun c => (c, fun k => f k c))) =
        rowsInt V θ ϑ τ ((C.filter keep).map fun c => (c, fun k => f k c)) := by
  sorry

/-! ### Thm-DSSC (iii) -/

/-- (R) for a record at or below a leaf of `s`: it strictly contains no cell that lies in no leaf of `s` strictly. -/
theorem condR_of_onLeaves {v c : Label} (hv : ∃ l ∈ leavesOf S, AncOrSelf l v) (hc : OnLeaves S c) :
    ¬ IsAncestorOf v c := by
  sorry

/-- **Thm-DSSC (iii), (R) for every round.** A record at or below a leaf of `s` strictly contains no leaf of any state,
no cell of `cl(N)` kept by any skipping, and no cell MinimiseLeaves returns: (R) holds for every family of states that
`s` refines, with or without skipping and MinimiseLeaves. -/
theorem thm_dssc_iii_R [DecidableEq A] (hS : AncClosed (· ∈ S)) (H : States S pts N T) {C : List Label}
    (hC : ∀ c ∈ C, InCl N c) (keep : Label → Bool) (val : Label → A) {v : Label}
    (hv : ∃ l ∈ leavesOf S, AncOrSelf l v) :
    (∀ i, ∀ c ∈ leavesOf (T i), ¬ IsAncestorOf v c) ∧ (∀ c ∈ C.filter keep, ¬ IsAncestorOf v c) ∧
      ∀ p ∈ minimiseStack ((C.filter keep).map fun c => (c, val c)), ¬ IsAncestorOf v p.1 := by
  sorry

/-- **Thm-DSSC (iii), the first round.** When the states include `s` and the root paving: `C = L(s)`
(Lem-PathRefine (ii)), and a cell that is a leaf of both `s` and the root paving is the root, with `s` the root paving,
so nothing is skipped unless `s` is the root. -/
theorem thm_dssc_iii_first (P : PtPaving S pts) (H : States S pts N T) (hne : pts.Nonempty) (hs : ∃ i, T i = S)
    (hroot : ∃ j, T j = ∅) :
    (∀ c, InCl N c ↔ c ∈ leavesOf S) ∧ ∀ c ∈ leavesOf S, c ∈ leavesOf (∅ : Finset Label) → c = [] ∧ S = ∅ := by
  sorry

/-! ### Thm-DSSC (iv) -/

/-- `κ*` adds over concatenated records: `kappa (a ++ b) l = kappa a l + kappa b l`. -/
theorem kappa_append (a b : List (Label × ℕ)) (l : Label) : kappa (a ++ b) l = kappa a l + kappa b l := by
  sorry

/-- `κ*` does not depend on how the records are spread over partitions or ordered. -/
theorem kappa_perm {a b : List (Label × ℕ)} (h : a.Perm b) (l : Label) : kappa a l = kappa b l := by
  sorry

/-- A count over records whose membership is `F ϑ < F θ` at each record. -/
theorem yCount_eq_of_iff {cs : List Label} {g F : ι → Label → ℝ} {θ ϑ : ι} :
    ∀ recs : List (Label × ℕ), (∀ r ∈ recs, InSet cs g θ ϑ r.1 ↔ F ϑ r.1 < F θ r.1) →
      yCount cs g θ ϑ recs = (recs.map fun r => if F ϑ r.1 < F θ r.1 then r.2 else 0).sum := by
  sorry

/-- **The counts over the leaves.** For records at or below the leaves of `s` and two functions constant on every leaf
of `s`, the records in `{g₁ > g₂}` number `Σ {κ*(l) : l ∈ L(s), g₁(l) > g₂(l)}`. -/
theorem count_eq_sum_kappa (hS : AncClosed (· ∈ S)) {g₁ g₂ : Label → ℝ}
    (h₁ : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g₁ u = g₁ l)
    (h₂ : ∀ l ∈ leavesOf S, ∀ u, AncOrSelf l u → g₂ u = g₂ l) :
    ∀ recs : List (Label × ℕ), (∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1) →
      (recs.map fun r => if g₂ r.1 < g₁ r.1 then r.2 else 0).sum =
        ∑ l ∈ leavesOf S, if g₂ l < g₁ l then kappa recs l else 0 := by
  sorry

/-- **Thm-DSSC (iv).** For records at or below the leaves of `s` (the depth-`D` validation labels, or their pushforward
to the leaves), the validation points in `A_{θ,ϑ}` number `Σ {κ*(l) : l ∈ L(s), f_θ(l) > f_ϑ(l)}`; so does the scan's
count over any round's cells that meet Thm-DSSC (i) at the records (`thm_dssc_i`, through `inSet_rows` for the rows
after MinimiseLeaves). Every round is scored from the leaf counts `κ*`, partition-invariant by `kappa_perm`. -/
theorem thm_dssc_iv (hS : AncClosed (· ∈ S)) (H : States S pts N T) {V : ℝ} {f : ι → Label → ℝ}
    (hf : Hist pts V T f) {recs : List (Label × ℕ)} (hrecs : ∀ r ∈ recs, ∃ l ∈ leavesOf S, AncOrSelf l r.1)
    (θ ϑ : ι) :
    (recs.map fun r => if f ϑ r.1 < f θ r.1 then r.2 else 0).sum =
        (∑ l ∈ leavesOf S, if f ϑ l < f θ l then kappa recs l else 0) ∧
      ∀ (cs : List Label) (g : ι → Label → ℝ), (∀ r ∈ recs, InSet cs g θ ϑ r.1 ↔ f ϑ r.1 < f θ r.1) →
        yCount cs g θ ϑ recs = ∑ l ∈ leavesOf S, if f ϑ l < f θ l then kappa recs l else 0 := by
  sorry

/-- **Thm-DSSC (iv), the internal nodes.** The internal nodes of `s` are the strict ancestors of its stored leaves. -/
theorem mem_iff_below_stored (P : PtPaving S pts) {u : Label} :
    u ∈ S ↔ ∃ a ∈ leavesOf S, Holds pts a ∧ Below u a := by
  sorry

/-- The maximum of `|x ∧ a|` over the stored leaves is attained at a neighbour: for stored `b ≼ a⁻ ≺ x`, `x ∧ b`
contains `b` and `x`, hence `a⁻` (Prop-Block (vi)), so `|x ∧ b| <= |x ∧ a⁻|`; symmetrically on the right. -/
theorem exists_neighbour_ge (P : PtPaving S pts) {x : Label} (hx : x ∉ S)
    (hxA : ∀ a ∈ leavesOf S, Holds pts a → ¬ AncOrSelf a x) {b : Label} (hb : b ∈ leavesOf S) (hhb : Holds pts b) :
    ∃ a, Neighbour S pts x a ∧ (join x b).length ≤ (join x a).length := by
  sorry

/-- **Thm-DSSC (iv), point location.** Let `x` lie below a leaf of `s` but in no stored leaf, and let `m` be the larger
of `|x ∧ a⁻|` and `|x ∧ a⁺|` over the stored leaves `a⁻ ≺ x ≺ a⁺` next to `x` (those that exist). Then the leaf of `s`
containing `x` is `x|_{m+1}`. -/
theorem point_location (P : PtPaving S pts) {x : Label} (hx : x ∉ S)
    (hxA : ∀ a ∈ leavesOf S, Holds pts a → ¬ AncOrSelf a x) {m : ℕ}
    (hm : ∃ a, Neighbour S pts x a ∧ (join x a).length = m)
    (hmax : ∀ a, Neighbour S pts x a → (join x a).length ≤ m) :
    truncate (m + 1) x ∈ leavesOf S ∧ AncOrSelf (truncate (m + 1) x) x := by
  sorry

/-! ### Prop-OpCost (vii): the scan's pointer and per-record work -/

/-- For `p ≤ l.length`, `p` plus the length of `(l.drop p).takeWhile q` is at most `l.length`. -/
theorem add_takeWhile_le {α : Type*} (q : α → Bool) (l : List α) {p : ℕ} (hp : p ≤ l.length) :
    p + ((l.drop p).takeWhile q).length ≤ l.length := by
  sorry

/-- From a pointer inside the list, the loop at line 332 stops inside the list or at its end. -/
theorem advance_le {cs : List Label} {v : Label} {p : ℕ} (hp : p ≤ cs.length) : Scan.advance cs v p ≤ cs.length := by
  sorry

theorem moves_le (cs : List Label) : ∀ (vs : List Label) (p : ℕ), p ≤ cs.length → moves cs p vs + p ≤ cs.length := by
  sorry

theorem truncTotal_le (cs : List Label) :
    ∀ (vs : List Label) (p : ℕ), truncTotal cs p vs ≤ moves cs p vs + 3 * vs.length := by
  sorry

/-- The double loop over `i < j < k` runs `k(k-1)/2` times. -/
theorem loop_mul_two (k : ℕ) : (∑ i ∈ Finset.range k, (k - (i + 1))) * 2 = k * (k - 1) := by
  sorry

/-- **Prop-OpCost (vii), on `Scan`.** Over a partition's records `vs` from pointer `0`, with `M = |cs|` rows: the
pointer moves at most `M` times; the truncations number at most `M + 3V` (one per pointer move, at most three more per
record); and a record at its pointer (Lem-Scan's `before`, under (S) and (R)) costs `k(k-1)/2` density comparisons for
`k` candidates when it lies in a row, and none when it lies outside every row. -/
theorem prop_opCost_vii {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (vs : List Label) (k : ℕ) :
    moves cs 0 vs ≤ cs.length ∧ truncTotal cs 0 vs ≤ cs.length + 3 * vs.length ∧
      ∀ v : Label, ((∃ c ∈ cs, AncOrSelf c v) → cmps k cs v (Scan.before cs v) * 2 = k * (k - 1)) ∧
        ((¬ ∃ c ∈ cs, AncOrSelf c v) → cmps k cs v (Scan.before cs v) = 0) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.PathRefine
