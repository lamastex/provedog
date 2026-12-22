/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBInfinite
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite
public import ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDog.ProveDog.RegularPaving.CountMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise

/-!
# Thm-Consistency with the depth cap `D_n ≤ ∞`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`nodeCnt`, `capD`, `SEBTerminalD`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf`, which this module never imports. It imports the
Defs layers the Statements layer imports (this module's; Consistency's, for `SEBTerminal`; CorCoarsen's, for `cmap`,
`locate` and `ppt`; Cube's, for `cell`; Labels', for `Label` and `truncate`; CountMap's, for `coarsen`, `countOf` and
`mass`; EmpiricalHoeffding's, for `cnt`; GlivenkoCantelli's, for `firstN`; HistogramDev's, for `histo`) and
SEBInfinite's (for `SEBTerminalInf`); the proof modules of Consistency (for `exists_sebTerminal`, `thm_consistency`,
`thm_consistency_volume`), SEBInfinite (for `sebTerminalInf_iff`) and CorCoarsen (for `truncate_locate`,
`atDepth_cmap`, `mass_cmap`), all three ported in parallel and cited by their frozen Statements names, never
re-proved; the proof module of CountMap (for `coarsen_countOf`); and the Statements layer's Mathlib files, unchanged.
No tactic file is imported: every tactic used is Lean core's, and `filter_upwards` (Mathlib's `Order.Filter.Defs`) is
reached through those Mathlib files.

THE MODEL (the v4.32 module's, unchanged). A depth cap `D ∈ {1, 2, ...} ∪ {∞}` is an `Option ℕ`: `some D` is the
finite cap `D`, `none` is `∞` (no cap). With a finite cap, the terminal state is Consistency's
`SEBTerminal D cap mbar (cmap D x) S`; with no cap, it is SEBInfinite's `SEBTerminalInf (nodeCnt x) cap mbar S`, on the
all-depth counts of the cube's points. "`D_n -> oo`" in `{1, 2, ...} ∪ {∞}` is `hD`: for every `H`, eventually
`D_n = ∞` or `D_n >= H`. The route: put `D'_n = min(D_n, mbar_n)` (`capD`); a cap `D >= mbar` never binds, and neither
does no cap (SEBInfinite's `sebTerminalInf_iff` on CorCoarsen's count map, whose `mass` below depth `D` is `nodeCnt`:
`mass_cmap_eq_nodeCnt`), so a terminal state with cap `D_n` is one with cap `D'_n` and conversely (`sebTerminalD_iff`);
`D'_n -> oo` from `D_n -> oo` and `mbar_n -> oo` alone (`tendsto_capD`); Consistency's `thm_consistency` at `D'_n`
gives the claim.

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged; all inherited from Consistency
except (4) and (5)):
- (1) the root box is the half-open cube `[-1,1)^d` with `P` supported on it (`hroot`);
- (2) the reference measure `ν` is any regular measure whose cells have finite mass shrinking with depth (`hcellfin`,
  `hνsmall`), Lebesgue measure in `thm_consistency_dinf_volume`;
- (3) `mbar_n >= 1` (`hmbar1`, Dfn-SEB's `mbar >= 1`);
- (4) a finite cap may be `0` (`some 0`), a superset of the book's `{1, 2, ...}`;
- (5) with no cap the counts are the located counts `nodeCnt`, equal to the cell counts for points in the root box
  (`nodeCnt_eq_cnt`); off the root box (a null event under `hroot`) the model counts by `locate`, as Consistency's
  finite-cap model does;
- (6) partitions padded to `mbar_n` cells and `8^mbar_n` labelled traces, as in Consistency.
Not modelled: the law of the ties (every tie-breaking is covered: `T n ω` is any function of the outcome that is a
terminal state). Every hypothesis is the statement's own: those of `thm_consistency`, with `hD` replaced by the
`D_n ≤ ∞` form above.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/ConsistencyDinf.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.ConsistencyDinf`, unchanged), with `ProveDog.DecisionTheory.VC`,
`ProveDog.DecisionTheory.VC.RP`, `IasCert.L1MDE.Labels` and `IasCert.L1MDE.CountMap` read as the release's
per-module namespaces `ProveDog.DecisionTheory.VC.CorCoarsen`, `ProveDog.RegularPaving.Cube`,
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`, `ProveDog.DecisionTheory.VC.GlivenkoCantelli`,
`ProveDog.DecisionTheory.VC.HistogramDev`, `ProveDog.RegularPaving.Labels` and `ProveDog.RegularPaving.CountMap`. The
source's three definitions are in the Defs
layer; this module defines nothing. The statements are unchanged and in the Statements layer's order. Where a proof
departs from the source's:
- OPEN: this module keeps the Statements' exact `open` lines (so Consistency is opened for its definition
  `SEBTerminal` only, and SEBInfinite not at all), and ADDS two selective `open` lines, not in the Statements:
  Consistency's theorems `exists_sebTerminal`, `thm_consistency`, `thm_consistency_volume`, and SEBInfinite's
  `SEBTerminalInf` and `sebTerminalInf_iff`, so that the proofs cite them unqualified exactly as the source's own
  selective opens did.
- One private helper, never in Defs: `consistencyDinf_map_truncate_locate_aux` stands behind `coarsen_cmap_cube`'s
  `List.map_map` / `List.map_congr_left` step (re-proved by induction on the list, from CorCoarsen's
  `truncate_locate`), in a `first` with the source's step first, as the green GDepthFinite port's `coarsen_cmap` does.
- `nodeCnt_eq_cnt`: the source's `le_refl u.length` and `le_rfl` on `ℕ` become `Nat.le_refl _`.
- `le_capD`: the source's `le_min` on `ℕ` becomes `omega` on `min` (with `hD D rfl` stated as a `have`), as the green
  ThresholdPaving port's `leafD_cover` already uses `omega` on `min`.
- `tendsto_capD`: a `first`, the source's step (`Filter.tendsto_atTop`, `filter_upwards` with
  `Filter.Tendsto.eventually_ge_atTop`) first, then `Filter.tendsto_atTop` both ways with `Filter.Eventually.and` and
  `Filter.Eventually.mono` (as the green HistogramDev port's fallback for its `filter_upwards`), then
  `Filter.tendsto_atTop_atTop` both ways with `Filter.eventually_atTop` and a common bound `max a1 a2` by `omega`.
- `dinf_of_tendsto`: `intro H`, then a `first`, the source's step (`filter_upwards` with
  `Filter.Tendsto.eventually_ge_atTop`, `Option.some.inj`) first, then `Filter.tendsto_atTop` with
  `Filter.Eventually.mono` and a rewrite by `Option.some.inj`, then `Filter.tendsto_atTop_atTop` with
  `Filter.eventually_atTop` and the same rewrite.
- `sebTerminalD_iff`: the source's `le_trans (le_of_lt hu) hD` on `ℕ` becomes `Nat.le_trans (Nat.le_of_lt hu) hD`;
  `le_rfl` becomes `Nat.le_refl _` (twice); the `le_total D mbar` case split becomes `Nat.lt_or_ge D mbar`;
  `min_eq_left h` / `min_eq_right h` become rewrites by `min` equations proved by a `first` of `omega` and core's
  `Nat.min_eq_left` / `Nat.min_eq_right`; the first branch's closing `rw` is followed by `all_goals exact Iff.rfl`, so
  a rewrite that already closes its goal does not fail.
- `mass_cmap_eq_nodeCnt`, `exists_sebTerminalD`, `thm_consistency_dinf`, `thm_consistency_dinf_volume`: unchanged
  from the source, read against the frozen Statements of Consistency, SEBInfinite and CorCoarsen.
- The `#print axioms` lines follow `end`, one per Statements theorem, fully qualified, in the Statements' order.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ConsistencyDinf

open MeasureTheory ProbabilityTheory Filter Topology
open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Cube
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli
  ProveDog.DecisionTheory.VC.HistogramDev
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)
open scoped ENNReal

open ProveDog.DecisionTheory.L1MDE.Consistency (exists_sebTerminal thm_consistency thm_consistency_volume)
open ProveDog.DecisionTheory.L1MDE.SEBInfinite (SEBTerminalInf sebTerminalInf_iff)

variable {d : ℕ} [NeZero d]

/-! ### Helpers (private to this proof module) -/

/-- The depth-`L` labels of the depth-`M` labels of a list of points are their depth-`L` labels, for `L <= M` (the
source's `List.map_map` / `List.map_congr_left` step of `coarsen_cmap_cube`, re-proved by induction on the list). -/
private theorem consistencyDinf_map_truncate_locate_aux {n L M : ℕ} (x : Fin n → Fin d → ℝ) (h : L ≤ M) :
    ∀ js : List (Fin n),
      (js.map fun k => locate (x k) M).map (truncate L) = js.map fun k => locate (x k) L
  | [] => rfl
  | j :: js => by
    show truncate L (locate (x j) M) :: (js.map fun k => locate (x k) M).map (truncate L) =
      locate (x j) L :: js.map fun k => locate (x k) L
    rw [truncate_locate (x j) h, consistencyDinf_map_truncate_locate_aux x h js]

/-! ### The counts of the cube's points at every depth -/

/-- **Coarsening the located counts** (GDepthFinite's `coarsen_cmap`, for CorCoarsen's `cmap`): the depth-`M` counts
coarsened to `L <= M` are the depth-`L` counts. -/
theorem coarsen_cmap_cube {n L M : ℕ} (x : Fin n → Fin d → ℝ) (h : L ≤ M) :
    coarsen L (cmap M x) = cmap L x := by
  unfold cmap
  rw [coarsen_countOf]
  first
  | (rw [List.map_map]
     congr 1
     apply List.map_congr_left
     intro j _
     show truncate L (locate (x j) M) = locate (x j) L
     exact truncate_locate (x j) h)
  | exact congrArg countOf (consistencyDinf_map_truncate_locate_aux x h (List.finRange n))

/-- On the count map at a depth `D >= |u|`, `mass` is `#(u)`: no root-box hypothesis is needed. -/
theorem mass_cmap_eq_nodeCnt {n D : ℕ} (x : Fin n → Fin d → ℝ) {u : Label} (h : u.length ≤ D) :
    mass (cmap D x) u = nodeCnt x u := by
  unfold mass nodeCnt
  rw [coarsen_cmap_cube x h]

/-- For points in the root box, `#(u)` is the book's count of the cell of `u` (CorCoarsen's `mass_cmap`). -/
theorem nodeCnt_eq_cnt {n : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) []) (u : Label) :
    ((nodeCnt x u : ℕ) : ℝ) = cnt (cell (d := d) u) x := by
  rw [← mass_cmap_eq_nodeCnt x (Nat.le_refl u.length)]
  exact mass_cmap x hx (Nat.le_refl _)

/-! ### The depth cap `D ≤ ∞`, and the finite cap `min(D, mbar)` -/

/-- `H <= min(D, mbar)` when `H <= mbar` and `D = ∞` or `H <= D`. -/
theorem le_capD {H mbar : ℕ} (hm : H ≤ mbar) {Dopt : Option ℕ} (hD : ∀ D : ℕ, Dopt = some D → H ≤ D) :
    H ≤ capD mbar Dopt := by
  cases Dopt with
  | none => exact hm
  | some D =>
    show H ≤ min D mbar
    have h1 : H ≤ D := hD D rfl
    omega

/-- **`D'_n -> oo` from the book's hypotheses**: if `mbar_n -> oo` and `D_n -> oo` in `{1, 2, ...} ∪ {∞}` (for every
`H`, eventually `D_n = ∞` or `D_n >= H`), then `D'_n = min(D_n, mbar_n) -> oo`. No other hypothesis is used. -/
theorem tendsto_capD {mbar : ℕ → ℕ} {Dn : ℕ → Option ℕ} (hmbar : Tendsto mbar atTop atTop)
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D) :
    Tendsto (fun n => capD (mbar n) (Dn n)) atTop atTop := by
  first
  | (refine Filter.tendsto_atTop.2 fun H => ?_
     filter_upwards [hmbar.eventually_ge_atTop H, hD H] with n h1 h2
     exact le_capD h1 h2)
  | (refine Filter.tendsto_atTop.2 fun H => ?_
     exact ((Filter.tendsto_atTop.1 hmbar H).and (hD H)).mono fun n h => le_capD h.1 h.2)
  | (refine Filter.tendsto_atTop_atTop.2 fun H => ?_
     obtain ⟨a1, ha1⟩ := Filter.tendsto_atTop_atTop.1 hmbar H
     obtain ⟨a2, ha2⟩ := Filter.eventually_atTop.1 (hD H)
     exact ⟨max a1 a2, fun b hb => le_capD (ha1 b (by omega)) (ha2 b (by omega))⟩)

/-- A finite depth cap with `D_n -> oo` (Consistency's `hD`) satisfies the `D_n ≤ ∞` form of `D_n -> oo`, so
Consistency's statement is the case `D_n = some (D n)` of `thm_consistency_dinf`. -/
theorem dinf_of_tendsto {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D' : ℕ, some (D n) = some D' → H ≤ D' := by
  intro H
  first
  | (filter_upwards [hD.eventually_ge_atTop H] with n hn
     intro D' hD'
     obtain rfl := Option.some.inj hD'
     exact hn)
  | (refine (Filter.tendsto_atTop.1 hD H).mono fun n hn D' hD' => ?_
     rw [← Option.some.inj hD']
     exact hn)
  | (obtain ⟨a, ha⟩ := Filter.tendsto_atTop_atTop.1 hD H
     refine Filter.eventually_atTop.2 ⟨a, fun n hn D' hD' => ?_⟩
     rw [← Option.some.inj hD']
     exact ha n hn)

/-- **A depth cap `D ≤ ∞` is the finite cap `min(D, mbar)`.** With leaf cap `mbar >= 1`, the terminal states of
SEBTreeMC with depth cap `D` (finite or `∞`) are exactly the terminal states with the finite cap `min(D, mbar)`,
whatever the tie-breaking: no cap and a cap `D >= mbar` never bind (SEBInfinite's `sebTerminalInf_iff`, on CorCoarsen's
count map), and a cap `D < mbar` is unchanged. -/
theorem sebTerminalD_iff {n : ℕ} {x : Fin n → Fin d → ℝ} {cap mbar : ℕ} (hmbar : 1 ≤ mbar) (Dopt : Option ℕ)
    {S : Finset Label} :
    SEBTerminalD Dopt cap mbar x S ↔ SEBTerminal (capD mbar Dopt) cap mbar (cmap (capD mbar Dopt) x) S := by
  have hm : 0 < mbar := by omega
  have hinf : ∀ {D : ℕ}, mbar ≤ D →
      (SEBTerminalInf (nodeCnt x) cap mbar S ↔ SEBTerminal D cap mbar (cmap D x) S) := fun hD =>
    sebTerminalInf_iff hm hD (fun u hu => mass_cmap_eq_nodeCnt x (Nat.le_trans (Nat.le_of_lt hu) hD))
  cases Dopt with
  | none =>
    show SEBTerminalInf (nodeCnt x) cap mbar S ↔ SEBTerminal mbar cap mbar (cmap mbar x) S
    exact hinf (Nat.le_refl _)
  | some D =>
    show SEBTerminal D cap mbar (cmap D x) S ↔ SEBTerminal (min D mbar) cap mbar (cmap (min D mbar) x) S
    rcases Nat.lt_or_ge D mbar with h | h
    · have e : min D mbar = D := by
        first
        | omega
        | exact Nat.min_eq_left (Nat.le_of_lt h)
      rw [e]
      all_goals exact Iff.rfl
    · have e : min D mbar = mbar := by
        first
        | omega
        | exact Nat.min_eq_right h
      rw [e]
      exact (hinf h).symm.trans (hinf (Nat.le_refl _))

/-- **A terminal state exists for every depth cap `D ≤ ∞`** (the non-vacuity of `thm_consistency_dinf`'s `hT`):
Consistency's `exists_sebTerminal` at the finite cap `min(D, mbar)`, carried back by `sebTerminalD_iff`. Which run (the
law of the ties) is not chosen here. -/
theorem exists_sebTerminalD {n : ℕ} (x : Fin n → Fin d → ℝ) {cap mbar : ℕ} (hmbar : 1 ≤ mbar) (Dopt : Option ℕ) :
    ∃ S, SEBTerminalD Dopt cap mbar x S := by
  obtain ⟨S, hS⟩ := exists_sebTerminal (cap := cap) (mbar := mbar) (atDepth_cmap (capD mbar Dopt) x)
  exact ⟨S, (sebTerminalD_iff (x := x) hmbar Dopt).2 hS⟩

/-! ### Thm-Consistency with `D_n ≤ ∞` -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Thm-Consistency, depth cap `D_n ≤ ∞`** (Sainudiin-Teng 2019, Thm 1; the book's statement). Let `ξ 0, ξ 1, ...`
be i.i.d. with law `P`, a law on the root box with density `f` with respect to `ν` (a regular measure whose cells have
finite mass shrinking with depth: Lebesgue measure). For each `n` and `ω` let `T n ω` be the terminal state of a run of
SEBTreeMC on the first `n` points with count limit `cap n`, leaf cap `mbar n` and depth cap `Dn n` (`some D` a finite
cap, `none` no cap; any tie-breaking, either stop). If `cap n / n -> 0`, `mbar n -> oo`, `mbar n / n -> 0` and
`Dn n -> oo` (for every `H`, eventually `Dn n = ∞` or `Dn n >= H`), the histogram on the leaves of `T n ω` satisfies
`int |f - f_n| dν -> 0` almost surely. Proof: `T n ω` is a terminal state with the finite cap `min(Dn n, mbar n)`
(`sebTerminalD_iff`), which tends to `oo` (`tendsto_capD`); apply `thm_consistency`. `hT` is instantiable
(`exists_sebTerminalD`):
`T := fun n ω => Classical.choose (exists_sebTerminalD (firstN ξ n ω) (hmbar1 n) (Dn n))`. -/
theorem thm_consistency_dinf (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (cell (d := d) q) ≠ ∞)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar : ℕ → ℕ) (Dn : ℕ → Option ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminalD (Dn n) (cap n) (mbar n) (firstN ξ n ω) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y| ∂ν)
      atTop (𝓝 0) :=
  thm_consistency ν hcellfin hνsmall P hf hf0 hP hroot cap mbar (fun n => capD (mbar n) (Dn n)) hmbar1 hcap hmbar
    hmbarn (tendsto_capD hmbar hD) hξ hind hlaw T
    (fun n ω => (sebTerminalD_iff (hmbar1 n) (Dn n)).1 (hT n ω))

/-- **Thm-Consistency, depth cap `D_n ≤ ∞`, for Lebesgue measure**, the monograph's setting (Consistency's
`thm_consistency_volume` at the finite cap `min(Dn n, mbar n)`). -/
theorem thm_consistency_dinf_volume
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar : ℕ → ℕ) (Dn : ℕ → Option ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminalD (Dn n) (cap n) (mbar n) (firstN ξ n ω) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo volume (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) :=
  thm_consistency_volume P hf hf0 hP hroot cap mbar (fun n => capD (mbar n) (Dn n)) hmbar1 hcap hmbar hmbarn
    (tendsto_capD hmbar hD) hξ hind hlaw T
    (fun n ω => (sebTerminalD_iff (hmbar1 n) (Dn n)).1 (hT n ω))

end Main

end ProveDog.DecisionTheory.L1MDE.ConsistencyDinf

#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.coarsen_cmap_cube
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.mass_cmap_eq_nodeCnt
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.nodeCnt_eq_cnt
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.le_capD
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.tendsto_capD
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.dinf_of_tendsto
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.sebTerminalD_iff
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.exists_sebTerminalD
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.thm_consistency_dinf
#print axioms ProveDog.DecisionTheory.L1MDE.ConsistencyDinf.thm_consistency_dinf_volume
