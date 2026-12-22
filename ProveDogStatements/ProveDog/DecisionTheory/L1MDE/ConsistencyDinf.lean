/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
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
# Thm-Consistency with the depth cap `D_n ≤ ∞`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf. This is the `ProveDogStatements` layer: every theorem
of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's,
for `nodeCnt`, `capD` and `SEBTerminalD`; Consistency's, for `SEBTerminal`; CorCoarsen's, for `cmap` and `ppt`; Cube's,
for `cell`; Labels', for `Label`; CountMap's, for `coarsen` and `mass`; EmpiricalHoeffding's, for `cnt`;
GlivenkoCantelli's, for `firstN`; HistogramDev's, for `histo`) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's
(which has no tactic file): the Mathlib list of Consistency's layers, since `thm_consistency_dinf` and
`thm_consistency_dinf_volume` restate Consistency's `thm_consistency` and `thm_consistency_volume` with `SEBTerminalD`
and are proved by applying them, so each statement here elaborates with the instances theirs do. The source's
`variable`, `open` and `section Main` scaffolding is kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf` of the v4.32 development (already at its
home; the namespace `ProveDog.DecisionTheory.L1MDE.ConsistencyDinf` is unchanged), after the proofs. No theorem sits in
the Defs layer (no definition's body uses one), so all 10 are here. The statements' text is the source's, unchanged:
each names the closure's definitions by their short names, which the opens below resolve to the same constants. The
opens move from the source's shared `ProveDog.DecisionTheory.VC` and `ProveDog.DecisionTheory.VC.RP` to the per-module
namespaces `ProveDog.DecisionTheory.VC.CorCoarsen`, `ProveDog.RegularPaving.Cube`,
`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`, `ProveDog.DecisionTheory.VC.GlivenkoCantelli` and
`ProveDog.DecisionTheory.VC.HistogramDev` (`ProveDog.DecisionTheory.VC.RP` is not opened: it holds only deprecated
aliases of old theorem names), and from ProveDog's v4.32 development modules `L1MDE.Labels` and `L1MDE.CountMap` to
`ProveDog.RegularPaving.Labels` and `ProveDog.RegularPaving.CountMap`. The selective open of Consistency keeps only its
definition `SEBTerminal`: the theorems the source opened beside it (`exists_sebTerminal`, `thm_consistency`,
`thm_consistency_volume`) are used by the proofs only. SEBInfinite is neither imported nor opened here: no statement
names its `SEBTerminalInf` (only the body of `SEBTerminalD`, in this module's Defs layer, does), and its
`sebTerminalInf_iff` is used by the proofs only. GDepthFinite's `cmap` and Locate's `locate`, of the same spellings as
CorCoarsen's, are not opened, so `cmap` here is CorCoarsen's, as in the source.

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

variable {d : ℕ} [NeZero d]

/-! ### The counts of the cube's points at every depth -/

/-- **Coarsening the located counts** (GDepthFinite's `coarsen_cmap`, for CorCoarsen's `cmap`): the depth-`M` counts
coarsened to `L <= M` are the depth-`L` counts. -/
theorem coarsen_cmap_cube {n L M : ℕ} (x : Fin n → Fin d → ℝ) (h : L ≤ M) :
    coarsen L (cmap M x) = cmap L x := by
  sorry

/-- On the count map at a depth `D >= |u|`, `mass` is `#(u)`: no root-box hypothesis is needed. -/
theorem mass_cmap_eq_nodeCnt {n D : ℕ} (x : Fin n → Fin d → ℝ) {u : Label} (h : u.length ≤ D) :
    mass (cmap D x) u = nodeCnt x u := by
  sorry

/-- For points in the root box, `#(u)` is the book's count of the cell of `u` (CorCoarsen's `mass_cmap`). -/
theorem nodeCnt_eq_cnt {n : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) []) (u : Label) :
    ((nodeCnt x u : ℕ) : ℝ) = cnt (cell (d := d) u) x := by
  sorry

/-! ### The depth cap `D ≤ ∞`, and the finite cap `min(D, mbar)` -/

/-- `H <= min(D, mbar)` when `H <= mbar` and `D = ∞` or `H <= D`. -/
theorem le_capD {H mbar : ℕ} (hm : H ≤ mbar) {Dopt : Option ℕ} (hD : ∀ D : ℕ, Dopt = some D → H ≤ D) :
    H ≤ capD mbar Dopt := by
  sorry

/-- **`D'_n -> oo` from the book's hypotheses**: if `mbar_n -> oo` and `D_n -> oo` in `{1, 2, ...} ∪ {∞}` (for every
`H`, eventually `D_n = ∞` or `D_n >= H`), then `D'_n = min(D_n, mbar_n) -> oo`. No other hypothesis is used. -/
theorem tendsto_capD {mbar : ℕ → ℕ} {Dn : ℕ → Option ℕ} (hmbar : Tendsto mbar atTop atTop)
    (hD : ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D : ℕ, Dn n = some D → H ≤ D) :
    Tendsto (fun n => capD (mbar n) (Dn n)) atTop atTop := by
  sorry

/-- A finite depth cap with `D_n -> oo` (Consistency's `hD`) satisfies the `D_n ≤ ∞` form of `D_n -> oo`, so
Consistency's statement is the case `D_n = some (D n)` of `thm_consistency_dinf`. -/
theorem dinf_of_tendsto {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    ∀ H : ℕ, ∀ᶠ n in atTop, ∀ D' : ℕ, some (D n) = some D' → H ≤ D' := by
  sorry

/-- **A depth cap `D ≤ ∞` is the finite cap `min(D, mbar)`.** With leaf cap `mbar >= 1`, the terminal states of
SEBTreeMC with depth cap `D` (finite or `∞`) are exactly the terminal states with the finite cap `min(D, mbar)`,
whatever the tie-breaking: no cap and a cap `D >= mbar` never bind (SEBInfinite's `sebTerminalInf_iff`, on CorCoarsen's
count map), and a cap `D < mbar` is unchanged. -/
theorem sebTerminalD_iff {n : ℕ} {x : Fin n → Fin d → ℝ} {cap mbar : ℕ} (hmbar : 1 ≤ mbar) (Dopt : Option ℕ)
    {S : Finset Label} :
    SEBTerminalD Dopt cap mbar x S ↔ SEBTerminal (capD mbar Dopt) cap mbar (cmap (capD mbar Dopt) x) S := by
  sorry

/-- **A terminal state exists for every depth cap `D ≤ ∞`** (the non-vacuity of `thm_consistency_dinf`'s `hT`):
Consistency's `exists_sebTerminal` at the finite cap `min(D, mbar)`, carried back by `sebTerminalD_iff`. Which run (the
law of the ties) is not chosen here. -/
theorem exists_sebTerminalD {n : ℕ} (x : Fin n → Fin d → ℝ) {cap mbar : ℕ} (hmbar : 1 ≤ mbar) (Dopt : Option ℕ) :
    ∃ S, SEBTerminalD Dopt cap mbar x S := by
  sorry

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
      atTop (𝓝 0) := by
  sorry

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
      atTop (𝓝 0) := by
  sorry

end Main

end ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
