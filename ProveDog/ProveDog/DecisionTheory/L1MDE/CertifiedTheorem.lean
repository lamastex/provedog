/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDog.ProveDog.RegularPaving.CellIntegral
public import ProveDog.ProveDog.RegularPaving.Locate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Linarith

/-!
# Thm-Certified (the gap search) as written, on the book's histograms: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem. Of the three layers (definitions, statements, proofs), this is the proof layer.
The module has no definition, so it has no Defs layer of its own; each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem`, which this module never imports. It imports the
Statements layer's Defs layers (OneDeltaTheorem's, for `yat`, `onIdx`, `empMeas`, `err`, `score`, `deltaP`; OneDelta's,
for `OnPath`, `yatClass`, `devOn`; CertifiedSearch's, for `arc`; Locate's, for `bookCell`; CellIntegral's, for `hist`)
and its eight Mathlib files; the Defs layers of OracleDensity (for `yset` and `dev`) and OneDeltaTail (for `empDev`);
the proof modules of OneDeltaTheorem (for `yset_mem_yatClass`, `dev_eq_score`, `round_le` and `prop_oneDelta_book`;
ported in parallel, cited by its frozen Statements names), CertifiedSearch (for `thm_certified`), OracleDensity (for
`err_triangle`, `dev_le_half_err`, `dev_le` and `measurableSet_yset`), OneDelta (for `devOn_mono` and `le_devOn`) and
CellIntegral (for `measurable_hist`, `integrable_hist` and `integral_hist_eq_one`), every theorem cited by its full
release name, never re-proved; the proof modules of OneDeltaTail and Locate (the source's own imports, at their homes;
no theorem of either is named); and one tactic file, `Mathlib.Tactic.Linarith`.

**Thm-Certified (the gap search) as written**, in one statement (`thm_certified_book`): CertifiedSearch's
`thm_certified` instantiated on the book's histograms, its three hypotheses `hstep` (`path_err_step`), `hscore`
(`class_score_le`) and `horacle` (OneDeltaTheorem's `round_le`) discharged, and the tail of the event from
Prop-OneDelta (`prop_oneDelta_book`'s clause (4)). The model is OneDeltaTheorem's:
- the training sample enters ONLY through the parameters `xlo, w0` (the root box), `next` (the backtrack step under
  (T)), `s0 = s*`, `H`, `P`, `leaves`, `count`, `n'`, `fh` and `Δbar`, all universally quantified and bound before the
  validation sample `x`; so `P`, `|P|` and the Yatracos class `A_P = yatClass (yat fh) P` depend on it alone;
- `P` is the book's path `(θ_0, ..., θ_H)`, `θ_t = next^[t] s0`: it holds every iterate of `s0` (`hP`) and nothing but
  `θ_0, ..., θ_H` (`hPH`); its states have the book's histograms `fh θ` (`hfh`, `hcount`);
- the validation sample is `x : Fin m → R^d`, `m = φn`, under `Measure.pi fun _ => μ`, i.i.d. from the law `μ` of the
  density `f` (`hdens`); (a) holds at EVERY `x` of the event `E = {Δ_P <= Δbar}`, and (b) integrates over all `x`;
- the search's outputs `U` (path indices, `0, H ∈ U`), `θhat` (a minimiser of `score` over the scored states), the
  classes `cls u ⊆ A_P` of the scores `Δ_u`, and `ξ`, `ε0` are quantified AFTER `x`: any rule, possibly using `x`.

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
- "min over P" is "for every `θ ∈ P`" (the same: `P` is finite and nonempty);
- `U` is given by its path indices (`U : Finset ℕ`, the scored states `U.image θ_·`); `U ⊆ {0, ..., H}` is not needed;
- `Δ_u` is over any class `cls u ⊆ A_P`; for `cls u = yatClass (yat fh) Θ`, `Θ ⊆ P` a round's states, it is
  OneDeltaTheorem's `score volume fh Θ x θ_u` (`rfl`);
- `ξ >= 0` (the book: `ξ > 0`), and `Δbar >= 0` in (b) (the book: `Δbar > 0`); (b) is in OneDeltaTheorem's form
  `|P|^2 • ofReal (2 exp (-2 m Δbar^2))`, with `|P|` the number of distinct states;
- "θhat the minimum distance estimate" is ANY minimiser of the score over the scored states (any tie-break).
Setting, not hypotheses: `DecidableEq S` and `DecidableEq (Set R^d)` (any instances), `NeZero d`, positive root widths
`hw`, `n' > 0`, `m > 0` (for (b)). Not here: the floating-point term `(2 + 3ξ) ε_fp` (exact scores); (T) itself; the
Fubini step from "for every training sample" to the conditional and unconditional bounds; Cor-Certified.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/CertifiedTheorem.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.CertifiedTheorem`, unchanged), with `IasCert.L1MDE.CertifiedSearch`, `IasCert.L1MDE.OracleDensity`, `IasCert.L1MDE.OneDelta` and
`IasCert.L1MDE.OneDeltaTail` read as the release's `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`,
`ProveDog.DecisionTheory.MinDistance.OracleDensity`, `ProveDog.DecisionTheory.L1MDE.OneDelta` and
`ProveDog.DecisionTheory.L1MDE.OneDeltaTail` (OneDeltaTheorem, CellIntegral and Locate keep their namespaces). The
statements are unchanged and in the Statements layer's order; every hypothesis is the statement's own; there is no
private helper. Where a proof departs from the source's:
- OPEN: this module keeps the Statements' exact `open` lines, which name only definitions. The theorems the source's
  `open` lines also named (`devOn_mono`, `le_devOn`, `thm_certified`, `yset_mem_yatClass`, `dev_eq_score`, `round_le`,
  `prop_oneDelta_book`, `measurable_hist`, `integrable_hist`, `integral_hist_eq_one`) are cited by their full release
  names, and the names the source wrote in full at `IasCert.L1MDE.OracleDensity` (`dev`, `yset`, `err_triangle`,
  `dev_le_half_err`, `dev_le`, `measurableSet_yset`) and `IasCert.L1MDE.OneDeltaTail` (`empDev`) are written in full at
  their release homes. No step changes with the names.
- `first` keeps the source's step first and a direct proof after it, each alternative closing its goal on its own, in:
  `path_err_step`'s `hsym` (`congr 1` and `funext` against `congrArg` of the integral on a `funext` equation);
  `class_score_le`'s `MeasurableSet.univ`, now stated as a `have` (`huniv`; against `simp`), and its `hf1`
  (`setIntegral_univ`, `measure_univ` and `ENNReal.toReal_one` against `Measure.restrict_univ` with `measure_univ`,
  against `simpa`); `thm_certified_book`'s `herr` (`integral_nonneg` against `integral_nonneg_of_ae` on `ae_of_all`) and
  `horacle`'s membership step, now stated as a `have` (`hmem`; `Finset.mem_image_of_mem` against `Finset.mem_image.2`).
- Names confirmed only at the v4.32 Mathlib (no green release module uses them bare), each only inside such a `first`:
  `setIntegral_univ`, `ENNReal.toReal_one`, `MeasurableSet.univ`, `Measure.restrict_univ`, `integral_nonneg`,
  `integral_nonneg_of_ae`, `Finset.mem_image_of_mem`. Every other outside name is used by a green release module:
  `measure_univ` (OneDeltaMean, Inequality), `ae_of_all` (EmpiricalHoeffding), `abs_le`, `abs_sub_comm`
  (CertifiedSearch), `abs_nonneg` (ScheffeFinite), `Finset.mem_image` (Depth, GapRounds), and the tactics `haveI`,
  `congr 1`, `funext`, `linarith`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.CertifiedTheorem

open MeasureTheory
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath yatClass devOn)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)
open ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem (yat onIdx empMeas err score deltaP)
open ProveDog.RegularPaving.Locate (bookCell)
open ProveDog.RegularPaving.CellIntegral (hist)

variable {d : ℕ} [NeZero d]

/-- **`hstep` on the book's histograms** (one step of Lem-Arc (ii)'s first claim). For two states `θ, θ'` of `P`, the
`L1` triangle inequality through the truth, both ways (OracleDensity's `err_triangle` on the index `{k // k ∈ P}`),
gives `|∫|f_θ - f| - ∫|f_θ' - f|| <= ∫|f_θ - f_θ'|`. -/
theorem path_err_step {xlo w0 : Fin d → ℝ} {S : Type*} {P : Finset S} {leaves : S → Finset (List Bool)}
    {count : S → List Bool → ℕ} {n' : ℕ} {fh : S → (Fin d → ℝ) → ℝ}
    (hfh : ∀ θ ∈ P, fh θ = hist xlo w0 (leaves θ)
      (fun l => (count θ l : ℝ) / ((n' : ℝ) * (volume (bookCell xlo w0 l)).toReal)))
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume) {θ θ' : S} (hθ : θ ∈ P) (hθ' : θ' ∈ P) :
    |err volume fh f θ - err volume fh f θ'| ≤ ∫ y, |fh θ y - fh θ' y| ∂volume := by
  haveI : Nonempty {k // k ∈ P} := ⟨⟨θ, hθ⟩⟩
  have hpi : ∀ i : {k // k ∈ P}, Integrable (onIdx fh P i) volume := by
    intro i
    show Integrable (fh i.1) volume
    rw [hfh i.1 i.2]
    exact ProveDog.RegularPaving.CellIntegral.integrable_hist _ _
  have h1 : err volume fh f θ ≤ err volume fh f θ' + ∫ y, |fh θ y - fh θ' y| ∂volume :=
    ProveDog.DecisionTheory.MinDistance.OracleDensity.err_triangle (onIdx fh P) f hpi hf ⟨θ, hθ⟩ ⟨θ', hθ'⟩
  have h2 : err volume fh f θ' ≤ err volume fh f θ + ∫ y, |fh θ' y - fh θ y| ∂volume :=
    ProveDog.DecisionTheory.MinDistance.OracleDensity.err_triangle (onIdx fh P) f hpi hf ⟨θ', hθ'⟩ ⟨θ, hθ⟩
  have hsym : ∫ y, |fh θ' y - fh θ y| ∂volume = ∫ y, |fh θ y - fh θ' y| ∂volume := by
    first
    | (congr 1
       funext y
       exact abs_sub_comm _ _)
    | (have e : (fun y => |fh θ' y - fh θ y|) = (fun y => |fh θ y - fh θ' y|) :=
         funext fun y => abs_sub_comm _ _
       exact congrArg (fun g : (Fin d → ℝ) → ℝ => ∫ y, g y ∂volume) e)
  rw [hsym] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **`hscore` on the book's histograms** (Lem-Arc (iv), with the class step). For a state `θ ∈ P` and any class
`𝒜 ⊆ A_P` (a class over which `θ` has been scored), the score `Δ_θ(𝒜) = max_{A ∈ 𝒜} |∫_A f_θ - μ_{φn}(A)|` is at most
`∫|f_θ - f| / 2 + Δ_P`:
- a smaller class gives a smaller score (OneDelta's `devOn_mono`);
- the score over `A_P` is OracleDensity's deviation of `θ` (`dev_eq_score`), which `dev_le_half_err` bounds by half
  the error plus the truth's deviation;
- the truth's deviation over `A_P` is `Δ_P`, through the density (`hdens`). -/
theorem class_score_le [DecidableEq (Set (Fin d → ℝ))] {xlo w0 : Fin d → ℝ} (hw : ∀ i, 0 < w0 i) {S : Type*}
    {P : Finset S} {leaves : S → Finset (List Bool)} {count : S → List Bool → ℕ} {n' : ℕ} (hn' : 0 < n')
    (hcount : ∀ θ ∈ P, ∑ l ∈ leaves θ, count θ l = n') {fh : S → (Fin d → ℝ) → ℝ}
    (hfh : ∀ θ ∈ P, fh θ = hist xlo w0 (leaves θ)
      (fun l => (count θ l : ℝ) / ((n' : ℝ) * (volume (bookCell xlo w0 l)).toReal)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hdens : ∀ A : Set (Fin d → ℝ), MeasurableSet A → ∫ y in A, f y ∂volume = (μ A).toReal)
    {m : ℕ} (x : Fin m → Fin d → ℝ) {θ : S} (hθ : θ ∈ P) {𝒜 : Finset (Set (Fin d → ℝ))}
    (h𝒜 : 𝒜 ⊆ yatClass (yat fh) P) :
    devOn (fun A => |∫ y in A, fh θ y ∂volume - empMeas x A|) 𝒜
      ≤ (1 / 2) * err volume fh f θ + deltaP μ fh P x := by
  haveI : Nonempty {k // k ∈ P} := ⟨⟨θ, hθ⟩⟩
  have hp : ∀ i : {k // k ∈ P}, Measurable (onIdx fh P i) := by
    intro i
    show Measurable (fh i.1)
    rw [hfh i.1 i.2]
    exact ProveDog.RegularPaving.CellIntegral.measurable_hist _ _
  have hpi : ∀ i : {k // k ∈ P}, Integrable (onIdx fh P i) volume := by
    intro i
    show Integrable (fh i.1) volume
    rw [hfh i.1 i.2]
    exact ProveDog.RegularPaving.CellIntegral.integrable_hist _ _
  have huniv : MeasurableSet (Set.univ : Set (Fin d → ℝ)) := by
    first
    | exact MeasurableSet.univ
    | simp
  have hf1 : ∫ y, f y ∂volume = 1 := by
    have h := hdens Set.univ huniv
    first
    | (rw [setIntegral_univ, measure_univ] at h
       exact h.trans ENNReal.toReal_one)
    | (rw [Measure.restrict_univ, measure_univ] at h
       exact h)
    | simpa using h
  have hmass : ∀ i : {k // k ∈ P}, ∫ y, onIdx fh P i y ∂volume = ∫ y, f y ∂volume := by
    intro i
    rw [hf1]
    show ∫ y, fh i.1 y ∂volume = 1
    rw [hfh i.1 i.2]
    exact ProveDog.RegularPaving.CellIntegral.integral_hist_eq_one hw (leaves i.1) (count i.1) hn'
      (hcount i.1 i.2)
  -- the class step: a subclass of `A_P` gives a smaller score
  have h1 : devOn (fun A => |∫ y in A, fh θ y ∂volume - empMeas x A|) 𝒜
      ≤ devOn (fun A => |∫ y in A, fh θ y ∂volume - empMeas x A|) (yatClass (yat fh) P) :=
    ProveDog.DecisionTheory.L1MDE.OneDelta.devOn_mono
      (d := fun A => |∫ y in A, fh θ y ∂volume - empMeas x A|) (fun A => abs_nonneg _) h𝒜
  -- the score over `A_P` is OracleDensity's deviation of the candidate `θ` on the index `{k // k ∈ P}`
  have h2 : devOn (fun A => |∫ y in A, fh θ y ∂volume - empMeas x A|) (yatClass (yat fh) P)
      = ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh P) (empMeas x) volume
          (onIdx fh P ⟨θ, hθ⟩) :=
    (ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.dev_eq_score volume fh P x θ hθ).symm
  -- Lem-Arc (iv): the candidate's deviation is at most half its error plus the truth's deviation
  have h3 : ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh P) (empMeas x) volume
        (onIdx fh P ⟨θ, hθ⟩)
      ≤ (1 / 2) * err volume fh f θ
        + ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh P) (empMeas x) volume f :=
    ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le_half_err (onIdx fh P) (empMeas x) f hp hpi hf hmass
      ⟨θ, hθ⟩
  -- the truth's deviation over `A_P` is at most `Δ_P` (through the density)
  have h4 : ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh P) (empMeas x) volume f
      ≤ deltaP μ fh P x := by
    apply ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le
    intro i j
    show |∫ y in ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh P) i j, f y ∂volume
        - empMeas x (ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh P) i j)|
        ≤ deltaP μ fh P x
    rw [hdens _ (ProveDog.DecisionTheory.MinDistance.OracleDensity.measurableSet_yset (onIdx fh P) hp i j),
      abs_sub_comm]
    exact ProveDog.DecisionTheory.L1MDE.OneDelta.le_devOn
      (fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x)
      (ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.yset_mem_yatClass fh i j)
  linarith

/-- **Thm-Certified (the gap search), as written.** Assume the conditions on the run: under (T) the backtrack step is
the function `next`; `P` is the book's path `θ_0, ..., θ_H` from `s0 = s*` (`θ_t = next^[t] s0`: `hP`, `hPH`); its
states have the book's histograms `fh θ` on the cells of `R^d` (counts summing to `n' > 0`); `μ` is a probability
measure with density `f`; the `m = φn` validation points `x` are i.i.d. from `μ`; `Δbar` is fixed given the training
points. The training sample enters only through `xlo, w0, next, s0, H, P, leaves, count, n', fh, Δbar`, all universally
quantified ("conditionally on the training points": for every training sample).
(a) On Prop-OneDelta's event `E = {Δ_P <= Δbar}`: for EVERY choice, made after seeing `x`, of
- the indices `U` of the scored states (`0, H ∈ U`),
- the estimate `θhat`, a minimum distance estimate over the scored states with the Yatracos class of `U`,
- the classes `cls u ⊆ A_P` of the scores `Δ_u` (any class over which `θ_u` was scored, e.g. a round's), and
- `ξ >= 0`, `ε0 >= 0`,
if every gap of `U` is settled (`½ arc_J <= max (ξ (Δ_u + Δ_{u'} - 2 Δbar - ½ arc_J)) ε0` for consecutive `u < u'` of
`U` with a state between them), then `∫|f_θhat - f| <= 3 (1 + ξ) ∫|f_θ - f| + 3 ε0 + 4 Δbar` for every `θ ∈ P`.
(b) `P(E^c) <= |P|^2 • 2 e^{-2 φn Δbar^2}`. -/
theorem thm_certified_book [DecidableEq (Set (Fin d → ℝ))] (xlo w0 : Fin d → ℝ) (hw : ∀ i, 0 < w0 i)
    {S : Type*} [DecidableEq S] (next : S → S) (s0 : S) (H : ℕ) (P : Finset S)
    (hP : ∀ s, OnPath next s0 s → s ∈ P) (hPH : ∀ θ ∈ P, ∃ t ≤ H, next^[t] s0 = θ)
    (leaves : S → Finset (List Bool)) (count : S → List Bool → ℕ) {n' : ℕ} (hn' : 0 < n')
    (hcount : ∀ θ ∈ P, ∑ l ∈ leaves θ, count θ l = n') (fh : S → (Fin d → ℝ) → ℝ)
    (hfh : ∀ θ ∈ P, fh θ = hist xlo w0 (leaves θ)
      (fun l => (count θ l : ℝ) / ((n' : ℝ) * (volume (bookCell xlo w0 l)).toReal)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (f : (Fin d → ℝ) → ℝ) (hf : Integrable f volume)
    (hdens : ∀ A : Set (Fin d → ℝ), MeasurableSet A → ∫ y in A, f y ∂volume = (μ A).toReal)
    {m : ℕ} (hm : 0 < m) (Δbar : ℝ) (hΔbar : 0 ≤ Δbar) :
    -- (a) on the event `E = {Δ_P <= Δbar}`, for every rule chosen after seeing `x`
    (∀ x : Fin m → Fin d → ℝ, deltaP μ fh P x ≤ Δbar →
      ∀ (U : Finset ℕ) (θhat : S) (cls : ℕ → Finset (Set (Fin d → ℝ))) (ξ ε0 : ℝ),
        0 ≤ ξ → 0 ≤ ε0 → 0 ∈ U → H ∈ U →
        (∀ u ∈ U, cls u ⊆ yatClass (yat fh) P) →
        θhat ∈ U.image (fun t => next^[t] s0) →
        (∀ θ ∈ U.image (fun t => next^[t] s0),
          score volume fh (U.image (fun t => next^[t] s0)) x θhat
            ≤ score volume fh (U.image (fun t => next^[t] s0)) x θ) →
        (∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
          arc (fun i => ∫ y, |fh (next^[i] s0) y - fh (next^[i + 1] s0) y| ∂volume) s s' / 2
            ≤ max (ξ * (devOn (fun A => |∫ y in A, fh (next^[s] s0) y ∂volume - empMeas x A|) (cls s)
                + devOn (fun A => |∫ y in A, fh (next^[s'] s0) y ∂volume - empMeas x A|) (cls s')
                - 2 * Δbar
                - arc (fun i => ∫ y, |fh (next^[i] s0) y - fh (next^[i + 1] s0) y| ∂volume) s s' / 2))
              ε0) →
        ∀ θ ∈ P, err volume fh f θhat ≤ 3 * (1 + ξ) * err volume fh f θ + 3 * ε0 + 4 * Δbar) ∧
    -- (b) the tail of the event `E`
    (Measure.pi fun _ : Fin m => μ) {x : Fin m → Fin d → ℝ | deltaP μ fh P x ≤ Δbar}ᶜ
      ≤ (P.card ^ 2) • ENNReal.ofReal (2 * Real.exp (-2 * m * Δbar ^ 2)) := by
  refine ⟨?_, (ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.prop_oneDelta_book xlo w0 hw next s0 P hP
    leaves count hn' hcount fh hfh μ f hf hdens hm).2.2.2.1 Δbar hΔbar⟩
  intro x hE U θhat cls ξ ε0 hξ hε h0 hH hcls hθmem hsel hsettled θ hθP
  have hiter : ∀ t, next^[t] s0 ∈ P := fun t => hP (next^[t] s0) ⟨t, rfl⟩
  have hUP : U.image (fun t => next^[t] s0) ⊆ P := by
    intro θ' hθ'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hθ'
    exact hiter t
  -- `hstep`: the `L1` triangle inequality along the path
  have hstep : ∀ i, |err volume fh f (next^[i] s0) - err volume fh f (next^[i + 1] s0)|
      ≤ ∫ y, |fh (next^[i] s0) y - fh (next^[i + 1] s0) y| ∂volume :=
    fun i => path_err_step hfh hf (hiter i) (hiter (i + 1))
  have herr : ∀ t, 0 ≤ err volume fh f (next^[t] s0) := by
    intro t
    show 0 ≤ ∫ y, |fh (next^[t] s0) y - f y| ∂volume
    first
    | exact integral_nonneg fun y => abs_nonneg _
    | exact integral_nonneg_of_ae (ae_of_all _ fun y => abs_nonneg _)
  -- `hscore`: Lem-Arc (iv) on `E`, with the class step
  have hscore : ∀ s ∈ U,
      2 * (devOn (fun A => |∫ y in A, fh (next^[s] s0) y ∂volume - empMeas x A|) (cls s) - Δbar)
        ≤ err volume fh f (next^[s] s0) := by
    intro s hs
    have h := class_score_le hw hn' hcount hfh μ hf hdens x (hiter s) (hcls s hs)
    linarith
  -- `horacle`: Thm-Oracle over the scored states with `4 Δ_P` (OneDeltaTheorem's `round_le`), on `E`
  have horacle : ∀ u ∈ U, err volume fh f θhat ≤ 3 * err volume fh f (next^[u] s0) + 4 * Δbar := by
    intro u hu
    have hmem : next^[u] s0 ∈ U.image (fun t => next^[t] s0) := by
      first
      | exact Finset.mem_image_of_mem (fun t => next^[t] s0) hu
      | exact Finset.mem_image.2 ⟨u, hu, rfl⟩
    have h := ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.round_le hw hn' hcount hfh μ hf hdens x hUP hθmem
      hsel (next^[u] s0) hmem
    linarith
  -- every state of `P` is some `θ_t`, `t <= H`; CertifiedSearch's `thm_certified` at `t`
  obtain ⟨t, ht, rfl⟩ := hPH θ hθP
  exact ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified (fun t => err volume fh f (next^[t] s0))
    (fun i => ∫ y, |fh (next^[i] s0) y - fh (next^[i + 1] s0) y| ∂volume)
    (fun u => devOn (fun A => |∫ y in A, fh (next^[u] s0) y ∂volume - empMeas x A|) (cls u))
    hstep herr ξ ε0 Δbar (err volume fh f θhat) hξ hε H U h0 hH hscore hsettled horacle t ht

end ProveDog.DecisionTheory.L1MDE.CertifiedTheorem

#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedTheorem.path_err_step
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedTheorem.class_score_le
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedTheorem.thm_certified_book
