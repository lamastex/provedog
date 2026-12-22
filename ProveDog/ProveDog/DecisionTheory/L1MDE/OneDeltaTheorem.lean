/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
public import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
public import ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDog.ProveDog.RegularPaving.Locate
public import ProveDog.ProveDog.RegularPaving.CellIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Prop-OneDelta as written, on the book's histograms: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem. Of the three layers (definitions, statements, proofs), this is the proof layer. The six
definitions (`yat`, `onIdx`, `empMeas`, `err`, `score`, `deltaP`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`, and each theorem below is stated, with the same name, the
same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`, which this module never imports. It imports the Defs
layers of OneDeltaTheorem, OneDelta (`OnPath`, `yatClass`, `devOn`), OneDeltaTail (`empDev`), OneDeltaMean,
OracleDensity (`yset`, `dev`), EmpiricalHoeffding (`cnt`, under `empMeas` and `empDev`), Locate (`bookCell`) and
CellIntegral (`hist`); the proof modules of OneDelta (for `onPath_start`, `candidates_onPath`, `card_yatClass_le`,
`le_devOn`, `round_dev_le`), OneDeltaTail (for `tail_hoeffding`), OneDeltaMean (for `expect_le`), OracleDensity (for
`measurableSet_yset`, `gap_le_dev`, `dev_le`, `oracle`) and CellIntegral (for `measurable_hist`, `integrable_hist`,
`integral_hist_eq_one`), cited under their frozen Statements names, never re-proved; the proof modules of
EmpiricalHoeffding and Locate (the source's own imports; no theorem of theirs is cited); the Statements layer's seven
Mathlib files; and one tactic file, `Mathlib.Tactic.Linarith` (`round_le`'s last step, as the source).

THE MODEL (the v4.32 module's, kept unchanged).
- The cells are CellIntegral's book cells `bookCell xlo w0 l` on `R^d` (root box with lower corner `xlo`, positive
  widths `w0`). A state `θ : S` has leaves `leaves θ` and training counts `count θ`; its histogram `fh θ` is
  CellIntegral's `hist` with the book's density `#(l) / (n' vol(x_l))` (Dfn-MRP), the counts summing to `n'` (`hfh`,
  `hcount`, for the states of `P`). So each `fh θ` is measurable, integrable and integrates to `1`.
- The path: under (T) the backtrack step is a function `next : S → S`; `P` is a finite set of states containing the
  backtrack path from `s0 = s*` (`hP`: every `OnPath next s0 s` is in `P`; the book's `P` is the path itself).
- The training sample enters ONLY through the parameters `next, s0, P, leaves, count, n', fh`, all universally
  quantified. The validation sample is `x : Fin m → R^d`, `m = φn`, under `Measure.pi fun _ => μ` (i.i.d. from `μ`);
  `μ` is a probability measure with density `f` w.r.t. Lebesgue measure (`hf`, `hdens`).
- `yat fh θ θ' = {f_θ > f_θ'}` (OracleDensity's `yset`), `A_P = yatClass (yat fh) P` (OneDelta), and
  `Δ_P = deltaP μ fh P x = max_{A ∈ A_P} |μ_{φn}(A) - μ(A)|`. A round scores `Θ ⊆ P` with exact scores; its MDE is any
  minimiser of the score over `Θ`; a RULE is a pair of functions `Θ r x`, `θhat r x` of the round and the sample.
DEPARTURES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
- `P` is any finite set containing the path (the book's `P` is the path); `|P|` is the number of distinct states.
- (2) is `|A_P| <= |P|^2`, not `|P|(|P| - 1)`: the class includes the diagonal pairs (the empty set).
- (4) is stated for `Δbar >= 0` (the book: `t > 0`), in OneDeltaTail's form `|P|^2 • ofReal (2 exp (-2 m Δbar^2))`.
- "θ_r the minimum distance estimate" is ANY minimiser of the score (any tie-break), and "3 min_{θ ∈ Θ_r}" is "for
  every `θ ∈ Θ_r`" (the same, `Θ_r` finite and nonempty).
- `Set (Fin d → ℝ)` carries a `DecidableEq` instance argument (OneDelta's `yatClass` is a `Finset.image`).
Not here: the floating-point term `2 ε_fp` (exact scores); (T) itself; the Fubini reading "conditionally on the training
points" (the training data are parameters).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/OneDeltaTheorem.lean` (namespace
`ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`, unchanged), with `IasCert.L1MDE.OneDelta`, `IasCert.L1MDE.OneDeltaTail`, `IasCert.L1MDE.OneDeltaMean`,
`IasCert.L1MDE.OracleDensity` and `ProveDog.DecisionTheory.VC.EmpiricalHoeffding` read as the release's
`ProveDog.DecisionTheory.L1MDE.OneDelta`, `.OneDeltaTail`, `.OneDeltaMean`,
`ProveDog.DecisionTheory.MinDistance.OracleDensity` and `ProveDog.DecisionTheory.VC.EmpiricalHoeffding`, every cited
theorem written by its full release name where the source wrote its `IasCert.L1MDE.*` name. The four theorems are in
the Statements' order, with its sections, `variable` lines and statements. Every hypothesis is the statement's own;
there is no private helper. Where a proof departs from the source's:
- The six definitions moved to the Defs layer; this module defines nothing. The four `#print axioms` lines stay after
  `end`, by full name.
- OPEN: this module keeps the Statements' four `open` lines exactly, and ADDS two selective `open` lines (not in the
  Statements, whose theorems name none of these) for OneDelta's `onPath_start`, `candidates_onPath`,
  `card_yatClass_le`, `le_devOn`, `round_dev_le` and CellIntegral's `measurable_hist`, `integrable_hist`,
  `integral_hist_eq_one`, so they are cited unqualified exactly as the source's own `open` lines already do.
- `yset_mem_yatClass`: the source's term becomes a tactic `first`: the source's term, then the same term after
  `unfold yatClass`.
- `dev_eq_score`: the source's `unfold score IasCert.L1MDE.OneDelta.devOn` / `rw [dif_pos hne]` (now the release's
  `devOn`) is kept first, against a `show` of the unfolded score; the membership step (`Finset.mem_image.1`,
  `Finset.mem_product.1` on `yatClass`) is kept first, against the same steps after `unfold yatClass at hA`.
- `round_le`'s `hf1`: the source's inline `MeasurableSet.univ` becomes a `have` (`hU`, against `simp`), and the source's
  `rw [setIntegral_univ, measure_univ] at h` / `h.trans ENNReal.toReal_one` is kept first, against
  `Measure.restrict_univ` in place of `setIntegral_univ`, then `simpa using h`.
- `prop_oneDelta_book`'s `hyat`: the membership step as in `dev_eq_score` (the source's first, then after
  `unfold yatClass at hA`); clause (4)'s `hset`: the source's `simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]`
  (now closed by `done`) against a direct two-way proof by `not_le`; clause (4)'s `rw [hset]` with the source's `exact`
  kept first, against `le_of_eq (congrArg _ hset)` composed with the same `tail_hoeffding` by `.trans`.
- Every other step is the source's own, read against the release OneDelta, OneDeltaTail, OneDeltaMean, OracleDensity
  and CellIntegral Statements' signatures (their statements unchanged by the move).
Outside names: `Finset.sup'_le` (OracleDensity, Aspect), `dif_pos` (OneDelta), `le_antisymm` (Depth, GapRounds),
`abs_sub_comm` (CertifiedSearch), `abs_nonneg` (ScheffeFinite, OneDeltaMean), `measure_univ` (EmpiricalHoeffding),
`Finset.mem_image` (Depth, GapRounds), `Finset.mem_product` (LugosiNobel), `Set.mem_compl_iff`, `Set.mem_setOf_eq`,
`not_le` (Inequality), `haveI` (Numbers), `linarith` (OneDelta) are used by green release modules;
`setIntegral_univ`, `ENNReal.toReal_one` and `MeasurableSet.univ` only by the v4.32 source, and `Measure.restrict_univ`
only at the v4.32 Mathlib: each sits in a `first` with an alternative after it that names none of them.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem

open MeasureTheory
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath yatClass devOn)
open ProveDog.RegularPaving.Locate (bookCell)
open ProveDog.RegularPaving.CellIntegral (hist)

open ProveDog.DecisionTheory.L1MDE.OneDelta (onPath_start candidates_onPath card_yatClass_le le_devOn
  round_dev_le)
open ProveDog.RegularPaving.CellIntegral (measurable_hist integrable_hist integral_hist_eq_one)

/-! ### The book's objects on a family of state histograms -/

section Generic

variable {X : Type*} [MeasurableSpace X] {S : Type*}

/-- A Yatracos set of OracleDensity's index `{θ // θ ∈ Θ}` lies in OneDelta's Yatracos class of `Θ`. -/
theorem yset_mem_yatClass [DecidableEq (Set X)] (fh : S → X → ℝ) {Θ : Finset S} [Nonempty {θ // θ ∈ Θ}]
    (i j : {θ // θ ∈ Θ}) :
    ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh Θ) i j ∈ yatClass (yat fh) Θ := by
  first
  | exact Finset.mem_image.2 ⟨(i.1, j.1), Finset.mem_product.2 ⟨i.2, j.2⟩, rfl⟩
  | (unfold ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass
     exact Finset.mem_image.2 ⟨(i.1, j.1), Finset.mem_product.2 ⟨i.2, j.2⟩, rfl⟩)

/-- OracleDensity's deviation of the candidate `θ ∈ Θ` (over the Yatracos class of the index `{θ // θ ∈ Θ}`) is the
round's score of `θ` (over OneDelta's Yatracos class of `Θ`): the same maximum over the same sets. -/
theorem dev_eq_score [DecidableEq (Set X)] (ν : Measure X) (fh : S → X → ℝ) (Θ : Finset S)
    [Nonempty {θ // θ ∈ Θ}] {m : ℕ} (x : Fin m → X) (θ : S) (hθ : θ ∈ Θ) :
    ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) ν (onIdx fh Θ ⟨θ, hθ⟩)
      = score ν fh Θ x θ := by
  have hne : (yatClass (yat fh) Θ).Nonempty := ⟨_, yset_mem_yatClass fh ⟨θ, hθ⟩ ⟨θ, hθ⟩⟩
  apply le_antisymm
  · apply ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le
    intro i j
    exact le_devOn (fun A => |∫ y in A, fh θ y ∂ν - empMeas x A|) (yset_mem_yatClass fh i j)
  · first
    | (unfold score ProveDog.DecisionTheory.L1MDE.OneDelta.devOn
       rw [dif_pos hne])
    | (show devOn (fun A => |∫ y in A, fh θ y ∂ν - empMeas x A|) (yatClass (yat fh) Θ) ≤ _
       unfold ProveDog.DecisionTheory.L1MDE.OneDelta.devOn
       rw [dif_pos hne])
    refine Finset.sup'_le hne _ (fun A hA => ?_)
    first
    | (obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hA
       obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
       exact ProveDog.DecisionTheory.MinDistance.OracleDensity.gap_le_dev (onIdx fh Θ) (empMeas x) ν
         (onIdx fh Θ ⟨θ, hθ⟩) ⟨a, ha⟩ ⟨b, hb⟩)
    | (unfold ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass at hA
       obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hA
       obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
       exact ProveDog.DecisionTheory.MinDistance.OracleDensity.gap_le_dev (onIdx fh Θ) (empMeas x) ν
         (onIdx fh Θ ⟨θ, hθ⟩) ⟨a, ha⟩ ⟨b, hb⟩)

end Generic

/-! ### Prop-OneDelta on the book's histograms -/

section Book

variable {d : ℕ} [NeZero d]

/-- **Clause (3) for one round.** Let the states of `P` have the book's histograms, `μ` the density `f`, and let a
round score any nonempty `Θ ⊆ P` (chosen by any rule, possibly from the validation sample `x`), with `θhat` a minimiser
of the score over `Θ`. Then `∫|f_θhat - f| <= 3 ∫|f_θ - f| + 4 Δ_P` for every `θ ∈ Θ`: OracleDensity's `oracle` gives
`4 Δ` with `Δ` the truth's deviation over `A_Θ`, which is at most `Δ_P` since `A_Θ ⊆ A_P` (`round_dev_le`). -/
theorem round_le [DecidableEq (Set (Fin d → ℝ))] {xlo w0 : Fin d → ℝ} (hw : ∀ i, 0 < w0 i) {S : Type*}
    {P : Finset S} {leaves : S → Finset (List Bool)} {count : S → List Bool → ℕ} {n' : ℕ} (hn' : 0 < n')
    (hcount : ∀ θ ∈ P, ∑ l ∈ leaves θ, count θ l = n') {fh : S → (Fin d → ℝ) → ℝ}
    (hfh : ∀ θ ∈ P, fh θ = hist xlo w0 (leaves θ)
      (fun l => (count θ l : ℝ) / ((n' : ℝ) * (volume (bookCell xlo w0 l)).toReal)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hdens : ∀ A : Set (Fin d → ℝ), MeasurableSet A → ∫ y in A, f y ∂volume = (μ A).toReal)
    {m : ℕ} (x : Fin m → Fin d → ℝ) {Θ : Finset S} (hΘ : Θ ⊆ P) {θhat : S} (hθhat : θhat ∈ Θ)
    (hsel : ∀ θ ∈ Θ, score volume fh Θ x θhat ≤ score volume fh Θ x θ) :
    ∀ θ ∈ Θ, err volume fh f θhat ≤ 3 * err volume fh f θ + 4 * deltaP μ fh P x := by
  intro θ hθ
  haveI : Nonempty {k // k ∈ Θ} := ⟨⟨θhat, hθhat⟩⟩
  have hp : ∀ i : {k // k ∈ Θ}, Measurable (onIdx fh Θ i) := by
    intro i
    show Measurable (fh i.1)
    rw [hfh i.1 (hΘ i.2)]
    exact measurable_hist _ _
  have hpi : ∀ i : {k // k ∈ Θ}, Integrable (onIdx fh Θ i) volume := by
    intro i
    show Integrable (fh i.1) volume
    rw [hfh i.1 (hΘ i.2)]
    exact integrable_hist _ _
  have hf1 : ∫ y, f y ∂volume = 1 := by
    have hU : MeasurableSet (Set.univ : Set (Fin d → ℝ)) := by
      first
      | exact MeasurableSet.univ
      | simp
    have h := hdens Set.univ hU
    first
    | (rw [setIntegral_univ, measure_univ] at h
       exact h.trans ENNReal.toReal_one)
    | (rw [Measure.restrict_univ, measure_univ] at h
       exact h.trans ENNReal.toReal_one)
    | simpa using h
  have hmass : ∀ i : {k // k ∈ Θ}, ∫ y, onIdx fh Θ i y ∂volume = ∫ y, f y ∂volume := by
    intro i
    rw [hf1]
    show ∫ y, fh i.1 y ∂volume = 1
    rw [hfh i.1 (hΘ i.2)]
    exact integral_hist_eq_one hw (leaves i.1) (count i.1) hn' (hcount i.1 (hΘ i.2))
  have hsel' : ∀ k : {k // k ∈ Θ},
      ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) volume
          (onIdx fh Θ ⟨θhat, hθhat⟩)
        ≤ ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) volume (onIdx fh Θ k) := by
    rintro ⟨θ', hθ'⟩
    rw [dev_eq_score volume fh Θ x θhat hθhat, dev_eq_score volume fh Θ x θ' hθ']
    exact hsel θ' hθ'
  -- the truth's deviation over `A_Θ` is at most `Δ_P` (proof step 3: `A_Θ ⊆ A_P`)
  have hΔ : ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) volume f
      ≤ deltaP μ fh P x := by
    have hΘdev : ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) volume f
        ≤ devOn (fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x) (yatClass (yat fh) Θ) := by
      apply ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le
      intro i j
      show |∫ y in ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh Θ) i j, f y ∂volume
          - empMeas x (ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh Θ) i j)|
        ≤ devOn (fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x) (yatClass (yat fh) Θ)
      rw [hdens _ (ProveDog.DecisionTheory.MinDistance.OracleDensity.measurableSet_yset (onIdx fh Θ) hp i j),
        abs_sub_comm]
      exact le_devOn (fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x) (yset_mem_yatClass fh i j)
    exact hΘdev.trans (round_dev_le (yat fh) (d := fun A => ProveDog.DecisionTheory.L1MDE.OneDeltaTail.empDev μ A x)
      (fun A => abs_nonneg _) hΘ)
  have h1 := ProveDog.DecisionTheory.MinDistance.OracleDensity.oracle (onIdx fh Θ) f (empMeas x) hp hpi hf hmass
    ⟨θhat, hθhat⟩ hsel' ⟨θ, hθ⟩
  calc err volume fh f θhat
      ≤ 3 * err volume fh f θ
          + 4 * ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) volume f := h1
    _ ≤ 3 * err volume fh f θ + 4 * deltaP μ fh P x := by linarith [hΔ]

/-- **Prop-OneDelta (one deviation for every round), as written.** Assume the conditions on the run: under (T) the
backtrack step is the function `next`; `P` is a finite set containing the backtrack path from `s0` (the book's `P`); the
states of `P` have the book's histograms `fh θ` on the cells of `R^d` (counts summing to `n' > 0`); `μ` is a
probability measure with density `f`; the `m = φn > 0` validation points are i.i.d. from `μ`. The training sample
enters only through `next, s0, P, leaves, count, n', fh`. Then:
1. every state any round scores lies in `P`, when each round restarts from an iterate of the previous round's start;
2. the Yatracos class `A_P` of the states of `P` has at most `|P|^2` sets;
3. for EVERY rule choosing the scored states `Θ r x ⊆ P` and a minimum distance estimate `θhat r x` over them, both
   possibly from the validation points `x`, and for every round `r`,
   `∫|f_{θ_r} - f| <= 3 ∫|f_θ - f| + 4 Δ_P` for every `θ ∈ Θ_r`, with the same `Δ_P` in every round;
4. with the single event `E = {Δ_P <= Δbar}` over `A_P`, `P(E^c) <= |P|^2 • 2 e^{-2 φn Δbar^2}` for every `Δbar >= 0`;
5. `E Δ_P <= sqrt(log(2 |P|^2) / (2 φn))`.
No measurability hypothesis remains: the Yatracos sets are measurable by `measurableSet_yset` on `measurable_hist`. -/
theorem prop_oneDelta_book [DecidableEq (Set (Fin d → ℝ))] (xlo w0 : Fin d → ℝ) (hw : ∀ i, 0 < w0 i)
    {S : Type*} (next : S → S) (s0 : S) (P : Finset S) (hP : ∀ s, OnPath next s0 s → s ∈ P)
    (leaves : S → Finset (List Bool)) (count : S → List Bool → ℕ) {n' : ℕ} (hn' : 0 < n')
    (hcount : ∀ θ ∈ P, ∑ l ∈ leaves θ, count θ l = n') (fh : S → (Fin d → ℝ) → ℝ)
    (hfh : ∀ θ ∈ P, fh θ = hist xlo w0 (leaves θ)
      (fun l => (count θ l : ℝ) / ((n' : ℝ) * (volume (bookCell xlo w0 l)).toReal)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (f : (Fin d → ℝ) → ℝ) (hf : Integrable f volume)
    (hdens : ∀ A : Set (Fin d → ℝ), MeasurableSet A → ∫ y in A, f y ∂volume = (μ A).toReal)
    {m : ℕ} (hm : 0 < m) :
    -- (1) one path
    (∀ start : ℕ → S, start 0 = s0 → (∀ r, ∃ j, start (r + 1) = next^[j] (start r)) →
        ∀ r j, next^[j] (start r) ∈ P) ∧
    -- (2) a fixed class of at most `|P|^2` sets
    (yatClass (yat fh) P).card ≤ P.card ^ 2 ∧
    -- (3) the inequality in every round, for any rule
    (∀ (Θ : ℕ → (Fin m → Fin d → ℝ) → Finset S) (θhat : ℕ → (Fin m → Fin d → ℝ) → S),
        (∀ r x, Θ r x ⊆ P) → (∀ r x, θhat r x ∈ Θ r x) →
        (∀ r x, ∀ θ ∈ Θ r x, score volume fh (Θ r x) x (θhat r x) ≤ score volume fh (Θ r x) x θ) →
        ∀ r x, ∀ θ ∈ Θ r x,
          err volume fh f (θhat r x) ≤ 3 * err volume fh f θ + 4 * deltaP μ fh P x) ∧
    -- (4) the tail: the event `E = {Δ_P <= Δbar}`
    (∀ Δbar : ℝ, 0 ≤ Δbar →
        (Measure.pi fun _ : Fin m => μ) {x : Fin m → Fin d → ℝ | deltaP μ fh P x ≤ Δbar}ᶜ
          ≤ (P.card ^ 2) • ENNReal.ofReal (2 * Real.exp (-2 * m * Δbar ^ 2))) ∧
    -- (5) the mean
    ∫ x, deltaP μ fh P x ∂(Measure.pi fun _ : Fin m => μ)
      ≤ Real.sqrt (Real.log (2 * P.card ^ 2) / (2 * m)) := by
  have hs0 : s0 ∈ P := hP s0 (onPath_start next s0)
  have hPne : P.Nonempty := ⟨s0, hs0⟩
  haveI : Nonempty {θ // θ ∈ P} := ⟨⟨s0, hs0⟩⟩
  have hpP : ∀ i : {θ // θ ∈ P}, Measurable (onIdx fh P i) := by
    intro i
    show Measurable (fh i.1)
    rw [hfh i.1 i.2]
    exact measurable_hist _ _
  -- the Yatracos sets of `P` are measurable: `measurableSet_yset` on the measurable histograms
  have hyat : ∀ A ∈ yatClass (yat fh) P, MeasurableSet A := by
    intro A hA
    first
    | (obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hA
       obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
       exact ProveDog.DecisionTheory.MinDistance.OracleDensity.measurableSet_yset (onIdx fh P) hpP ⟨a, ha⟩
         ⟨b, hb⟩)
    | (unfold ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass at hA
       obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hA
       obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
       exact ProveDog.DecisionTheory.MinDistance.OracleDensity.measurableSet_yset (onIdx fh P) hpP ⟨a, ha⟩
         ⟨b, hb⟩)
  refine ⟨fun start h0 hstep r j => hP _ (candidates_onPath next s0 start h0 hstep r j),
    card_yatClass_le (yat fh) P, ?_, ?_, ?_⟩
  · intro Θ θhat hΘP hmem hsel r x θ hθ
    exact round_le hw hn' hcount hfh μ hf hdens x (hΘP r x) (hmem r x) (hsel r x) θ hθ
  · intro Δbar hΔbar
    have hset : {x : Fin m → Fin d → ℝ | deltaP μ fh P x ≤ Δbar}ᶜ
        = {x : Fin m → Fin d → ℝ | Δbar < deltaP μ fh P x} := by
      ext x
      first
      | (simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]; done)
      | (constructor
         · intro h
           have h' : ¬ deltaP μ fh P x ≤ Δbar := h
           show Δbar < deltaP μ fh P x
           exact not_le.1 h'
         · intro h
           show ¬ deltaP μ fh P x ≤ Δbar
           exact not_le.2 h)
    first
    | (rw [hset]
       exact ProveDog.DecisionTheory.L1MDE.OneDeltaTail.tail_hoeffding μ (yat fh) (fun A => A) P hyat hm hΔbar)
    | exact (le_of_eq (congrArg (fun s => (Measure.pi fun _ : Fin m => μ) s) hset)).trans
        (ProveDog.DecisionTheory.L1MDE.OneDeltaTail.tail_hoeffding μ (yat fh) (fun A => A) P hyat hm hΔbar)
  · exact ProveDog.DecisionTheory.L1MDE.OneDeltaMean.expect_le μ (yat fh) (fun A => A) P hPne hyat hm

end Book

end ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem

#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.yset_mem_yatClass
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.dev_eq_score
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.round_le
#print axioms ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem.prop_oneDelta_book
