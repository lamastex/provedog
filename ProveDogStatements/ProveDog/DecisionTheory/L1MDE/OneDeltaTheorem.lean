/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Prop-OneDelta as written, on the book's histograms: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem (the three layers: definitions, statements,
proofs). This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only Defs layers (its own, for `yat`, `onIdx`, `empMeas`, `err`, `score` and
`deltaP`; OneDelta's, for `OnPath` and `yatClass`; OracleDensity's, for `yset` and `dev`; Locate's, for `bookCell`;
CellIntegral's, for `hist`) and Mathlib, never a proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib imports are the proof module's, less its tactic file, so each
statement elaborates here as it does there.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem` of ProveDog's v4.32 development
(namespace unchanged, `ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem`). No theorem sits in the Defs layer, so all four
are here. The statements are the v4.32 statements, but for the names that moved with their modules: OracleDensity's
`yset` and `dev` (in the statements of `yset_mem_yatClass` and `dev_eq_score`) are written in full at their new home,
`ProveDog.DecisionTheory.MinDistance.OracleDensity` (the source wrote them in `L1MDE.OracleDensity`). The `variable`
lines and the `open` lines are part of the statements and are kept; OneDelta is opened at its new namespace,
`ProveDog.DecisionTheory.L1MDE.OneDelta` (the source opened `L1MDE.OneDelta`), and each selective `open` names only the
definitions among the source's names (`OnPath`, `yatClass`, `devOn`; `bookCell`; `hist`), since the theorems the source
also opened live in the proof modules, which this layer never imports, and no statement names them.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem

open MeasureTheory
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath yatClass devOn)
open ProveDog.RegularPaving.Locate (bookCell)
open ProveDog.RegularPaving.CellIntegral (hist)

/-! ### The book's objects on a family of state histograms -/

section Generic

variable {X : Type*} [MeasurableSpace X] {S : Type*}

/-- A Yatracos set of OracleDensity's index `{θ // θ ∈ Θ}` lies in OneDelta's Yatracos class of `Θ`. -/
theorem yset_mem_yatClass [DecidableEq (Set X)] (fh : S → X → ℝ) {Θ : Finset S} [Nonempty {θ // θ ∈ Θ}]
    (i j : {θ // θ ∈ Θ}) :
    ProveDog.DecisionTheory.MinDistance.OracleDensity.yset (onIdx fh Θ) i j ∈ yatClass (yat fh) Θ := by
  sorry

/-- OracleDensity's deviation of the candidate `θ ∈ Θ` (over the Yatracos class of the index `{θ // θ ∈ Θ}`) is the
round's score of `θ` (over OneDelta's Yatracos class of `Θ`): the same maximum over the same sets. -/
theorem dev_eq_score [DecidableEq (Set X)] (ν : Measure X) (fh : S → X → ℝ) (Θ : Finset S)
    [Nonempty {θ // θ ∈ Θ}] {m : ℕ} (x : Fin m → X) (θ : S) (hθ : θ ∈ Θ) :
    ProveDog.DecisionTheory.MinDistance.OracleDensity.dev (onIdx fh Θ) (empMeas x) ν (onIdx fh Θ ⟨θ, hθ⟩)
      = score ν fh Θ x θ := by
  sorry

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
  sorry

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
  sorry

end Book

end ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
