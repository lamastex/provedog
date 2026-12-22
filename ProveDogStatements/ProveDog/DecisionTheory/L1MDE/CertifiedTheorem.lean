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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Image

/-!
# Thm-Certified (the gap search) as written, on the book's histograms: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem. This is the `ProveDogStatements` layer: every theorem
of the proof module, with the SAME name and statement and a `sorry` body. The module has no definition, so it has no
Defs layer of its own: this file imports only the Defs layers of OneDeltaTheorem (`yat`, `onIdx`, `empMeas`, `err`,
`score`, `deltaP`), OneDelta (`OnPath`, `yatClass`, `devOn`), CertifiedSearch (`arc`), Locate (`bookCell`) and
CellIntegral (`hist`), and Mathlib, never a proof module, and it is never imported together with the proof module. It is
its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. Its Mathlib imports are the proof module's, less its tactic file, so each statement elaborates
here as it does there.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem` of the v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.CertifiedTheorem`). No theorem sits in a Defs layer, so all three are here.
The statements are those of the v4.32 development, unchanged: none names a declaration that moved with its module except
through the `open` lines. The `variable` line and the `open` lines are part of the statements and are kept; OneDelta and
CertifiedSearch are opened at their new namespaces, `ProveDog.DecisionTheory.L1MDE.OneDelta` and
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch` (the source opened ProveDog's v4.32 development modules `L1MDE.OneDelta`
and `L1MDE.CertifiedSearch`), OneDeltaTheorem, Locate and CellIntegral at their unchanged namespaces, and each selective
`open` names only the definitions among the source's names (`OnPath`, `yatClass`, `devOn`; `arc`; `yat`, `onIdx`,
`empMeas`, `err`, `score`, `deltaP`; `bookCell`; `hist`), since the theorems the source also opened live in the proof
modules, which this layer never imports, and no statement names them. No statement names a declaration of OracleDensity
or OneDeltaTail, so neither Defs layer is imported.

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
  sorry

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
  sorry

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
  sorry

end ProveDog.DecisionTheory.L1MDE.CertifiedTheorem
