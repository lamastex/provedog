/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.Oracle
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Prop-OneDelta, one deviation for every round: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (its own, for `OnPath`, `yatClass` and `devOn`; the oracle
inequality's, `ProveDogDefs.ProveDog.DecisionTheory.MinDistance.Oracle`, for `dev`; and MinDistance's, for `L1`) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. Its Mathlib imports are the proof module's non-tactic Mathlib imports, so each statement elaborates here as it
does there.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OneDelta`, written after the proofs. The ten
theorems move from `L1MDE.OneDelta` to the namespace `ProveDog.DecisionTheory.L1MDE.OneDelta`; their statements are
otherwise the source's. `dev` (the oracle inequality's) and `L1` (MinDistance's) now sit in the namespaces
`ProveDog.DecisionTheory.MinDistance.Oracle` and `ProveDog.DecisionTheory.MinDistance`, which this file opens where
the source relied on the v4.32 development's shared `L1MDE` namespace and on the shared namespace
`ProveDog.DecisionTheory`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDelta

open Finset MeasureTheory
open ProveDog.DecisionTheory.MinDistance ProveDog.DecisionTheory.MinDistance.Oracle

/-! ### Under (T): the search stays on one path -/

section Path

variable {S : Type*}

/-- The start `s0` is a state of the path from `s0`: `OnPath next s0 s0`. -/
theorem onPath_start (next : S → S) (s0 : S) : OnPath next s0 s0 := by
  sorry

theorem onPath_iterate {next : S → S} {s0 s : S} (h : OnPath next s0 s) (j : ℕ) :
    OnPath next s0 (next^[j] s) := by
  sorry

/-- **Every candidate of every round is a state of the path.** Round `r` starts at `start r` and its candidates are
iterates of `start r`; the first round starts at `s*`, and each later round starts from a candidate of the round
before (the winner's finer neighbour). -/
theorem candidates_onPath (next : S → S) (s0 : S) (start : ℕ → S) (h0 : start 0 = s0)
    (hstep : ∀ r, ∃ j, start (r + 1) = next^[j] (start r)) :
    ∀ r j, OnPath next s0 (next^[j] (start r)) := by
  sorry

end Path

/-! ### The Yatracos class of a set of states, and its deviation -/

section Class

variable {S α : Type*} [DecidableEq α]

/-- The Yatracos class of `T` has at most `|T|^2` sets. -/
theorem card_yatClass_le (yat : S → S → α) (T : Finset S) : (yatClass yat T).card ≤ T.card ^ 2 := by
  sorry

/-- The Yatracos class is monotone: `T ⊆ U` gives `yatClass yat T ⊆ yatClass yat U`. -/
theorem yatClass_mono (yat : S → S → α) {T U : Finset S} (h : T ⊆ U) : yatClass yat T ⊆ yatClass yat U := by
  sorry

/-- For every set `A ∈ 𝒜`, `d A` is at most the deviation over the class: `d A ≤ devOn d 𝒜`. -/
theorem le_devOn (d : α → ℝ) {𝒜 : Finset α} {A : α} (hA : A ∈ 𝒜) : d A ≤ devOn d 𝒜 := by
  sorry

theorem devOn_mono {d : α → ℝ} (hd : ∀ A, 0 ≤ d A) {𝒜 ℬ : Finset α} (h : 𝒜 ⊆ ℬ) : devOn d 𝒜 ≤ devOn d ℬ := by
  sorry

/-- **One deviation for every round.** If the round's candidates `Θ` lie on the path `P`, the deviation over their
Yatracos class is at most `Δ_P`, the deviation over the Yatracos class of the whole path, whatever rule chose `Θ`. -/
theorem round_dev_le (yat : S → S → α) {d : α → ℝ} (hd : ∀ A, 0 ≤ d A) {Θ P : Finset S} (h : Θ ⊆ P) :
    devOn d (yatClass yat Θ) ≤ devOn d (yatClass yat P) := by
  sorry

end Class

/-! ### The oracle inequality in every round -/

/-- **The oracle inequality with `4 Δ_P` in every round.** The deterministic inequality of `oracle_finite` holds for
a round's candidates with `Δ_r`, the deviation over their own Yatracos class; since `Δ_r <= Δ_P`, it holds with
`Δ_P`. -/
theorem round_oracle {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] (p : ι → X → ℝ) (mu : X → ℝ)
    (err : ι → ℝ) (Δr ΔP : ℝ) (hle : Δr ≤ ΔP) (hmass : ∀ i j, ∑ x, p i x = ∑ x, p j x) (iHat : ι)
    (hsel : ∀ k, dev p mu iHat ≤ dev p mu k) (hdev : ∀ k, dev p mu k ≤ (1 / 2) * err k + Δr)
    (htri : ∀ j, err iHat ≤ err j + L1 (p iHat) (p j)) :
    ∀ j, err iHat ≤ 3 * err j + 4 * ΔP := by
  sorry

/-! ### The tail of `Δ_P` -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S α : Type*} [DecidableEq α]

/-- **The tail of `Δ_P`.** If, for each set of the path's Yatracos class, the deviation exceeds `ε` with probability
at most `B` (Hoeffding: `B = 2 exp(-2 φ n ε^2)` for the validation sample, given the training points), then
`Δ_P` exceeds `ε` with probability at most `|P|^2 B`. -/
theorem tail_le (yat : S → S → α) (P : Finset S) (d : α → Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (B : ENNReal)
    (hB : ∀ A ∈ yatClass yat P, μ {ω | ε < d A ω} ≤ B) :
    μ {ω | ε < devOn (fun A => d A ω) (yatClass yat P)} ≤ (P.card ^ 2) • B := by
  sorry

end Tail

end ProveDog.DecisionTheory.L1MDE.OneDelta
