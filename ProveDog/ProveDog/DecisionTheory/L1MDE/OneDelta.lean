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
public import ProveDog.ProveDog.DecisionTheory.MinDistance.Oracle
public import ProveDog.ProveDog.DecisionTheory.L1MDERate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Prop-OneDelta, one deviation for every round: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`OnPath`, `yatClass`, `devOn`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDelta`, which this module never imports. It imports the
Statements layer's own Defs layers (OneDelta's, for `OnPath`, `yatClass` and `devOn`; the oracle inequality's,
`ProveDogDefs.ProveDog.DecisionTheory.MinDistance.Oracle`, for `dev`; MinDistance's, for `L1`) and its five Mathlib
files; the proof modules of the oracle inequality (`oracle_finite`) and of L1MDERate (`max_dev_card_bound`; L1MDERate
has no Defs layer), for their frozen theorems, cited by their full names, never re-proved; and two Mathlib tactic
files, `Mathlib.Tactic.Linarith` (`round_oracle`) and `Mathlib.Tactic.GCongr` (the source's `gcongr` step in `tail_le`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/OneDelta.lean`
(namespace `IasCert.L1MDE.OneDelta`), with `IasCert.L1MDE.OracleInequality` and `ProveDog.DecisionTheory.L1MDERate`
read as the release's `ProveDog.DecisionTheory.MinDistance.Oracle` and `ProveDog.DecisionTheory.L1MDERate`; both proof
modules are ported in PARALLEL and are cited by their frozen Statements names. The ten theorems are in the namespace
`ProveDog.DecisionTheory.L1MDE.OneDelta`, with the Statements' sections, `variable` lines and `open` lines. Every
hypothesis is the statement's own. No deprecated alias is declared: the Statements name no old name to keep. Where a
proof departs from the source's:
- The three definitions moved to the Defs layer. The source's seven `#print axioms` lines (inside the namespace) become
  one per theorem after `end`, ten, adding `onPath_start`, `yatClass_mono` and `le_devOn`.
- `oracle_finite` (`round_oracle`) and `max_dev_card_bound` (`tail_le`) are cited by their full release names,
  `ProveDog.DecisionTheory.MinDistance.Oracle.oracle_finite` and `ProveDog.DecisionTheory.L1MDERate.max_dev_card_bound`,
  in place of the source's opens of the shared `IasCert.L1MDE` and `ProveDog.DecisionTheory` namespaces.
- One private helper, `oneDelta_iterate_add_aux` (`f^[j + k] x = f^[j] (f^[k] x)`, by recursion on `k`, core only:
  `rfl` against `Nat.add_zero`; the recursive call against `Nat.add_assoc` and the call), is the direct proof behind the
  source's `Function.iterate_add_apply` in `onPath_iterate`.
- `yatClass_mono`, a term in the source, is a tactic proof whose `first` keeps the source's term first.
- `devOn_mono`'s last branch ends `all_goals exact le_refl _` after the source's closing `rw`, so a rewrite that already
  closes `0 ≤ 0` does not fail.
- The source's first step for the last `calc` line of `tail_le`, `nsmul_le_nsmul_left (zero_le B) ...`, does not
  elaborate at the v4.32 Mathlib (`zero_le` takes its argument implicitly there), so its `gcongr` step was the one that
  compiled; both are kept, the `gcongr` one closed by `done`, beside `zero_le` written implicitly and a direct proof.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `onPath_start` (`rfl` against `Function.iterate_zero_apply`); `onPath_iterate` (`Function.iterate_add_apply` against
  the helper); `candidates_onPath`, both cases (`rw` with `h0` / `hj` against `Eq.mpr` of `congrArg`);
  `card_yatClass_le` (`sq` against core's `Nat.pow_two`); `yatClass_mono` (the term, then `unfold yatClass` with the
  term, against `Finset.mem_image` and `Finset.mem_product`); `le_devOn` (`Finset.le_sup'` against
  `Finset.le_sup'_iff`); `devOn_mono` (`Finset.sup'_le` against `Finset.sup'_le_iff` and `Finset.exists_mem_eq_sup'`);
  `round_oracle` (`linarith` against `add_le_add`); `tail_le` (`simp only [Set.mem_setOf_eq]` against `change`;
  `Finset.exists_mem_eq_sup'` with `Set.mem_iUnion₂` against `Finset.lt_sup'_iff` with `Set.mem_iUnion`, twice;
  `not_lt` against `lt_irrefl`; the last `calc` line as above, its direct proof by `Nat.exists_eq_add_of_le`,
  `add_nsmul` and `le_self_add`, `le_add_right` or `le_add_of_nonneg_right`).
- `dif_pos` and `dif_neg` (`le_devOn`, `devOn_mono`, `tail_le`) are kept, as the release's Labels uses them.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.OneDelta

open Finset MeasureTheory
open ProveDog.DecisionTheory.MinDistance ProveDog.DecisionTheory.MinDistance.Oracle

/-! ### Under (T): the search stays on one path -/

section Path

variable {S : Type*}

/-- Iterating `j + k` times is iterating `k` times, then `j` times (the direct proof behind the source's
`Function.iterate_add_apply`, by recursion on `k`). -/
private theorem oneDelta_iterate_add_aux (f : S → S) (j : ℕ) :
    ∀ (k : ℕ) (x : S), f^[j + k] x = f^[j] (f^[k] x)
  | 0, _ => by
    first
    | rfl
    | (rw [Nat.add_zero]
       all_goals rfl)
  | k + 1, x => by
    have h : f^[j + k] (f x) = f^[j] (f^[k] (f x)) := oneDelta_iterate_add_aux f j k (f x)
    first
    | exact h
    | (rw [← Nat.add_assoc]
       exact h)

/-- The start `s0` is a state of the path from `s0`: `OnPath next s0 s0`. -/
theorem onPath_start (next : S → S) (s0 : S) : OnPath next s0 s0 := by
  first
  | exact ⟨0, rfl⟩
  | exact ⟨0, Function.iterate_zero_apply next s0⟩

/-- An iterate of a state of the path is a state of the path: `OnPath next s0 s` gives
`OnPath next s0 (next^[j] s)`. -/
theorem onPath_iterate {next : S → S} {s0 s : S} (h : OnPath next s0 s) (j : ℕ) :
    OnPath next s0 (next^[j] s) := by
  obtain ⟨k, rfl⟩ := h
  first
  | exact ⟨j + k, Function.iterate_add_apply next j k s0⟩
  | exact ⟨j + k, oneDelta_iterate_add_aux next j k s0⟩

/-- **Every candidate of every round is a state of the path.** Round `r` starts at `start r` and its candidates are
iterates of `start r`; the first round starts at `s*`, and each later round starts from a candidate of the round
before (the winner's finer neighbour). -/
theorem candidates_onPath (next : S → S) (s0 : S) (start : ℕ → S) (h0 : start 0 = s0)
    (hstep : ∀ r, ∃ j, start (r + 1) = next^[j] (start r)) :
    ∀ r j, OnPath next s0 (next^[j] (start r)) := by
  have hstart : ∀ r, OnPath next s0 (start r) := by
    intro r
    induction r with
    | zero =>
      first
      | (rw [h0]
         exact onPath_start next s0)
      | exact (congrArg (OnPath next s0) h0).mpr (onPath_start next s0)
    | succ r ih =>
      obtain ⟨j, hj⟩ := hstep r
      first
      | (rw [hj]
         exact onPath_iterate ih j)
      | exact (congrArg (OnPath next s0) hj).mpr (onPath_iterate ih j)
  intro r j
  exact onPath_iterate (hstart r) j

end Path

/-! ### The Yatracos class of a set of states, and its deviation -/

section Class

variable {S α : Type*} [DecidableEq α]

/-- The Yatracos class of `T` has at most `|T|^2` sets. -/
theorem card_yatClass_le (yat : S → S → α) (T : Finset S) : (yatClass yat T).card ≤ T.card ^ 2 := by
  unfold yatClass
  calc ((T ×ˢ T).image (fun p => yat p.1 p.2)).card ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = T.card ^ 2 := by
      first
      | (rw [Finset.card_product, sq]; done)
      | (rw [Finset.card_product, Nat.pow_two]; done)

/-- The Yatracos class is monotone: `T ⊆ U` gives `yatClass yat T ⊆ yatClass yat U`. -/
theorem yatClass_mono (yat : S → S → α) {T U : Finset S} (h : T ⊆ U) : yatClass yat T ⊆ yatClass yat U := by
  first
  | exact Finset.image_subset_image (Finset.product_subset_product h h)
  | (unfold yatClass
     exact Finset.image_subset_image (Finset.product_subset_product h h))
  | (intro x hx
     unfold yatClass at hx ⊢
     rw [Finset.mem_image] at hx ⊢
     obtain ⟨q, hq, hqx⟩ := hx
     rw [Finset.mem_product] at hq
     exact ⟨q, Finset.mem_product.2 ⟨h hq.1, h hq.2⟩, hqx⟩)

/-- For every set `A ∈ 𝒜`, `d A` is at most the deviation over the class: `d A ≤ devOn d 𝒜`. -/
theorem le_devOn (d : α → ℝ) {𝒜 : Finset α} {A : α} (hA : A ∈ 𝒜) : d A ≤ devOn d 𝒜 := by
  have hne : 𝒜.Nonempty := ⟨A, hA⟩
  unfold devOn
  rw [dif_pos hne]
  first
  | exact Finset.le_sup' d hA
  | exact (Finset.le_sup'_iff hne).2 ⟨A, hA, le_refl _⟩

/-- The deviation is monotone in the class, for a nonnegative `d`: `𝒜 ⊆ ℬ` gives `devOn d 𝒜 ≤ devOn d ℬ`. -/
theorem devOn_mono {d : α → ℝ} (hd : ∀ A, 0 ≤ d A) {𝒜 ℬ : Finset α} (h : 𝒜 ⊆ ℬ) : devOn d 𝒜 ≤ devOn d ℬ := by
  by_cases hA : 𝒜.Nonempty
  · have hle : devOn d 𝒜 = 𝒜.sup' hA d := by
      unfold devOn
      rw [dif_pos hA]
    rw [hle]
    first
    | exact Finset.sup'_le hA d (fun A hA' => le_devOn d (h hA'))
    | exact (Finset.sup'_le_iff hA d).2 (fun A hA' => le_devOn d (h hA'))
    | (obtain ⟨A, hA', heq⟩ := Finset.exists_mem_eq_sup' hA d
       rw [heq]
       exact le_devOn d (h hA'))
  · have h0 : devOn d 𝒜 = 0 := by
      unfold devOn
      rw [dif_neg hA]
    rw [h0]
    by_cases hB : ℬ.Nonempty
    · obtain ⟨A, hA'⟩ := hB
      exact le_trans (hd A) (le_devOn d hA')
    · have h0' : devOn d ℬ = 0 := by
        unfold devOn
        rw [dif_neg hB]
      rw [h0']
      all_goals exact le_refl _

/-- **One deviation for every round.** If the round's candidates `Θ` lie on the path `P`, the deviation over their
Yatracos class is at most `Δ_P`, the deviation over the Yatracos class of the whole path, whatever rule chose `Θ`. -/
theorem round_dev_le (yat : S → S → α) {d : α → ℝ} (hd : ∀ A, 0 ≤ d A) {Θ P : Finset S} (h : Θ ⊆ P) :
    devOn d (yatClass yat Θ) ≤ devOn d (yatClass yat P) :=
  devOn_mono hd (yatClass_mono yat h)

end Class

/-! ### The oracle inequality in every round -/

/-- **The oracle inequality with `4 Δ_P` in every round.** The deterministic inequality of `oracle_finite` holds for
a round's candidates with `Δ_r`, the deviation over their own Yatracos class; since `Δ_r <= Δ_P`, it holds with
`Δ_P`. -/
theorem round_oracle {X ι : Type*} [Fintype X] [Fintype ι] [Nonempty ι] (p : ι → X → ℝ) (mu : X → ℝ)
    (err : ι → ℝ) (Δr ΔP : ℝ) (hle : Δr ≤ ΔP) (hmass : ∀ i j, ∑ x, p i x = ∑ x, p j x) (iHat : ι)
    (hsel : ∀ k, dev p mu iHat ≤ dev p mu k) (hdev : ∀ k, dev p mu k ≤ (1 / 2) * err k + Δr)
    (htri : ∀ j, err iHat ≤ err j + L1 (p iHat) (p j)) :
    ∀ j, err iHat ≤ 3 * err j + 4 * ΔP :=
  ProveDog.DecisionTheory.MinDistance.Oracle.oracle_finite p mu err ΔP hmass iHat hsel
    (fun k => le_trans (hdev k) (by first | linarith | exact add_le_add (le_refl _) hle)) htri

/-! ### The tail of `Δ_P` -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S α : Type*} [DecidableEq α]

/-- **The tail of `Δ_P`.** If, for each set of the path's Yatracos class, the deviation exceeds `ε` with probability
at most `B` (Hoeffding: `B = 2 exp(-2 φ n ε^2)` for the validation sample, given the training points), then
`Δ_P` exceeds `ε` with probability at most `|P|^2 B`. -/
theorem tail_le (yat : S → S → α) (P : Finset S) (d : α → Ω → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (B : ENNReal)
    (hB : ∀ A ∈ yatClass yat P, μ {ω | ε < d A ω} ≤ B) :
    μ {ω | ε < devOn (fun A => d A ω) (yatClass yat P)} ≤ (P.card ^ 2) • B := by
  have hsub : {ω | ε < devOn (fun A => d A ω) (yatClass yat P)} ⊆
      ⋃ A ∈ yatClass yat P, {ω | ε < d A ω} := by
    intro ω hω
    first
    | simp only [Set.mem_setOf_eq] at hω
    | change ε < devOn (fun A => d A ω) (yatClass yat P) at hω
    by_cases hne : (yatClass yat P).Nonempty
    · have hval : devOn (fun A => d A ω) (yatClass yat P) = (yatClass yat P).sup' hne (fun A => d A ω) := by
        unfold devOn
        rw [dif_pos hne]
      rw [hval] at hω
      first
      | (obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup' hne (fun A => d A ω)
         rw [heq] at hω
         exact Set.mem_iUnion₂.2 ⟨A, hA, hω⟩)
      | (obtain ⟨A, hA, hlt⟩ := (Finset.lt_sup'_iff hne).1 hω
         exact Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨hA, hlt⟩⟩)
      | (obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup' hne (fun A => d A ω)
         rw [heq] at hω
         exact Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨hA, hω⟩⟩)
    · have hval : devOn (fun A => d A ω) (yatClass yat P) = 0 := by
        unfold devOn
        rw [dif_neg hne]
      rw [hval] at hω
      first
      | exact absurd hω (not_lt.2 hε)
      | exact absurd (lt_of_lt_of_le hω hε) (lt_irrefl ε)
  calc μ {ω | ε < devOn (fun A => d A ω) (yatClass yat P)}
      ≤ μ (⋃ A ∈ yatClass yat P, {ω | ε < d A ω}) := measure_mono hsub
    _ ≤ (yatClass yat P).card • B :=
        ProveDog.DecisionTheory.L1MDERate.max_dev_card_bound (yatClass yat P) (fun A => {ω | ε < d A ω}) B hB
    _ ≤ (P.card ^ 2) • B := by
        first
        | exact nsmul_le_nsmul_left (zero_le B) (card_yatClass_le yat P)
        | (gcongr
           exact card_yatClass_le yat P
           done)
        | exact nsmul_le_nsmul_left zero_le (card_yatClass_le yat P)
        | (obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_yatClass_le yat P)
           rw [hk, add_nsmul]
           first
           | exact le_self_add
           | exact le_add_right (le_refl _)
           | exact le_add_of_nonneg_right zero_le)

end Tail

end ProveDog.DecisionTheory.L1MDE.OneDelta

#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.onPath_start
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.onPath_iterate
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.candidates_onPath
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.card_yatClass_le
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.yatClass_mono
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.le_devOn
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.devOn_mono
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.round_dev_le
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.round_oracle
#print axioms ProveDog.DecisionTheory.L1MDE.OneDelta.tail_le
