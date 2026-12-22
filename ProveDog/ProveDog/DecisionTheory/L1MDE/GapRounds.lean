/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Lem-Rounds (b), the rounds of the gap search: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds. Of the three layers (definitions, statements, proofs), this
is the proof layer. The definitions (`Consec`, `Settled`, `lend`, the run `Run` and its stopping round `Run.stopRound`)
live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds`, and each theorem below is stated, with
the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GapRounds`, which this module never imports. It imports the Statements
layer's own Defs layers (its own, and CertifiedSearch's, for `arc`) and its twelve Mathlib files; the proof module of
CertifiedSearch, for its frozen theorem `arc_add` (cited through the namespace the Statements open, never re-proved);
and the tactic files `Mathlib.Tactic.Linarith` (`linarith`, `nlinarith`), `Mathlib.Tactic.NormNum` and
`Mathlib.Tactic.Ring`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/GapRounds.lean`
(namespace `ProveDog.L1MDE.GapRounds`), with `IasCert.L1MDE.CertifiedSearch` read as the release's
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch`. The theorems are in the namespace
`ProveDog.DecisionTheory.L1MDE.GapRounds`, with the Statements' `open`, `variable` and `namespace Run` lines, in the
Statements' order. The statements are unchanged and every hypothesis is the statement's own. The source's
`#print axioms` lines become one per theorem after `end`, by full name. Where a proof departs from the source's:
- The definitions moved to the Defs layer. There `Run.stopRound` is the infimum `sInf {r | S.U (r + 1) = S.U r}`, with
  no proof term, where the source had `Nat.find S.exists_stop`. The bridge is private here: `gapRounds_stopRound_eq_aux`
  (`S.stopRound` is that infimum, by `rfl`); `gapRounds_sInf_le_aux` (a member of a set of naturals bounds its infimum);
  `gapRounds_sInf_mem_aux` (the infimum of a nonempty set of naturals is a member). `stopRound_le` is the first, on the
  member `r` (where the source had `Nat.find_min'`); `stopRound_spec`'s first clause is the second, on the set made
  nonempty by `stops` (the source's `Nat.find_spec`); its second clause, every earlier round adds a state, follows from
  `stopRound_le` by `omega` (the source's `Nat.find_min`). The membership `r ∈ {j | ...}` is the hypothesis itself.
- `trivialRun`, the source's `noncomputable def` (its body needs `settled_range_two`), is a private definition here: no
  statement names it, and `run_nonempty` is proved from it as in the source.
- Two more private helpers: `gapRounds_arc_self_aux` (`arc d t t = 0`, from `arc_add` and `linarith`), standing after
  the source's `simp [arc]` in `pick_within` and `trivialRun`; `gapRounds_lt_two_pow_aux` (`n < 2 ^ n`: the source's
  `Nat.lt_two_pow_self` first, induction with `Nat.pow_succ` and `omega` second), used in `exists_rstar`.
- Tactics outside the imports are replaced: `by_contra` and `push_neg` (`unsettled_lt`, `lend_eq`, `adds_iff`, `stops`,
  `first_gap`'s `hdich`, `gap_inv`'s `hset`, `hwv` and `hvw`) by case splits on `Nat.lt_or_ge` or `by_cases`; `left` /
  `right` (`unsettled_lt`, `settled_of_small`, `first_gap`'s `hdich`, `gap_inv`, `card_real`, `settled_range_two`) by
  `refine Or.inl ?_` / `refine Or.inr ?_`.
- Order lemmas on `ℕ`: `le_rfl` (`bracket`) becomes `Nat.le_refl`; `.le` of a strict inequality (`first_gap`,
  `bisect_halves`, `gap_inv`) becomes `Nat.le_of_lt`; `le_antisymm` (`lend_eq`) `Nat.le_antisymm`; `ne_of_lt`
  (`card_new_le`) `Nat.ne_of_lt`; `le_trans` (`stopRound_spec`, `lem_rounds_b_iii_stop`) `Nat.le_trans`; `pick_within`
  states `j + 1 ≤ k` by `omega`, not by the term `hj`.
- An alternative that ends in `ring` (or in a `rw` that may close its goal) ends in `done` (or `all_goals`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in: `bracket` and
  `subset_of_le` (`Nat.le_induction` against an induction on the length `n`, with `b = a + n`); `pick_within`
  (`simp [arc]` against `gapRounds_arc_self_aux`); `first_gap` (`mul_div_cancel_left₀` against `div_eq_iff` with `ring`;
  `simp` against `Nat.cast_zero`, `zero_mul`, `zero_div`); `settled_after` (`le_of_mul_le_mul_left` against `nlinarith`
  and against a case split by `lt_trichotomy` with `mul_lt_mul_of_pos_right`); `card_le_pow` (`pow_zero` against
  `Nat.pow_zero`; `Finset.card_union_le` against `Finset.card_union_add_card_inter`, as Union's port has them;
  `rw [pow_succ]` with `ring` against `ring` alone and against `Nat.pow_succ`, `Nat.mul_comm`, `Nat.mul_left_comm`);
  `card_real` (`div_mul_cancel₀` against `div_eq_iff`); `exists_rstar`'s helper (above);
  `trivialRun` (`Finset.image_id'` against `ext` with `Finset.mem_image`; `simp [arc]` against `gapRounds_arc_self_aux`
  with `Nat.cast_zero`, `zero_mul`, `zero_div`, `sub_zero`, `abs_zero`; `norm_num` against `push_cast` with `ring`,
  then `Nat.cast_one`, `one_mul`, `div_one`, `sub_self`, `abs_zero`); `gapRounds_stopRound_eq_aux` (`rfl` against
  `unfold`); `gapRounds_sInf_le_aux` and `gapRounds_sInf_mem_aux` (`Nat.sInf_le` / `Nat.sInf_mem`, then `Nat.sInf_def`
  with `Nat.find_min'` / `Nat.find_spec` as Mathlib proves them, then `csInf_le'` / `csInf_mem`, then the unfolded
  infimum on `ℕ`, split by `split`); `stopRound_le` and `stopRound_spec` (the set-builder membership by `exact` against
  `Set.mem_setOf_eq`).
- Names confirmed only at the v4.32 Mathlib (or used only inside `first` in a green release module): `Nat.sInf_le`,
  `Nat.sInf_mem`, `Nat.sInf_def`, `csInf_le'`, `csInf_mem`, `Nat.lt_two_pow_self` (Lean core at v4.32),
  `Nat.le_induction`, `mul_div_cancel_left₀`, `div_mul_cancel₀`, `le_of_mul_le_mul_left`, `Finset.image_id'`. Each
  stands in a `first` whose last alternative names none of them. `Finset.card_union_le` and
  `Finset.card_union_add_card_inter` are the two alternatives of Union's green `first`, so one of them holds.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.GapRounds

open ProveDog.DecisionTheory.L1MDE.CertifiedSearch

/-- One step: `arc(0, t + 1) = arc(0, t) + d t`. -/
theorem arc_succ (d : ℕ → ℝ) (t : ℕ) : arc d 0 (t + 1) = arc d 0 t + d t := by
  unfold arc
  exact Finset.sum_Ico_succ_top (Nat.zero_le t) d

variable {k H : ℕ} {d : ℕ → ℝ} {ξ ε0 Δbar σ : ℝ}

/-! ### Helpers (private to this proof module) -/

/-- The arc from a state to itself is empty (the source's inline `simp [arc]` step), from `arc_add`. -/
private theorem gapRounds_arc_self_aux (d : ℕ → ℝ) (t : ℕ) : arc d t t = 0 := by
  have h := arc_add d (Nat.le_refl t) (Nat.le_refl t)
  linarith

/-- `n < 2 ^ n` (the source's `Nat.lt_two_pow_self`). -/
private theorem gapRounds_lt_two_pow_aux : ∀ n : ℕ, n < 2 ^ n
  | 0 => by
    first
    | exact @Nat.lt_two_pow_self 0
    | (rw [Nat.pow_zero]
       all_goals omega)
  | n + 1 => by
    have ih := gapRounds_lt_two_pow_aux n
    first
    | exact @Nat.lt_two_pow_self (n + 1)
    | (rw [Nat.pow_succ]
       all_goals omega)

/-- A member of a set of naturals bounds its infimum (Mathlib's `Nat.sInf_le`). -/
private theorem gapRounds_sInf_le_aux {s : Set ℕ} {m : ℕ} (hm : m ∈ s) : sInf s ≤ m := by
  first
  | exact Nat.sInf_le hm
  | (classical
     rw [Nat.sInf_def ⟨m, hm⟩]
     exact Nat.find_min' ⟨m, hm⟩ hm)
  | exact csInf_le' hm
  | (classical
     show (if h : ∃ n, n ∈ s then @Nat.find (fun n => n ∈ s) _ h else 0) ≤ m
     split
     · rename_i h
       exact Nat.find_min' h hm
     · exact Nat.zero_le m)

/-- The infimum of a nonempty set of naturals is a member (Mathlib's `Nat.sInf_mem`). -/
private theorem gapRounds_sInf_mem_aux {s : Set ℕ} (hs : s.Nonempty) : sInf s ∈ s := by
  first
  | exact Nat.sInf_mem hs
  | (classical
     rw [Nat.sInf_def hs]
     exact Nat.find_spec hs)
  | exact csInf_mem hs
  | (classical
     show (if h : ∃ n, n ∈ s then @Nat.find (fun n => n ∈ s) _ h else 0) ∈ s
     split
     · rename_i h
       exact Nat.find_spec h
     · rename_i h
       exact (h hs).elim)

/-- The Defs layer's stopping round is the infimum of the rounds that add nothing. -/
private theorem gapRounds_stopRound_eq_aux (S : Run k H d ξ ε0 Δbar) :
    S.stopRound = sInf {j | S.U (j + 1) = S.U j} := by
  first
  | rfl
  | (unfold Run.stopRound
     all_goals rfl)

/-! ### Arc positions, gaps and the settling test -/

theorem arc_nonneg (hd : ∀ i, 0 ≤ d i) (s t : ℕ) : 0 ≤ arc d s t := by
  unfold arc
  exact Finset.sum_nonneg (fun i _ => hd i)

/-- Arc positions increase along the path. -/
theorem arc_mono (hd : ∀ i, 0 ≤ d i) {s t : ℕ} (h : s ≤ t) : arc d 0 s ≤ arc d 0 t := by
  have e := arc_add d (Nat.zero_le s) h
  have := arc_nonneg hd s t
  linarith

/-- Between two states whose arc positions bracket `p`, some state is within `σ / 2` of `p`. -/
theorem bracket {p : ℝ} (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {a b : ℕ} (hab : a ≤ b)
    (h1 : arc d 0 a ≤ p) (h2 : p ≤ arc d 0 b) : ∃ i, a ≤ i ∧ i ≤ b ∧ |arc d 0 i - p| ≤ σ / 2 := by
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  revert h2
  first
  | (induction b, hab using Nat.le_induction with
     | base =>
       intro h2
       exact ⟨a, Nat.le_refl a, Nat.le_refl a, abs_le.mpr ⟨by linarith, by linarith⟩⟩
     | succ m hm ih =>
       intro h2
       by_cases h : p ≤ arc d 0 m
       · obtain ⟨i, hi1, hi2, hi3⟩ := ih h
         exact ⟨i, hi1, by omega, hi3⟩
       · have hlt : arc d 0 m < p := not_le.mp h
         have hs := arc_succ d m
         have hb := hσ m
         rcases le_total (p - arc d 0 m) (σ / 2) with hc | hc
         · exact ⟨m, hm, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩
         · exact ⟨m + 1, by omega, Nat.le_refl (m + 1), abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  | (obtain ⟨n, rfl⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
     clear hab
     induction n with
     | zero =>
       intro h2
       have h2' : p ≤ arc d 0 a := h2
       exact ⟨a, Nat.le_refl a, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩
     | succ m ih =>
       intro h2
       have h2' : p ≤ arc d 0 (a + m + 1) := h2
       by_cases h : p ≤ arc d 0 (a + m)
       · obtain ⟨i, hi1, hi2, hi3⟩ := ih h
         exact ⟨i, hi1, by omega, hi3⟩
       · have hlt : arc d 0 (a + m) < p := not_le.mp h
         have hs := arc_succ d (a + m)
         have hb := hσ (a + m)
         rcases le_total (p - arc d 0 (a + m)) (σ / 2) with hc | hc
         · exact ⟨a + m, by omega, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩
         · exact ⟨a + m + 1, by omega, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩)

/-- An unsettled gap holds a state. -/
theorem unsettled_lt {sc : ℕ → ℝ} {u u' : ℕ} (h : ¬ Settled d ξ ε0 Δbar sc u u') (hlt : u < u') :
    u + 1 < u' := by
  rcases Nat.lt_or_ge (u + 1) u' with h' | h'
  · exact h'
  · exfalso
    apply h
    unfold Settled
    refine Or.inl ?_
    omega

/-- A settled gap stays settled when the scores of its ends do not decrease (`ξ >= 0`). -/
theorem settled_mono {sc sc' : ℕ → ℝ} {u u' : ℕ} (hξ : 0 ≤ ξ) (h1 : sc u ≤ sc' u) (h2 : sc u' ≤ sc' u')
    (h : Settled d ξ ε0 Δbar sc u u') : Settled d ξ ε0 Δbar sc' u u' := by
  unfold Settled at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr (le_trans h (max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)))
    exact mul_le_mul_of_nonneg_left (by linarith) hξ

/-- A gap of arc length at most `2 ε0` is settled. -/
theorem settled_of_small {sc : ℕ → ℝ} {u u' : ℕ} (h : arc d u u' ≤ 2 * ε0) : Settled d ξ ε0 Δbar sc u u' := by
  unfold Settled
  refine Or.inr ?_
  exact le_trans (by linarith) (le_max_right _ _)

/-- **Prop-SearchCost, settling through `ξ` alone.** With scores at most 1 and `Δbar >= 0`, a gap settled through `ξ`
alone, `arc / 2 <= ξ low`, has `(1 + ξ) arc <= 4 ξ`: arc length at most `4 ξ / (1 + ξ)`. -/
theorem xi_settle {sc : ℕ → ℝ} {u u' : ℕ} (hξ : 0 ≤ ξ) (hΔ : 0 ≤ Δbar) (h1 : sc u ≤ 1) (h2 : sc u' ≤ 1)
    (h : arc d u u' / 2 ≤ ξ * (sc u + sc u' - 2 * Δbar - arc d u u' / 2)) : (1 + ξ) * arc d u u' ≤ 4 * ξ := by
  have h3 : ξ * (sc u + sc u' - 2 * Δbar - arc d u u' / 2) ≤ ξ * (2 - arc d u u' / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hξ
  linarith

/-- **Lem-Rounds (b)(ii), the iteration.** If `g 0 <= G` and each bisection gives `g (j + 1) <= g j / 2 + σ`, then
`2^r g r <= G + 2^r 2σ`: a gap made by `r` bisections has arc length at most `G 2^{-r} + 2σ`. -/
theorem iterate_halves {g : ℕ → ℝ} {G : ℝ} (hσ0 : 0 ≤ σ) (h0 : g 0 ≤ G) (hs : ∀ j, g (j + 1) ≤ g j / 2 + σ) :
    ∀ r, 2 ^ r * g r ≤ G + 2 ^ r * (2 * σ)
  | 0 => by
      rw [pow_zero]
      linarith
  | r + 1 => by
      have ih := iterate_halves hσ0 h0 hs r
      have hm := mul_le_mul_of_nonneg_left (hs r) (le_of_lt (pow_pos two_pos (r + 1)) : (0 : ℝ) ≤ 2 ^ (r + 1))
      rw [pow_succ] at hm ⊢
      linarith

/-- The right end of a gap is determined by its left end. -/
theorem consec_right {U : Finset ℕ} {u u₁ u₂ : ℕ} (h₁ : Consec U u u₁) (h₂ : Consec U u u₂) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with h | h | h
  · exact (h₂.2.2.2 u₁ h₁.2.1 ⟨h₁.2.2.1, h⟩).elim
  · exact h
  · exact (h₁.2.2.2 u₂ h₂.2.1 ⟨h₂.2.2.1, h⟩).elim

theorem lend_eq {U : Finset ℕ} {u u' t : ℕ} (hc : Consec U u u') (h1 : u < t) (h2 : t < u') : lend U t = u := by
  unfold lend
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨hw1, hw2⟩ := hw
    show w ≤ u
    rcases Nat.lt_or_ge u w with h | h
    · exact (hc.2.2.2 w hw1 ⟨h, by omega⟩).elim
    · exact h
  · exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hc.1, h1⟩)

/-! ### Lem-Rounds (b)(i): every round but the last adds a state -/

namespace Run

/-- The scored sets grow. -/
theorem mono (S : Run k H d ξ ε0 Δbar) (r : ℕ) : S.U r ⊆ S.U (r + 1) :=
  fun t ht => (S.U_succ r t).2 (Or.inl ht)

/-- Every scored state is a state of the path. -/
theorem le_H (S : Run k H d ξ ε0 Δbar) : ∀ r, ∀ t ∈ S.U r, t ≤ H
  | 0, t, ht => by
      rw [S.U_zero, Finset.mem_image] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      exact S.pick_le j (Finset.mem_range.1 hj)
  | r + 1, t, ht => by
      rcases (S.U_succ r t).1 ht with h | ⟨u, u', hc, hns, rfl⟩
      · exact le_H S r t h
      · have hm := (S.mid_lt r u u' hc hns).2
        have hu' := le_H S r u' hc.2.1
        omega

/-- **Lem-Rounds (b)(i); Prop-SearchCost.** Every round has at most `|P| = H + 1` scored states. -/
theorem card_le (S : Run k H d ξ ε0 Δbar) (r : ℕ) : (S.U r).card ≤ H + 1 := by
  have hsub : S.U r ⊆ Finset.range (H + 1) :=
    fun t ht => Finset.mem_range.2 (by have := S.le_H r t ht; omega)
  have h := Finset.card_le_card hsub
  rwa [Finset.card_range] at h

/-- **Lem-Rounds (b)(i).** Round `r + 1` adds no state exactly when every gap of `U r` is settled; otherwise it adds
one: an unsettled gap holds a state, and its bisection state is new. -/
theorem adds_iff (S : Run k H d ξ ε0 Δbar) (r : ℕ) :
    S.U (r + 1) = S.U r ↔ ∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' := by
  constructor
  · intro heq u u' hc
    by_cases hns : Settled d ξ ε0 Δbar (S.sc r) u u'
    · exact hns
    · have hmem : S.mid r u u' ∈ S.U (r + 1) := (S.U_succ r _).2 (Or.inr ⟨u, u', hc, hns, rfl⟩)
      rw [heq] at hmem
      exact (hc.2.2.2 _ hmem (S.mid_lt r u u' hc hns)).elim
  · intro hall
    ext t
    constructor
    · intro ht
      rcases (S.U_succ r t).1 ht with h | ⟨u, u', hc, hns, -⟩
      · exact h
      · exact absurd (hall u u' hc) hns
    · exact fun ht => S.mono r ht

theorem grow (S : Run k H d ξ ε0 Δbar) :
    ∀ n, (∀ r < n, S.U (r + 1) ≠ S.U r) → (S.U 0).card + n ≤ (S.U n).card
  | 0, _ => by omega
  | n + 1, h => by
      have ih := grow S n (fun r hr => h r (by omega))
      have hss : S.U n ⊂ S.U (n + 1) := Finset.ssubset_iff_subset_ne.2 ⟨S.mono n, (h n (by omega)).symm⟩
      have := Finset.card_lt_card hss
      omega

/-- **Lem-Rounds (b)(i).** The search stops after at most `|P| - |U_1| + 1` rounds after the first: some round `r + 1`
with `r <= |P| - |U_1|` adds nothing. -/
theorem stops (S : Run k H d ξ ε0 Δbar) : ∃ r, r ≤ H + 1 - (S.U 0).card ∧ S.U (r + 1) = S.U r := by
  by_cases hex : ∃ r, r ≤ H + 1 - (S.U 0).card ∧ S.U (r + 1) = S.U r
  · exact hex
  · exfalso
    have hno : ∀ r, r ≤ H + 1 - (S.U 0).card → S.U (r + 1) ≠ S.U r :=
      fun r hr he => hex ⟨r, hr, he⟩
    have h := S.grow (H + 1 - (S.U 0).card + 1) (fun r hr => hno r (by omega))
    have h2 := S.card_le (H + 1 - (S.U 0).card + 1)
    have h3 := S.card_le 0
    omega

/-- Some round after the first adds nothing (`stops` without its bound). -/
theorem exists_stop (S : Run k H d ξ ε0 Δbar) : ∃ r, S.U (r + 1) = S.U r := by
  obtain ⟨r, -, h⟩ := S.stops
  exact ⟨r, h⟩

/-- The search has stopped by any round that adds nothing. -/
theorem stopRound_le (S : Run k H d ξ ε0 Δbar) {r : ℕ} (h : S.U (r + 1) = S.U r) : S.stopRound ≤ r := by
  have hm : r ∈ {j | S.U (j + 1) = S.U j} := by
    first
    | exact h
    | (rw [Set.mem_setOf_eq]
       exact h)
  rw [gapRounds_stopRound_eq_aux S]
  exact gapRounds_sInf_le_aux hm

/-- **Lem-Rounds (b)(i), the stopping round.** Round `stopRound + 1` adds nothing, every earlier round adds a state,
and `stopRound <= |P| - |U_1|`. -/
theorem stopRound_spec (S : Run k H d ξ ε0 Δbar) :
    S.U (S.stopRound + 1) = S.U S.stopRound ∧ (∀ j < S.stopRound, S.U (j + 1) ≠ S.U j) ∧
      S.stopRound ≤ H + 1 - (S.U 0).card := by
  obtain ⟨r, hr, h⟩ := S.stops
  refine ⟨?_, ?_, Nat.le_trans (S.stopRound_le h) hr⟩
  · have hm : r ∈ {j | S.U (j + 1) = S.U j} := by
      first
      | exact h
      | (rw [Set.mem_setOf_eq]
         exact h)
    have hne : ({j | S.U (j + 1) = S.U j} : Set ℕ).Nonempty := ⟨r, hm⟩
    have hmem := gapRounds_sInf_mem_aux hne
    rw [gapRounds_stopRound_eq_aux S]
    first
    | exact hmem
    | (rw [Set.mem_setOf_eq] at hmem
       exact hmem)
  · intro j hj he
    have h' := S.stopRound_le he
    omega

/-! ### Lem-Rounds (b)(ii): the arc lengths of the gaps -/

/-- A first-round state is within `σ / 2` of its target `j A / (k - 1)`. -/
theorem pick_within (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {j : ℕ}
    (hj : j < k) : |arc d 0 (S.pick j) - (j : ℝ) * arc d 0 H / ((k : ℝ) - 1)| ≤ σ / 2 := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hjk : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have hj' : j + 1 ≤ k := by omega
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj'
    linarith
  have hA : 0 ≤ arc d 0 H := arc_nonneg hd 0 H
  have h00 : arc d 0 0 = 0 := by
    first
    | (simp [arc]; done)
    | exact gapRounds_arc_self_aux d 0
  have hp0 : 0 ≤ (j : ℝ) * arc d 0 H / ((k : ℝ) - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg j) hA) hk1.le
  have hpA : (j : ℝ) * arc d 0 H / ((k : ℝ) - 1) ≤ arc d 0 H := by
    rw [div_le_iff₀ hk1]
    have := mul_le_mul_of_nonneg_right hjk hA
    linarith
  obtain ⟨i, -, hi, hclose⟩ := bracket hd hσ (Nat.zero_le H) (by rw [h00]; exact hp0) hpA
  exact le_trans (S.pick_near j hj i hi) hclose

/-- **Lem-Rounds (b)(ii), the first round.** Every gap of the first round has arc length at most `A/(k-1) + σ`:
consecutive targets are `A/(k-1)` apart and each state taken is within `σ/2` of its target. -/
theorem first_gap (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    {u u' : ℕ} (hc : Consec (S.U 0) u u') : arc d u u' ≤ arc d 0 H / ((k : ℝ) - 1) + σ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  have hG0 : 0 ≤ arc d 0 H / ((k : ℝ) - 1) := div_nonneg (arc_nonneg hd 0 H) hk1.le
  have hlt : u < u' := hc.2.2.1
  have hsplit := arc_add d (Nat.zero_le u) (Nat.le_of_lt hlt)
  have hu0 := arc_nonneg hd 0 u
  have hu'H := arc_mono hd (S.le_H 0 u' hc.2.1)
  -- every first-round state lies at or before `u`, or at or after `u'`
  have hdich : ∀ j < k, S.pick j ≤ u ∨ u' ≤ S.pick j := by
    intro j hj
    have hmem : S.pick j ∈ S.U 0 := by
      rw [S.U_zero]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
    have hn := hc.2.2.2 _ hmem
    by_cases h1 : S.pick j ≤ u
    · exact Or.inl h1
    · refine Or.inr ?_
      rcases Nat.lt_or_ge (S.pick j) u' with h2 | h2
      · exact (hn ⟨by omega, h2⟩).elim
      · exact h2
  -- so two consecutive targets straddle the gap
  have hivt : ∀ n, n < k → u' ≤ S.pick n → S.pick 0 ≤ u →
      ∃ j, j < n ∧ S.pick j ≤ u ∧ u' ≤ S.pick (j + 1) := by
    intro n
    induction n with
    | zero =>
      intro _ h1 h2
      exfalso
      omega
    | succ n ih =>
      intro hn h1 h2
      rcases hdich n (by omega) with h | h
      · exact ⟨n, by omega, h, h1⟩
      · obtain ⟨j, hj, hj1, hj2⟩ := ih (by omega) h h2
        exact ⟨j, by omega, hj1, hj2⟩
  by_cases hA : S.pick 0 ≤ u
  · by_cases hB : u' ≤ S.pick (k - 1)
    · obtain ⟨j, hj, hj1, hj2⟩ := hivt (k - 1) (by omega) hB hA
      have e1 := abs_le.mp (S.pick_within hk hd hσ (j := j) (by omega))
      have e2 := abs_le.mp (S.pick_within hk hd hσ (j := j + 1) (by omega))
      have m1 := arc_mono hd hj1
      have m2 := arc_mono hd hj2
      have hstep : ((j + 1 : ℕ) : ℝ) * arc d 0 H / ((k : ℝ) - 1)
          = (j : ℝ) * arc d 0 H / ((k : ℝ) - 1) + arc d 0 H / ((k : ℝ) - 1) := by
        push_cast
        ring
      linarith [e1.1, e2.2]
    · have hB' : S.pick (k - 1) ≤ u := by
        rcases hdich (k - 1) (by omega) with h | h
        · exact h
        · exact absurd h hB
      have e := abs_le.mp (S.pick_within hk hd hσ (j := k - 1) (by omega))
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have h : k - 1 + 1 = k := by omega
        exact_mod_cast h
      have hpl : ((k - 1 : ℕ) : ℝ) * arc d 0 H / ((k : ℝ) - 1) = arc d 0 H := by
        rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by linarith]
        first
        | exact mul_div_cancel_left₀ _ hk1.ne'
        | (rw [div_eq_iff hk1.ne']
           ring
           done)
      have m1 := arc_mono hd hB'
      linarith [e.1]
  · have hA' : u' ≤ S.pick 0 := by
      rcases hdich 0 (by omega) with h | h
      · exact absurd h hA
      · exact h
    have e := abs_le.mp (S.pick_within hk hd hσ (j := 0) (by omega))
    have hp0 : ((0 : ℕ) : ℝ) * arc d 0 H / ((k : ℝ) - 1) = 0 := by
      first
      | (simp; done)
      | rw [Nat.cast_zero, zero_mul, zero_div]
    have m2 := arc_mono hd hA'
    linarith [e.2]

/-- **Lem-Rounds (b)(ii), the bisection.** A bisection splits a gap of arc length `g` into two of arc length at most
`g / 2 + σ`: the nearest interior state is within `σ` of the midpoint. -/
theorem bisect_halves (S : Run k H d ξ ε0 Δbar) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) {r u u' : ℕ}
    (hc : Consec (S.U r) u u') (hns : ¬ Settled d ξ ε0 Δbar (S.sc r) u u') :
    arc d u (S.mid r u u') ≤ arc d u u' / 2 + σ ∧ arc d (S.mid r u u') u' ≤ arc d u u' / 2 + σ := by
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  have h2 := unsettled_lt hns hc.2.2.1
  have hc0 : arc d 0 u ≤ arc d 0 u' := arc_mono hd (Nat.le_of_lt hc.2.2.1)
  have e1 := arc_succ d u
  have e2 := arc_succ d (u' - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u')] at e2
  have hb1 := hσ u
  have hb2 := hσ (u' - 1)
  obtain ⟨s, hs1, hs2, hs⟩ : ∃ s, u < s ∧ s < u' ∧ |arc d 0 s - (arc d 0 u + arc d 0 u') / 2| ≤ σ := by
    by_cases hA : (arc d 0 u + arc d 0 u') / 2 < arc d 0 (u + 1)
    · exact ⟨u + 1, by omega, h2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hB : arc d 0 (u' - 1) < (arc d 0 u + arc d 0 u') / 2
      · exact ⟨u' - 1, by omega, by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · obtain ⟨i, hi1, hi2, hi⟩ :=
          bracket hd hσ (by omega : u + 1 ≤ u' - 1) (not_lt.mp hA) (not_lt.mp hB)
        exact ⟨i, by omega, by omega, le_trans hi (by linarith)⟩
  have hm := abs_le.mp (le_trans (S.mid_near r u u' hc hns s hs1 hs2) hs)
  obtain ⟨hm1, hm2⟩ := S.mid_lt r u u' hc hns
  have q1 := arc_add d (Nat.zero_le u) (Nat.le_of_lt hm1)
  have q2 := arc_add d (Nat.zero_le (S.mid r u u')) (Nat.le_of_lt hm2)
  have q3 := arc_add d (Nat.zero_le u) (Nat.le_of_lt hc.2.2.1)
  constructor
  · linarith [hm.2]
  · linarith [hm.1]

/-- **Lem-Rounds (b)(ii) on the run.** After round `r`, every gap of `U r` is settled under the scores after round `r`
or has `2^r arc <= A/(k-1) + σ + 2^r 2σ`: a gap still to be bisected was made by `r` bisections. -/
theorem gap_inv (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ) (hξ : 0 ≤ ξ) :
    ∀ r u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' ∨
      2 ^ r * arc d u u' ≤ arc d 0 H / ((k : ℝ) - 1) + σ + 2 ^ r * (2 * σ)
  | 0, u, u', hc => by
      have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
      refine Or.inr ?_
      rw [pow_zero]
      linarith [S.first_gap hk hd hσ hc]
  | r + 1, v, v', hc => by
      have hsub : ∀ t ∈ S.U r, t ∈ S.U (r + 1) := fun t ht => S.mono r ht
      have half : ∀ w w', Consec (S.U r) w w' → ¬ Settled d ξ ε0 Δbar (S.sc r) w w' →
          arc d v v' ≤ arc d w w' / 2 + σ →
          2 ^ (r + 1) * arc d v v' ≤ arc d 0 H / ((k : ℝ) - 1) + σ + 2 ^ (r + 1) * (2 * σ) := by
        intro w w' hw hns hle
        rcases gap_inv S hk hd hσ hξ r w w' hw with hs | hb
        · exact absurd hs hns
        · have hm := mul_le_mul_of_nonneg_left hle (le_of_lt (pow_pos two_pos r) : (0 : ℝ) ≤ 2 ^ r)
          rw [pow_succ]
          linarith
      rcases (S.U_succ r v).1 hc.1 with hv | ⟨w, w', hw, hns, hvm⟩
      · rcases (S.U_succ r v').1 hc.2.1 with hv' | ⟨w, w', hw, hns, hvm'⟩
        · -- both ends were scored: the gap was not bisected, so it was settled, and it stays settled
          refine Or.inl ?_
          have hc0 : Consec (S.U r) v v' := ⟨hv, hv', hc.2.2.1, fun t ht => hc.2.2.2 t (hsub t ht)⟩
          have hset : Settled d ξ ε0 Δbar (S.sc r) v v' := by
            by_cases hns : Settled d ξ ε0 Δbar (S.sc r) v v'
            · exact hns
            · have hmem : S.mid r v v' ∈ S.U (r + 1) := (S.U_succ r _).2 (Or.inr ⟨v, v', hc0, hns, rfl⟩)
              exact (hc.2.2.2 _ hmem (S.mid_lt r v v' hc0 hns)).elim
          exact settled_mono (sc := S.sc r) hξ (S.sc_mono r v hv) (S.sc_mono r v' hv') hset
        · -- `v'` is the bisection state of the gap `(w, w')`, and `w <= v`
          refine Or.inr ?_
          obtain ⟨hm1, -⟩ := S.mid_lt r w w' hw hns
          have hwv : w ≤ v := by
            have hn := hc.2.2.2 w (hsub w hw.1)
            rcases Nat.lt_or_ge v w with h | h
            · exact (hn ⟨h, by omega⟩).elim
            · exact h
          have hb := (S.bisect_halves hd hσ hw hns).1
          rw [← hvm'] at hb
          have e1 := arc_add d hwv (Nat.le_of_lt hc.2.2.1)
          have e0 := arc_nonneg hd w v
          exact half w w' hw hns (by linarith)
      · -- `v` is the bisection state of the gap `(w, w')`, and `v' <= w'`
        refine Or.inr ?_
        obtain ⟨-, hm2⟩ := S.mid_lt r w w' hw hns
        have hvw : v' ≤ w' := by
          have hn := hc.2.2.2 w' (hsub w' hw.2.1)
          rcases Nat.lt_or_ge w' v' with h | h
          · exact (hn ⟨by omega, h⟩).elim
          · exact h
        have hb := (S.bisect_halves hd hσ hw hns).2
        rw [← hvm] at hb
        have e1 := arc_add d (Nat.le_of_lt hc.2.2.1) hvw
        have e0 := arc_nonneg hd v' w'
        exact half w w' hw hns (by linarith)

/-! ### Lem-Rounds (b)(iii) and Prop-SearchCost: the rounds and the scored states when `ε0 > σ` -/

/-- **Lem-Rounds (b)(iii), the depth.** If `A/(k-1) + σ <= 2^r 2(ε0 - σ)`, every gap after round `r` is settled: no gap
is bisected more than `r` times. -/
theorem settled_after (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {r : ℕ} (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ))) :
    ∀ u u', Consec (S.U r) u u' → Settled d ξ ε0 Δbar (S.sc r) u u' := by
  intro u u' hc
  rcases S.gap_inv hk hd hσ hξ r u u' hc with h | h
  · exact h
  · apply settled_of_small
    have hp : (0 : ℝ) < 2 ^ r := pow_pos two_pos r
    have h2 : 2 ^ r * arc d u u' ≤ 2 ^ r * (2 * ε0) := by linarith
    first
    | exact le_of_mul_le_mul_left h2 hp
    | nlinarith [h2, hp]
    | (rcases lt_trichotomy (arc d u u') (2 * ε0) with h3 | h3 | h3
       · exact le_of_lt h3
       · exact le_of_eq h3
       · have h4 := mul_lt_mul_of_pos_right h3 hp
         linarith)

/-- The scored sets grow along the rounds, so the set the search stops with (at the first round that adds nothing) lies
in `U r` for every later `r`. -/
theorem subset_of_le (S : Run k H d ξ ε0 Δbar) {r r' : ℕ} (h : r ≤ r') : S.U r ⊆ S.U r' := by
  first
  | (induction r', h using Nat.le_induction with
     | base => exact Finset.Subset.refl _
     | succ m _ ih => exact fun t ht => S.mono m (ih ht))
  | (obtain ⟨n, rfl⟩ : ∃ n, r' = r + n := ⟨r' - r, by omega⟩
     clear h
     induction n with
     | zero => exact Finset.Subset.refl _
     | succ m ih => exact fun t ht => S.mono (r + m) (ih ht))

/-- Both ends of the path, `θ_0` and `θ_H`, are scored in every round (`pick_zero`, `pick_last`): the hypotheses `0 ∈ U`
and `L ∈ U` of `CertifiedSearch.thm_certified` hold for every `U r`. -/
theorem ends_mem (S : Run k H d ξ ε0 Δbar) (hk : 0 < k) (r : ℕ) : 0 ∈ S.U r ∧ H ∈ S.U r := by
  have h0 : 0 ∈ S.U 0 := by
    rw [S.U_zero]
    exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hk, S.pick_zero⟩
  have hH : H ∈ S.U 0 := by
    rw [S.U_zero]
    exact Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), S.pick_last⟩
  exact ⟨S.subset_of_le (Nat.zero_le r) h0, S.subset_of_le (Nat.zero_le r) hH⟩

/-- A round adds at most one state per gap, and `U r` has at most `|U r| - 1` gaps: the new states inject into `U r`
minus its largest state by their gap's left end. -/
theorem card_new_le (S : Run k H d ξ ε0 Δbar) (r : ℕ) : (S.U (r + 1) \ S.U r).card ≤ (S.U r).card - 1 := by
  have key : ∀ t ∈ S.U (r + 1) \ S.U r,
      ∃ u', Consec (S.U r) (lend (S.U r) t) u' ∧ t = S.mid r (lend (S.U r) t) u' := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    rcases (S.U_succ r t).1 ht.1 with h | ⟨u, u', hc, hns, rfl⟩
    · exact absurd h ht.2
    · obtain ⟨hm1, hm2⟩ := S.mid_lt r u u' hc hns
      rw [lend_eq hc hm1 hm2]
      exact ⟨u', hc, rfl⟩
  by_cases hne : (S.U r).Nonempty
  · obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (S.U r) id hne
    have hinj : Set.InjOn (lend (S.U r)) ((S.U (r + 1) \ S.U r : Finset ℕ) : Set ℕ) := by
      intro t₁ h₁ t₂ h₂ he
      obtain ⟨u₁, hc₁, e₁⟩ := key t₁ (Finset.mem_coe.1 h₁)
      obtain ⟨u₂, hc₂, e₂⟩ := key t₂ (Finset.mem_coe.1 h₂)
      rw [he] at hc₁ e₁
      rw [consec_right hc₁ hc₂] at e₁
      exact e₁.trans e₂.symm
    have himg : (S.U (r + 1) \ S.U r).image (lend (S.U r)) ⊆ (S.U r).erase M := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨u', hc, -⟩ := key t ht
      have h3 : u' ≤ M := hmax u' hc.2.1
      have h4 := hc.2.2.1
      exact Finset.mem_erase.2 ⟨Nat.ne_of_lt (show lend (S.U r) t < M by omega), hc.1⟩
    have h := Finset.card_le_card himg
    rwa [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hM] at h
  · have hz : ¬ 0 < (S.U r).card := fun h => hne (Finset.card_pos.1 h)
    have hsub : S.U (r + 1) \ S.U r ⊆ S.U r := by
      intro t ht
      obtain ⟨u', hc, -⟩ := key t ht
      exact absurd (Finset.card_pos.2 ⟨_, hc.1⟩) hz
    have h := Finset.card_le_card hsub
    omega

/-- **Lem-Rounds (b)(iii), the count.** `|U r| <= 1 + (k - 1) 2^r = k + (k - 1)(2^r - 1)`: the first round scores at
most `k` states and round `r` adds at most `(k - 1) 2^(r-1)`, one per gap. -/
theorem card_le_pow (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) : ∀ r, (S.U r).card ≤ 1 + (k - 1) * 2 ^ r
  | 0 => by
      have h0 : ((Finset.range k).image S.pick).card ≤ (Finset.range k).card := Finset.card_image_le
      rw [Finset.card_range] at h0
      first
      | (rw [S.U_zero, pow_zero]
         omega)
      | (rw [S.U_zero, Nat.pow_zero]
         omega)
  | r + 1 => by
      have ih := card_le_pow S hk r
      have hsub : S.U (r + 1) ⊆ S.U r ∪ (S.U (r + 1) \ S.U r) := by
        intro t ht
        by_cases h : t ∈ S.U r
        · exact Finset.mem_union.2 (Or.inl h)
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨ht, h⟩))
      have h1 := Finset.card_le_card hsub
      have h2 : (S.U r ∪ (S.U (r + 1) \ S.U r)).card ≤ (S.U r).card + (S.U (r + 1) \ S.U r).card := by
        first
        | exact Finset.card_union_le (S.U r) (S.U (r + 1) \ S.U r)
        | (have h := Finset.card_union_add_card_inter (S.U r) (S.U (r + 1) \ S.U r)
           omega)
      have h3 := S.card_new_le r
      have e : (k - 1) * 2 ^ (r + 1) = 2 * ((k - 1) * 2 ^ r) := by
        first
        | (rw [pow_succ]
           ring
           done)
        | (ring
           done)
        | (rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_left_comm]
           done)
      rw [e]
      generalize (k - 1) * 2 ^ r = Q at ih ⊢
      omega

/-- The count in reals, for `r` least with `A/(k-1) + σ <= 2^r 2(ε0 - σ)` (`hmin`): `(|U r| - k)(ε0 - σ) <= 0` if
`r = 0`, and `< A + (k - 1) σ` if `r >= 1`. -/
theorem card_real (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) ≤ 0 ∨
      (((S.U r).card : ℝ) - k) * (ε0 - σ) < arc d 0 H + ((k : ℝ) - 1) * σ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) < ε0 - σ := by linarith
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have h : k - 1 + 1 = k := by omega
    exact_mod_cast h
  have hc' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
  have hR : ((S.U r).card : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) * 2 ^ r := by exact_mod_cast S.card_le_pow hk r
  rw [hc'] at hR
  by_cases h0 : r = 0
  · refine Or.inl ?_
    subst h0
    rw [pow_zero] at hR
    have h1 : ((S.U 0).card : ℝ) - k ≤ 0 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
  · refine Or.inr ?_
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ] at hR
    have h1 := mul_lt_mul_of_pos_right (hmin s (by omega)) hk1
    have hG : (arc d 0 H / ((k : ℝ) - 1) + σ) * ((k : ℝ) - 1) = arc d 0 H + ((k : ℝ) - 1) * σ := by
      first
      | (rw [add_mul, div_mul_cancel₀ _ hk1.ne']
         ring
         done)
      | (have hdm : arc d 0 H = arc d 0 H / ((k : ℝ) - 1) * ((k : ℝ) - 1) := (div_eq_iff hk1.ne').mp rfl
         rw [add_mul, ← hdm]
         ring)
    have h2 : ((S.U (s + 1)).card : ℝ) - k ≤ ((k : ℝ) - 1) * (2 ^ s * 2 - 1) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
    have h4 : 0 < ((k : ℝ) - 1) * (ε0 - σ) := mul_pos hk1 hpos
    linarith

/-- **Lem-Rounds (b)(iii); Prop-SearchCost.** Let `ε0 > σ` and let `r` be `r* = ⌈log₂ ((A/(k-1) + σ)/(2(ε0 - σ)))⌉⁺`,
the least `r` with `A/(k-1) + σ <= 2^r 2(ε0 - σ)` (`hr`, `hmin`). Then round `r + 1` adds nothing, so the search
stops after at most `r* + 1` rounds after the first; it scores `|U| <= 1 + (k - 1) 2^{r*}` states; and
`(|U| - k)(ε0 - σ) <= A + (k - 1) σ <= D + (k - 1) σ`, the division-free form of
`|U| <= k + (A + (k-1)σ)/(ε0 - σ) <= k + (D + (k-1)σ)/(ε0 - σ)`. -/
theorem lem_rounds_b_iii (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hε : σ < ε0) {r : ℕ}
    (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ)))
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    S.U (r + 1) = S.U r ∧ (S.U r).card ≤ 1 + (k - 1) * 2 ^ r ∧
      (((S.U r).card : ℝ) - k) * (ε0 - σ) ≤ arc d 0 H + ((k : ℝ) - 1) * σ ∧
      arc d 0 H + ((k : ℝ) - 1) * σ ≤ D + ((k : ℝ) - 1) * σ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  have hA : 0 ≤ arc d 0 H := arc_nonneg hd 0 H
  have hs := mul_nonneg hk1.le hσ0
  refine ⟨(S.adds_iff r).2 (S.settled_after hk hd hσ hξ hr), S.card_le_pow hk r, ?_, by linarith⟩
  rcases S.card_real hk hε hmin with h | h <;> linarith

/-- **Lem-Rounds (b)(iii), strict; Prop-SearchCost.** With `σ > 0`, `(|U| - k)(ε0 - σ) < A + (k - 1) σ`, that is
`|U| < k + (A + (k-1)σ)/(ε0 - σ)`. (With `σ = 0` the strict form can fail; see the header.) -/
theorem lem_rounds_b_iii_strict (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσpos : 0 < σ)
    (hε : σ < ε0) {r : ℕ} (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < arc d 0 H + ((k : ℝ) - 1) * σ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hA : 0 ≤ arc d 0 H := arc_nonneg hd 0 H
  have hs := mul_pos hk1 hσpos
  rcases S.card_real hk hε hmin with h | h <;> linarith

/-- **Lem-Rounds (b)(iii), the `D`-form strict; Prop-SearchCost**. With `A <= D` and `D >= 1`,
`(|U| - k)(ε0 - σ) < D + (k - 1) σ`, that is `|U| < k + (D + (k-1)σ)/(ε0 - σ)`, WITHOUT `σ > 0`: if `r = 0` then
`|U| <= k`, so the left side is `<= 0 < D <= D + (k - 1) σ`; if `r >= 1` the bound of `card_real` is already strict,
`< A + (k - 1) σ <= D + (k - 1) σ`. It holds for every `r` with `hmin`, so at `r*`. -/
theorem lem_rounds_b_iii_strict_D (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i)
    (hσ : ∀ i, d i ≤ σ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hD : 0 < D) (hε : σ < ε0) {r : ℕ}
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    (((S.U r).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hσ0 : 0 ≤ σ := le_trans (hd 0) (hσ 0)
  have hs := mul_nonneg hk1.le hσ0
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rcases S.card_real hk hε hmin with h | h
  · -- the case `r = 0` of `card_real`: `|U| <= k`
    linarith
  · -- the case `r >= 1` of `card_real`: strict through `A`, and `A <= D`
    linarith

/-- **Lem-Rounds (b)(iii) and Prop-SearchCost for the set the search stops with**. Always `|U| <= |P| = H + 1`. With
`ε0 > σ` and `r` the `r*` of `lem_rounds_b_iii` (`hr`, `hmin`), the search has stopped by round `r*`
(`stopRound <= r*`), and the set it stops with lies in `U r*` (`subset_of_le`), so it has `|U| <= 1 + (k - 1) 2^{r*}`,
`(|U| - k)(ε0 - σ) <= A + (k - 1) σ`, and, for `D >= 1`, `(|U| - k)(ε0 - σ) < D + (k - 1) σ`
(`lem_rounds_b_iii_strict_D`). -/
theorem lem_rounds_b_iii_stop (S : Run k H d ξ ε0 Δbar) (hk : 2 ≤ k) (hd : ∀ i, 0 ≤ d i) (hσ : ∀ i, d i ≤ σ)
    (hξ : 0 ≤ ξ) {D : ℕ} (hAD : arc d 0 H ≤ D) (hε : σ < ε0) {r : ℕ}
    (hr : arc d 0 H / ((k : ℝ) - 1) + σ ≤ 2 ^ r * (2 * (ε0 - σ)))
    (hmin : ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < arc d 0 H / ((k : ℝ) - 1) + σ) :
    S.stopRound ≤ r ∧ (S.U S.stopRound).card ≤ H + 1 ∧ (S.U S.stopRound).card ≤ 1 + (k - 1) * 2 ^ r ∧
      (((S.U S.stopRound).card : ℝ) - k) * (ε0 - σ) ≤ arc d 0 H + ((k : ℝ) - 1) * σ ∧
      (0 < D → (((S.U S.stopRound).card : ℝ) - k) * (ε0 - σ) < D + ((k : ℝ) - 1) * σ) := by
  have hst := S.lem_rounds_b_iii hk hd hσ hξ hAD hε hr hmin
  have hle : S.stopRound ≤ r := S.stopRound_le hst.1
  have hc : (S.U S.stopRound).card ≤ (S.U r).card := Finset.card_le_card (S.subset_of_le hle)
  have hcR : ((S.U S.stopRound).card : ℝ) ≤ ((S.U r).card : ℝ) := by exact_mod_cast hc
  have hpos : (0 : ℝ) ≤ ε0 - σ := by linarith
  have hm : (((S.U S.stopRound).card : ℝ) - k) * (ε0 - σ) ≤ (((S.U r).card : ℝ) - k) * (ε0 - σ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  refine ⟨hle, S.card_le _, Nat.le_trans hc hst.2.1, le_trans hm hst.2.2.1, fun hD => ?_⟩
  exact lt_of_le_of_lt hm (S.lem_rounds_b_iii_strict_D hk hd hσ hAD hD hε hmin)

end Run

/-! ### Existence: `r*`, and a run -/

/-- **Lem-Rounds (b)(iii), `r*` exists.** For `ε0 > σ` and any `G` some `r` has `G <= 2^r 2(ε0 - σ)`, and a least one.
With `G = A/(k-1) + σ` the two conjuncts are the hypotheses `hr` and `hmin` of `lem_rounds_b_iii`. -/
theorem exists_rstar (G : ℝ) (hε : σ < ε0) :
    ∃ r : ℕ, G ≤ 2 ^ r * (2 * (ε0 - σ)) ∧ ∀ j < r, 2 ^ j * (2 * (ε0 - σ)) < G := by
  classical
  have hc : (0 : ℝ) < 2 * (ε0 - σ) := by linarith
  have hex : ∃ r : ℕ, G ≤ 2 ^ r * (2 * (ε0 - σ)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (G / (2 * (ε0 - σ)))
    have h1 : G < (n : ℝ) * (2 * (ε0 - σ)) := (div_lt_iff₀ hc).1 hn
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.le_of_lt (gapRounds_lt_two_pow_aux n)
    have h3 : (n : ℝ) * (2 * (ε0 - σ)) ≤ 2 ^ n * (2 * (ε0 - σ)) := mul_le_mul_of_nonneg_right h2 hc.le
    exact ⟨n, by linarith⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj)⟩

/-- Every gap of `{0, 1}` holds no state, so it is settled. -/
theorem settled_range_two {sc : ℕ → ℝ} {u u' : ℕ} (hc : Consec (Finset.range 2) u u') :
    Settled d ξ ε0 Δbar sc u u' := by
  have h1 := Finset.mem_range.1 hc.1
  have h2 := Finset.mem_range.1 hc.2.1
  have h3 := hc.2.2.1
  unfold Settled
  refine Or.inl ?_
  omega

/-- **A run exists** (private to this proof module: no statement names it). The trivial run with `k = 2` first-round
targets on the path `0, 1` (`H = 1`), for any step lengths and parameters: the first round takes both states (`θ_0` and
`θ_H`), its one gap holds no state, so no later round adds a state; every score is `0`. -/
private noncomputable def trivialRun (d : ℕ → ℝ) (ξ ε0 Δbar : ℝ) : Run 2 1 d ξ ε0 Δbar where
  U := fun _ => Finset.range 2
  sc := fun _ _ => 0
  pick := fun j => j
  mid := fun _ _ _ => 0
  U_zero := by
    first
    | exact (Finset.image_id' (s := Finset.range 2)).symm
    | (show Finset.range 2 = (Finset.range 2).image (fun j => j)
       ext x
       constructor
       · intro hx
         exact Finset.mem_image.2 ⟨x, hx, rfl⟩
       · intro hx
         obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
         exact hj)
  pick_le := by
    intro j hj
    show j ≤ 1
    omega
  pick_zero := rfl
  pick_last := rfl
  pick_near := by
    intro j hj t _
    have h0 : |arc d 0 j - (j : ℝ) * arc d 0 1 / (((2 : ℕ) : ℝ) - 1)| = 0 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · first
        | (simp [arc]; done)
        | rw [gapRounds_arc_self_aux d 0, Nat.cast_zero, zero_mul, zero_div, sub_zero, abs_zero]
      · first
        | (norm_num; done)
        | (have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by
             push_cast
             ring
           rw [h21, Nat.cast_one, one_mul, div_one, sub_self, abs_zero])
    exact le_trans (le_of_eq h0) (abs_nonneg _)
  mid_lt := fun _ _ _ hc hns => (hns (settled_range_two hc)).elim
  mid_near := fun _ _ _ hc hns _ _ _ => (hns (settled_range_two hc)).elim
  U_succ := by
    intro r t
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨u, u', hc, hns, -⟩)
      · exact h
      · exact (hns (settled_range_two hc)).elim
  sc_mono := fun _ _ _ => le_rfl

/-- A run exists, for any step lengths and parameters (`trivialRun`): the hypotheses on a `Run` are satisfiable. -/
theorem run_nonempty (d : ℕ → ℝ) (ξ ε0 Δbar : ℝ) : Nonempty (Run 2 1 d ξ ε0 Δbar) :=
  ⟨trivialRun d ξ ε0 Δbar⟩

end ProveDog.DecisionTheory.L1MDE.GapRounds

#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.arc_succ
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.arc_nonneg
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.arc_mono
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.bracket
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.unsettled_lt
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.settled_mono
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.settled_of_small
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.xi_settle
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.iterate_halves
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.consec_right
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.lend_eq
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.mono
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.le_H
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.card_le
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.adds_iff
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.grow
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.stops
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.exists_stop
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.stopRound_le
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.stopRound_spec
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.pick_within
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.first_gap
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.bisect_halves
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.gap_inv
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.settled_after
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.subset_of_le
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.ends_mem
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.card_new_le
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.card_le_pow
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.card_real
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.lem_rounds_b_iii
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.lem_rounds_b_iii_strict
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.lem_rounds_b_iii_strict_D
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.Run.lem_rounds_b_iii_stop
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.exists_rstar
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.settled_range_two
#print axioms ProveDog.DecisionTheory.L1MDE.GapRounds.run_nonempty
