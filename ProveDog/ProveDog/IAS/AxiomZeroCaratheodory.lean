/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.AxiomZeroCaratheodory
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Data.Int.Star
public import ProveDog.ProveDog.Vendor.Scott1964.MeasurementStructures.Differences.Pair

/-!
# Axm-FiniteSubstrateBounds, Caratheodory form with energy shells: the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.AxiomZeroCaratheodory (the three layers: definitions, statements, proofs). Of the three
layers, this is the proof layer. The definitions (`CPair`, `qC`, `accX`, `accY`, the five legs and their bundle
`CaratheodoryAxiomZero`, `WeakOrder`, the representations, `storeFirst`, `rank`, the models `M0`, `M1` and the
countermodels `N1` to `N5`) live in the Defs layer, `ProveDogDefs.ProveDog.IAS.AxiomZeroCaratheodory`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.IAS.AxiomZeroCaratheodory`, which this module never imports. It imports the Defs layer,
the source's three Mathlib files and the vendored Scott 1964 module (the release copy,
`ProveDog.ProveDog.Vendor.Scott1964`, Apache-2.0, catskillsresearch/scott1964 @ 2c35b7d2; see its VENDORED.md).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`IasCert/Paper/AxiomZeroCaratheodory.lean` (namespace `IasCert.Paper.AxiomZeroCaratheodory`; the ledger row
Paper.AxiomZeroCaratheodory), read in the release namespace `ProveDog.IAS.AxiomZeroCaratheodory`. The source's
definitions are in the Defs layer, verbatim. The statements and the proofs are the source's, verbatim and in its
order; nothing is re-proved. One line is added for Lean v4.36, marked PORT in `storeFirst_cancellation`: a `show`
that restates its two bound variables at P's carrier (the same type by definition), as v4.32 read them. The instances that make `M0` and `M1` models of the legs are proofs, so they stay here,
in the source's places. The source's `#print axioms` lines move after `end`, with full names, one per theorem of the
ledger row (the source printed 27 of the 29; `export_weak_of_repR` and `export_weak_of_shellRepR` are added).

Labels such as Axm-FiniteSubstrateBounds refer to the IAS Book (the canon). The root is posited, never proved: the
module certifies a consistency model of all five legs and one independence countermodel per leg, with the entropy principle derived from the legs.
-/

public section

namespace ProveDog.IAS.AxiomZeroCaratheodory

variable (P : CPair)

/-! ## Balance: an additive quantity sums to zero over a cancellation-shaped list -/

theorem sum_diff (fX : P.X → ℤ) (fY : P.Y → ℤ) (L : List ((P.X × P.Y) × (P.X × P.Y))) :
    (L.map (diff P fX fY)).sum
      = ((L.map (fun p => p.1.1)).map fX).sum + ((L.map (fun p => p.1.2)).map fY).sum
        - ((L.map (fun p => p.2.1)).map fX).sum - ((L.map (fun p => p.2.2)).map fY).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, ih, diff]
    ring

/-- If the X- and Y-coordinates are permutations of each other, an additive quantity balances. -/
theorem balance (fX : P.X → ℤ) (fY : P.Y → ℤ) (L : List ((P.X × P.Y) × (P.X × P.Y)))
    (hX : (L.map (fun p => p.1.1)).Perm (L.map (fun p => p.2.1)))
    (hY : (L.map (fun p => p.1.2)).Perm (L.map (fun p => p.2.2))) :
    (L.map (diff P fX fY)).sum = 0 := by
  rw [sum_diff, (hX.map fX).sum_eq, (hY.map fY).sum_eq]
  ring

/-! ## Necessity: an additive representation satisfies cancellation -/

/-- Weight-and-invariant form: `acc c c'` iff an additive weight does not decrease AND an additive invariant
is preserved. (Additive representations are the case `κ = 0`; the shell form is the case `κ = q`.) Such relations
satisfy cancellation. -/
theorem cancellation_of_weight_invariant (wX : P.X → ℤ) (wY : P.Y → ℤ) (kX : P.X → ℤ) (kY : P.Y → ℤ)
    (h : ∀ c c', P.acc c c' ↔ (wX c.1 + wY c.2 ≤ wX c'.1 + wY c'.2 ∧ kX c.1 + kY c.2 = kX c'.1 + kY c'.2)) :
    Cancellation P := by
  intro ps last hX hY hps
  have bw := balance P wX wY _ hX hY
  have bk := balance P kX kY _ hX hY
  simp only [List.map_cons, List.sum_cons] at bw bk
  have hw : 0 ≤ (ps.map (diff P wX wY)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := ((h p.2 p.1).1 (hps p hp)).1
    simp only [diff]; linarith
  have hk : (ps.map (diff P kX kY)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := ((h p.2 p.1).1 (hps p hp)).2
    simp only [diff]; linarith
  have hlw : diff P wX wY last ≤ 0 := by linarith
  have hlk : diff P kX kY last = 0 := by linarith
  simp only [diff] at hlw hlk
  apply (h last.1 last.2).2
  constructor <;> linarith

/-- **Necessity.** Any additive representation satisfies cancellation. -/
theorem cancellation_of_additive (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) :
    Cancellation P := by
  apply cancellation_of_weight_invariant P (fun x => (SX x : ℤ)) (fun y => (SY y : ℤ)) (fun _ => 0) (fun _ => 0)
  intro c c'
  rw [h c c']
  simp only [add_zero, and_true]
  norm_cast

/-- **Entropy export, derived** from an additive representation (not posited): if the self's entropy falls
along a composite move, the environment's rises. -/
theorem export_of_rep (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  have := (h (x, y) (x', y')).1 hm
  simp only at this
  omega

/-! ## Real-valued entropy (the codomain of the finite representation theorem) -/

/-- An ℕ-valued representation is a real one. -/
theorem additiveRepR_of_additiveRep (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) :
    AdditiveRepR P (fun x => (SX x : ℝ)) (fun y => (SY y : ℝ)) := by
  intro c c'
  rw [h c c']
  dsimp only
  norm_cast

theorem sum_diffR (fX : P.X → ℝ) (fY : P.Y → ℝ) (L : List ((P.X × P.Y) × (P.X × P.Y))) :
    (L.map (diffR P fX fY)).sum
      = ((L.map (fun p => p.1.1)).map fX).sum + ((L.map (fun p => p.1.2)).map fY).sum
        - ((L.map (fun p => p.2.1)).map fX).sum - ((L.map (fun p => p.2.2)).map fY).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, ih, diffR]
    ring

/-- **Necessity, real form.** Any additive real representation satisfies cancellation. -/
theorem cancellation_of_additiveR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) :
    Cancellation P := by
  intro ps last hX hY hps
  have b : ((last :: ps).map (diffR P SX SY)).sum = 0 := by
    rw [sum_diffR, (hX.map SX).sum_eq, (hY.map SY).sum_eq]
    ring
  simp only [List.map_cons, List.sum_cons] at b
  have hs : 0 ≤ (ps.map (diffR P SX SY)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := (h p.2 p.1).1 (hps p hp)
    simp only [diffR]; linarith
  have hl : diffR P SX SY last ≤ 0 := by linarith
  simp only [diffR] at hl
  exact (h last.1 last.2).2 (by linarith)

/-- **Necessity, shell form.** Any shell-wise additive real representation satisfies cancellation. -/
theorem cancellation_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) :
    Cancellation P := by
  intro ps last hX hY hps
  have b : ((last :: ps).map (diffR P SX SY)).sum = 0 := by
    rw [sum_diffR, (hX.map SX).sum_eq, (hY.map SY).sum_eq]
    ring
  have bq := balance P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) _ hX hY
  simp only [List.map_cons, List.sum_cons] at b bq
  have hs : 0 ≤ (ps.map (diffR P SX SY)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := ((h p.2 p.1).1 (hps p hp)).2
    simp only [diffR]; linarith
  have hq : (ps.map (diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)))).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := ((h p.2 p.1).1 (hps p hp)).1
    unfold qC at this
    simp only [diff]
    omega
  have hl : diffR P SX SY last ≤ 0 := by linarith
  have hlq : diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) last = 0 := by linarith
  simp only [diffR] at hl
  simp only [diff] at hlq
  apply (h last.1 last.2).2
  refine ⟨?_, by linarith⟩
  unfold qC
  omega

/-- **Entropy export, real form.** -/
theorem export_of_repR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  have := (h (x, y) (x', y')).1 hm
  simp only at this
  linarith

/-- **Entropy export, weak form, real (z2, 2026-09-29).** Along a composite move the total entropy does not fall:
`S_X x + S_Y y ≤ S_X x' + S_Y y'`, i.e. `ΔS_Y ≥ -ΔS_X`. -/
theorem export_weak_of_repR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) : SX x + SY y ≤ SX x' + SY y' :=
  (h (x, y) (x', y')).1 hm

/-- **Entropy export, weak form, shell (z2, 2026-09-29).** The same for a shell-wise additive entropy. -/
theorem export_weak_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) : SX x + SY y ≤ SX x' + SY y' :=
  ((h (x, y) (x', y')).1 hm).2

/-- **Entropy export, shell form.** -/
theorem export_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  have := ((h (x, y) (x', y')).1 hm).2
  simp only at this
  linarith

/-! ## Cancellation in index form (the encoding of the finite representation theorem) -/

/-- **Our schema implies the index form.** The list of comparisons `i ↦ ((x i, y i), (x (π i), y (σ i)))`
has its X-coordinates permuted by `π` and its Y-coordinates by `σ` (`Equiv.Perm.ofFn_comp_perm`). -/
theorem cancellationFin_of_cancellation (h : Cancellation P) : CancellationFin P := by
  intro n x y π σ hprem
  let pr : Fin (n + 1) → (P.X × P.Y) × (P.X × P.Y) := fun i => ((x i, y i), (x (π i), y (σ i)))
  have hL : List.ofFn pr = pr 0 :: List.ofFn (fun i : Fin n => pr i.succ) := List.ofFn_succ
  have hX : ((List.ofFn pr).map (fun p => p.1.1)).Perm ((List.ofFn pr).map (fun p => p.2.1)) := by
    simp only [List.map_ofFn]
    exact (Equiv.Perm.ofFn_comp_perm π x).symm
  have hY : ((List.ofFn pr).map (fun p => p.1.2)).Perm ((List.ofFn pr).map (fun p => p.2.2)) := by
    simp only [List.map_ofFn]
    exact (Equiv.Perm.ofFn_comp_perm σ y).symm
  rw [hL] at hX hY
  exact h (List.ofFn (fun i : Fin n => pr i.succ)) (pr 0) hX hY (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hprem i.succ (Fin.succ_ne_zero i))

/-! ## Sufficiency for a total preorder: the finite representation theorem, via the vendored Scott 1964 -/

/-- **Sufficiency (CERTIFIED), total-preorder form.** On nonempty finite carriers, a total preorder satisfying
cancellation has an additive real representation. Proof: our accessibility, read as Scott's mixed-pair relation
`V x x' y y' := acc (y, y') (x, x')`, is total and satisfies Scott's pair-permutation cancellation
(`cancellationFin_of_cancellation`; Scott's distinguished index is `0`, `finHead_eq_zero`), so
`Scott1964.MeasurementStructures.theorem_3_1` (vendored, Apache-2.0, catskillsresearch/scott1964@2c35b7d2)
supplies the representation. -/
theorem scott_sufficiency : ScottSufficiencyR := by
  intro Q hF hW _ _ hC
  haveI : Finite Q.X := hF.finX
  haveI : Finite Q.Y := hF.finY
  letI : Fintype Q.X := Fintype.ofFinite _
  letI : Fintype Q.Y := Fintype.ofFinite _
  let V : Q.X → Q.Y → Q.X → Q.Y → Prop := fun x x' y y' => Q.acc (y, y') (x, x')
  have htot : Scott1964.MeasurementStructures.PairTotal V := fun x x' y y' => hW.total (y, y') (x, x')
  have hperm : Scott1964.MeasurementStructures.PairPermutation V := by
    intro n x x' π σ hprem
    have hc := cancellationFin_of_cancellation Q hC n x x' π σ
      (fun i hi => hprem i (by rwa [Scott1964.MeasurementStructures.finHead_eq_zero]))
    show Q.acc (x (Scott1964.MeasurementStructures.finHead n), x' (Scott1964.MeasurementStructures.finHead n))
      (x (π (Scott1964.MeasurementStructures.finHead n)), x' (σ (Scott1964.MeasurementStructures.finHead n)))
    rw [Scott1964.MeasurementStructures.finHead_eq_zero]
    exact hc
  obtain ⟨f, f', hf⟩ := (Scott1964.MeasurementStructures.theorem_3_1 V).2 ⟨htot, hperm⟩
  exact ⟨f, f', fun c c' => hf c'.1 c'.2 c.1 c.2⟩

/-! ## The store-first order: from shell comparison to a total preorder -/

/-- The store-first order of a shell order is a total preorder. -/
theorem storeFirst_weakOrder [h : ShellOrder P] : WeakOrder (storeFirst P) where
  refl c := Or.inr ⟨rfl, h.refl c⟩
  trans a b c hab hbc := by
    have hab' : qC P a < qC P b ∨ (qC P a = qC P b ∧ P.acc a b) := hab
    have hbc' : qC P b < qC P c ∨ (qC P b = qC P c ∧ P.acc b c) := hbc
    show qC P a < qC P c ∨ (qC P a = qC P c ∧ P.acc a c)
    rcases hab' with h1 | ⟨h1, h1'⟩ <;> rcases hbc' with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (lt_of_lt_of_eq h1 h2)
    · exact Or.inl (lt_of_eq_of_lt h1 h2)
    · exact Or.inr ⟨h1.trans h2, h.trans _ _ _ h1' h2'⟩
  total a b := by
    show (qC P a < qC P b ∨ (qC P a = qC P b ∧ P.acc a b)) ∨ (qC P b < qC P a ∨ (qC P b = qC P a ∧ P.acc b a))
    rcases lt_trichotomy (qC P a) (qC P b) with hl | he | hg
    · exact Or.inl (Or.inl hl)
    · rcases h.shellTotal a b he with h1 | h1
      · exact Or.inl (Or.inr ⟨he, h1⟩)
      · exact Or.inr (Or.inr ⟨he.symm, h1⟩)
    · exact Or.inr (Or.inl hg)

/-- **Shell cancellation implies store-first cancellation.** By `balance` on the store, the premises (each weakly
store-increasing from right to left) and the last comparison net to zero; so either the last comparison strictly
raises the store, or every premise and the last comparison stay on one shell, where the shell cancellation
applies. -/
theorem storeFirst_cancellation (hC : Cancellation P) : Cancellation (storeFirst P) := by
  -- PORT: the two bound variables are restated at P's carrier (`storeFirst P`'s, by definition); under Lean v4.36
  -- `simp` would not unfold `storeFirst` to match `List.map_cons` and `diff` at them. The proof is otherwise unchanged.
  show ∀ (ps : List ((P.X × P.Y) × (P.X × P.Y))) (last : (P.X × P.Y) × (P.X × P.Y)), _
  intro ps last hX hY hps
  have bq := balance P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) (last :: ps) hX hY
  simp only [List.map_cons, List.sum_cons] at bq
  have hnn : ∀ z ∈ ps.map (diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ))), 0 ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have hp' : qC P p.2 < qC P p.1 ∨ (qC P p.2 = qC P p.1 ∧ P.acc p.2 p.1) := hps p hp
    simp only [diff]
    unfold qC at hp'
    rcases hp' with h1 | ⟨h1, _⟩ <;> omega
  have hsum : 0 ≤ (ps.map (diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)))).sum := List.sum_nonneg hnn
  have hlast : diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) last ≤ 0 := by linarith
  show qC P last.1 < qC P last.2 ∨ (qC P last.1 = qC P last.2 ∧ P.acc last.1 last.2)
  by_cases hlt : qC P last.1 < qC P last.2
  · exact Or.inl hlt
  · right
    have heq : qC P last.1 = qC P last.2 := by
      simp only [diff] at hlast
      unfold qC at hlt ⊢
      omega
    refine ⟨heq, ?_⟩
    have hd0 : diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) last = 0 := by
      simp only [diff]
      unfold qC at heq
      omega
    have hs0 : (ps.map (diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)))).sum = 0 := by linarith
    apply hC ps last hX hY
    intro p hp
    have hmem : diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) p
        ∈ ps.map (diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ))) := List.mem_map.2 ⟨p, hp, rfl⟩
    have hle := List.single_le_sum hnn _ hmem
    have hge := hnn _ hmem
    have hz : diff P (fun x => (P.qX x : ℤ)) (fun y => (P.qY y : ℤ)) p = 0 := by linarith
    have hp' : qC P p.2 < qC P p.1 ∨ (qC P p.2 = qC P p.1 ∧ P.acc p.2 p.1) := hps p hp
    rcases hp' with h1 | ⟨_, h1⟩
    · exfalso
      simp only [diff] at hz
      unfold qC at h1
      omega
    · exact h1

/-- **Sufficiency, shell form (CERTIFIED).** On nonempty finite carriers, a shell order obeying the first law and
cancellation has a shell-wise additive real entropy: Scott's theorem represents the store-first order, and the
representation, read within each shell, represents `acc`. -/
theorem shell_sufficiency [hF : FiniteCarrier P] [ShellOrder P] [hL : FirstLaw P] [Nonempty P.X] [Nonempty P.Y]
    (hC : Cancellation P) : ∃ SX SY, ShellRepR P SX SY := by
  haveI : FiniteCarrier (storeFirst P) := ⟨hF.finX, hF.finY⟩
  haveI : WeakOrder (storeFirst P) := storeFirst_weakOrder P
  haveI : Nonempty (storeFirst P).X := inferInstanceAs (Nonempty P.X)
  haveI : Nonempty (storeFirst P).Y := inferInstanceAs (Nonempty P.Y)
  obtain ⟨SX, SY, hr⟩ := scott_sufficiency (storeFirst P) (storeFirst_cancellation P hC)
  refine ⟨SX, SY, fun c c' => ?_⟩
  have hr' := hr c c'
  constructor
  · intro hacc
    have hq : qC P c = qC P c' := hL.conserve c c' hacc
    exact ⟨hq, hr'.1 (Or.inr ⟨hq, hacc⟩)⟩
  · rintro ⟨hq, hs⟩
    have h2 : qC P c < qC P c' ∨ (qC P c = qC P c' ∧ P.acc c c') := hr'.2 hs
    rcases h2 with hlt | ⟨_, hacc⟩
    · exact absurd hq (ne_of_lt hlt)
    · exact hacc

/-- **The entropy principle, finite shell form (CERTIFIED).** Under the five legs of the Caratheodory-form
Axiom-0 (no entropy symbol in any of them), on nonempty carriers a shell-wise additive real entropy EXISTS that
characterises accessibility. -/
theorem entropy_exists [h : CaratheodoryAxiomZero P] [Nonempty P.X] [Nonempty P.Y] :
    ∃ SX SY, ShellRepR P SX SY :=
  shell_sufficiency P h.cancel

/-- **The characterisation (CERTIFIED).** For a finite shell order obeying the first law, on nonempty carriers,
cancellation holds iff a shell-wise additive real entropy exists. -/
theorem cancellation_iff_entropy [FiniteCarrier P] [ShellOrder P] [FirstLaw P] [Nonempty P.X] [Nonempty P.Y] :
    Cancellation P ↔ ∃ SX SY, ShellRepR P SX SY :=
  ⟨fun hc => shell_sufficiency P hc, fun ⟨SX, SY, hr⟩ => cancellation_of_shellRepR P SX SY hr⟩

/-- **Entropy export, DERIVED from accessibility (CERTIFIED).** Under the five legs, there is a shell-wise
additive entropy such that whenever the self's entropy falls along a composite move, the environment's rises. -/
theorem entropy_export_derived [CaratheodoryAxiomZero P] [Nonempty P.X] [Nonempty P.Y] :
    ∃ SX SY, ShellRepR P SX SY ∧
      ∀ {x x' : P.X} {y y' : P.Y}, P.acc (x, y) (x', y') → SX x' < SX x → SY y < SY y' := by
  obtain ⟨SX, SY, hr⟩ := entropy_exists P
  exact ⟨SX, SY, hr, fun hm hd => export_of_shellRepR P SX SY hr hm hd⟩

/-! ## Derived structure -/

/-- Consistency is DERIVED: a self move and an environment move compose to a composite move. -/
theorem consistency_derived [h : ShellOrder P] {x x' : P.X} {y y' : P.Y} (hx : accX P x x') (hy : accY P y y') :
    P.acc (x, y) (x', y') :=
  h.trans _ _ _ (hx y) (hy x')

open Classical in
/-- **Ordinal entropy is a theorem.** Under shell comparison and the first law, `c` reaches `c'` exactly when they
share a shell and the rank of `c` within the shell is at most that of `c'`. -/
theorem rank_characterises [Fintype (P.X × P.Y)] [h : ShellOrder P] [hf : FirstLaw P] (c c' : P.X × P.Y) :
    P.acc c c' ↔ qC P c = qC P c' ∧ rank P c ≤ rank P c' := by
  -- strict lower sets within a shell are monotone along acc inside that shell
  have sub : ∀ a b, P.acc a b → qC P a = qC P b →
      Finset.univ.filter (fun d => qC P d = qC P a ∧ P.acc d a ∧ ¬ P.acc a d)
        ⊆ Finset.univ.filter (fun d => qC P d = qC P b ∧ P.acc d b ∧ ¬ P.acc b d) := by
    intro a b hab hq d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨hd.1.trans hq, h.trans _ _ _ hd.2.1 hab, fun hbd => hd.2.2 (h.trans _ _ _ hab hbd)⟩
  constructor
  · intro hcc
    have hq := hf.conserve c c' hcc
    exact ⟨hq, Finset.card_le_card (sub c c' hcc hq)⟩
  · rintro ⟨hq, hle⟩
    by_contra hn
    have hc'c : P.acc c' c := (h.shellTotal c c' hq).resolve_left hn
    have hss : Finset.univ.filter (fun d => qC P d = qC P c' ∧ P.acc d c' ∧ ¬ P.acc c' d)
        ⊂ Finset.univ.filter (fun d => qC P d = qC P c ∧ P.acc d c ∧ ¬ P.acc c d) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨sub c' c hc'c hq.symm, fun heq => ?_⟩
      have hmem : c' ∈ Finset.univ.filter (fun d => qC P d = qC P c ∧ P.acc d c ∧ ¬ P.acc c d) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hq.symm, hc'c, hn⟩
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2 (h.refl c')
    unfold rank at hle
    exact absurd (lt_of_le_of_lt hle (Finset.card_lt_card hss)) (lt_irrefl _)

/-! ## Consistency models -/

theorem m0_rep : AdditiveRep M0 (fun x => x.toNat) (fun y => y.toNat) := fun _ _ => Iff.rfl

instance : FiniteCarrier M0 := ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool)⟩
instance : ShellOrder M0 :=
  ⟨fun _ => le_refl _, fun _ _ _ h1 h2 => le_trans h1 h2, fun _ _ _ => le_total _ _⟩
instance : FirstLaw M0 := ⟨fun _ _ _ => rfl⟩
instance : Irreversible M0 := ⟨⟨(false, false), (true, false), by simp [M0], by simp [M0]⟩⟩

/-- The five legs are jointly satisfiable. -/
theorem caratheodoryAxiomZero_satisfiable : Nonempty (CaratheodoryAxiomZero M0) :=
  ⟨{ toFiniteCarrier := inferInstance, toShellOrder := inferInstance, toFirstLaw := inferInstance,
     toIrreversible := inferInstance, cancel := cancellation_of_additive M0 _ _ m0_rep }⟩

theorem m1_shell (a b : Fin 4 × Fin 4) (hq : qC M1 a = qC M1 b) : bv a.1 + bv a.2 = bv b.1 + bv b.2 := by
  simp only [qC, bv] at hq ⊢
  exact_mod_cast hq

instance : FiniteCarrier M1 := ⟨inferInstanceAs (Finite (Fin 4)), inferInstanceAs (Finite (Fin 4))⟩
instance : ShellOrder M1 where
  refl _ := ⟨le_refl _, rfl⟩
  trans _ _ _ h1 h2 := ⟨le_trans h1.1 h2.1, h1.2.trans h2.2⟩
  shellTotal a b hq := by
    have hq' := m1_shell a b hq
    rcases le_total (bv a.1) (bv b.1) with h | h
    · exact Or.inl ⟨h, hq'⟩
    · exact Or.inr ⟨h, hq'.symm⟩
instance : FirstLaw M1 where
  conserve c c' h := by
    obtain ⟨_, h2⟩ := h
    simp only [qC]
    simp only [bv] at h2
    exact_mod_cast h2
instance : Irreversible M1 :=
  ⟨⟨((0 : Fin 4), (3 : Fin 4)), ((2 : Fin 4), (1 : Fin 4)),
    by show m1acc _ _; unfold m1acc bv; decide, by show ¬ m1acc _ _; unfold m1acc bv; decide⟩⟩

theorem m1_cancel : Cancellation M1 :=
  cancellation_of_weight_invariant M1 (fun x => bv x) (fun _ => 0) (fun x => bv x) (fun y => bv y)
    (fun c c' => by show m1acc c c' ↔ _; simp only [m1acc, add_zero])

/-- The five legs are jointly satisfiable with a NON-CONSTANT store. -/
theorem caratheodoryAxiomZero_satisfiable_varying : Nonempty (CaratheodoryAxiomZero M1) :=
  ⟨{ toFiniteCarrier := inferInstance, toShellOrder := inferInstance, toFirstLaw := inferInstance,
     toIrreversible := inferInstance, cancel := m1_cancel }⟩

/-- In the battery/grid model the composite store takes different values: there is more than one shell. -/
theorem battery_store_varies : qC M1 ((0 : Fin 4), (3 : Fin 4)) ≠ qC M1 ((0 : Fin 4), (0 : Fin 4)) := by
  decide

/-- **The self's store moves.** Charging from (0,3) to (2,1) is a composite move on the shell of total store 3,
and it raises the battery's store by 2 units, taken from the grid: the cost of the move is not zero. -/
theorem battery_charging_moves_store :
    M1.acc ((0 : Fin 4), (3 : Fin 4)) ((2 : Fin 4), (1 : Fin 4)) ∧
      M1.qX (2 : Fin 4) = M1.qX (0 : Fin 4) + 2 := by
  refine ⟨?_, by decide⟩
  show m1acc _ _
  unfold m1acc bv
  decide

/-! ## Independence: each leg fails in a model of the other four -/

theorem n1_weak : ShellOrder N1 :=
  ⟨fun _ => le_refl _, fun _ _ _ h1 h2 => le_trans h1 h2, fun _ _ _ => le_total _ _⟩
theorem n1_first : FirstLaw N1 := ⟨fun _ _ _ => rfl⟩
theorem n1_irrev : Irreversible N1 :=
  ⟨⟨((0 : ℕ), (0 : ℕ)), ((1 : ℕ), (0 : ℕ)), by simp [N1], by simp [N1]⟩⟩
theorem n1_cancel : Cancellation N1 := cancellation_of_additive N1 id id (fun _ _ => Iff.rfl)
theorem finiteCarrier_independent : IsEmpty (FiniteCarrier N1) :=
  ⟨fun h => by
    haveI : Finite ℕ := h.finX
    exact not_finite ℕ⟩

theorem n2_finite : FiniteCarrier N2 := ⟨inferInstanceAs (Finite (Fin 3)), inferInstanceAs (Finite Unit)⟩
theorem n2_first : FirstLaw N2 := ⟨fun _ _ _ => rfl⟩
theorem n2_irrev : Irreversible N2 :=
  ⟨⟨((0 : Fin 3), ()), ((1 : Fin 3), ()), by simp [N2], by simp [N2]⟩⟩
theorem n2_cancel : Cancellation N2 :=
  cancellation_of_weight_invariant N2 (fun x => (![0, 1, 0] x : ℤ)) (fun _ => 0)
    (fun x => (![0, 0, 1] x : ℤ)) (fun _ => 0) (fun c c' => by simp [N2])
/-- The two incomparable states lie on the same shell. -/
theorem n2_same_shell : qC N2 ((0 : Fin 3), ()) = qC N2 ((2 : Fin 3), ()) := rfl
theorem shellOrder_independent : IsEmpty (ShellOrder N2) :=
  ⟨fun h => by
    rcases h.shellTotal ((0 : Fin 3), ()) ((2 : Fin 3), ()) n2_same_shell with h02 | h20
    · simp [N2] at h02
    · simp [N2] at h20⟩

theorem n3_finite : FiniteCarrier N3 := ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool)⟩
theorem n3_weak : ShellOrder N3 :=
  ⟨fun _ => le_refl _, fun _ _ _ h1 h2 => le_trans h1 h2, fun _ _ _ => le_total _ _⟩
theorem n3_irrev : Irreversible N3 := ⟨⟨(false, false), (true, false), by simp [N3], by simp [N3]⟩⟩
theorem n3_cancel : Cancellation N3 :=
  cancellation_of_additive N3 (fun x => x.toNat) (fun y => y.toNat) (fun _ _ => Iff.rfl)
theorem firstLaw_independent : IsEmpty (FirstLaw N3) :=
  ⟨fun h => by
    have hc := h.conserve (false, false) (true, false) (by simp [N3])
    simp [qC, N3] at hc⟩

theorem n4_finite : FiniteCarrier N4 := ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool)⟩
theorem n4_weak : ShellOrder N4 := ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => Or.inl trivial⟩
theorem n4_first : FirstLaw N4 := ⟨fun _ _ _ => rfl⟩
theorem n4_cancel : Cancellation N4 := fun _ _ _ _ _ => trivial
theorem irreversible_independent : IsEmpty (Irreversible N4) :=
  ⟨fun h => by
    obtain ⟨_, _, _, hn⟩ := h.asym
    exact hn trivial⟩

theorem n5_finite : FiniteCarrier N5 := ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool)⟩
theorem n5_weak : ShellOrder N5 :=
  ⟨fun _ => le_refl _, fun _ _ _ h1 h2 => le_trans h1 h2, fun _ _ _ => le_total _ _⟩
theorem n5_first : FirstLaw N5 := ⟨fun _ _ _ => rfl⟩
theorem n5_irrev : Irreversible N5 :=
  ⟨⟨(false, false), (true, false), by simp [N5, N5r], by simp [N5, N5r]⟩⟩
theorem cancellation_independent : ¬ Cancellation N5 := by
  intro h
  have := h [((false, true), (true, true))] ((true, false), (false, false))
    (by show List.Perm [true, false] [false, true]; decide)
    (by show List.Perm [false, true] [false, true]; decide)
    (by intro p hp; simp at hp; subst hp; simp [N5, N5r])
  simp [N5, N5r] at this

end ProveDog.IAS.AxiomZeroCaratheodory

#print axioms ProveDog.IAS.AxiomZeroCaratheodory.caratheodoryAxiomZero_satisfiable
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.caratheodoryAxiomZero_satisfiable_varying
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.battery_store_varies
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.battery_charging_moves_store
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_of_additive
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_of_weight_invariant
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_of_shellRepR
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.export_of_rep
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.consistency_derived
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.rank_characterises
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.finiteCarrier_independent
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.shellOrder_independent
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.firstLaw_independent
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.irreversible_independent
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_independent
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.additiveRepR_of_additiveRep
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_of_additiveR
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.export_of_repR
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.export_of_shellRepR
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellationFin_of_cancellation
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.scott_sufficiency
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.storeFirst_weakOrder
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.storeFirst_cancellation
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.shell_sufficiency
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.entropy_exists
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.cancellation_iff_entropy
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.entropy_export_derived
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.export_weak_of_repR
#print axioms ProveDog.IAS.AxiomZeroCaratheodory.export_weak_of_shellRepR
