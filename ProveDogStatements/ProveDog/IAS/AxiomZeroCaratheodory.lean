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

/-!
# Axm-FiniteSubstrateBounds, Caratheodory form with energy shells: the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.AxiomZeroCaratheodory (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

Split from ProveDog's v4.32 development module `IasCert/Paper/AxiomZeroCaratheodory.lean` (the ledger row
Paper.AxiomZeroCaratheodory), after the proofs. The names move from `IasCert.Paper.AxiomZeroCaratheodory` to
`ProveDog.IAS.AxiomZeroCaratheodory`; the statements are otherwise unchanged, in the source's order: the balance
lemmas; necessity (`cancellation_of_weight_invariant`, `cancellation_of_additive`, the real and shell forms) and
entropy export; the index form; sufficiency through the vendored Scott 1964 theorem (`scott_sufficiency`) and the
store-first order (`storeFirst_weakOrder`, `storeFirst_cancellation`, `shell_sufficiency`); the entropy principle
(`entropy_exists`, `cancellation_iff_entropy`, `entropy_export_derived`); `consistency_derived` and
`rank_characterises`; the consistency models (`caratheodoryAxiomZero_satisfiable`, `_varying`, the battery facts);
and one independence countermodel per leg. The 29 theorems of the ledger row and their helpers are all here.

Labels such as Axm-FiniteSubstrateBounds refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.AxiomZeroCaratheodory

variable (P : CPair)

theorem sum_diff (fX : P.X → ℤ) (fY : P.Y → ℤ) (L : List ((P.X × P.Y) × (P.X × P.Y))) :
    (L.map (diff P fX fY)).sum
      = ((L.map (fun p => p.1.1)).map fX).sum + ((L.map (fun p => p.1.2)).map fY).sum
        - ((L.map (fun p => p.2.1)).map fX).sum - ((L.map (fun p => p.2.2)).map fY).sum := by
  sorry

/-- If the X- and Y-coordinates are permutations of each other, an additive quantity balances. -/
theorem balance (fX : P.X → ℤ) (fY : P.Y → ℤ) (L : List ((P.X × P.Y) × (P.X × P.Y)))
    (hX : (L.map (fun p => p.1.1)).Perm (L.map (fun p => p.2.1)))
    (hY : (L.map (fun p => p.1.2)).Perm (L.map (fun p => p.2.2))) :
    (L.map (diff P fX fY)).sum = 0 := by
  sorry

/-- Weight-and-invariant form: `acc c c'` iff an additive weight does not decrease AND an additive invariant
is preserved. (Additive representations are the case `κ = 0`; the shell form is the case `κ = q`.) Such relations
satisfy cancellation. -/
theorem cancellation_of_weight_invariant (wX : P.X → ℤ) (wY : P.Y → ℤ) (kX : P.X → ℤ) (kY : P.Y → ℤ)
    (h : ∀ c c', P.acc c c' ↔ (wX c.1 + wY c.2 ≤ wX c'.1 + wY c'.2 ∧ kX c.1 + kY c.2 = kX c'.1 + kY c'.2)) :
    Cancellation P := by
  sorry

/-- **Necessity.** Any additive representation satisfies cancellation. -/
theorem cancellation_of_additive (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) :
    Cancellation P := by
  sorry

/-- **Entropy export, derived** from an additive representation (not posited): if the self's entropy falls
along a composite move, the environment's rises. -/
theorem export_of_rep (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  sorry

/-- An ℕ-valued representation is a real one. -/
theorem additiveRepR_of_additiveRep (SX : P.X → ℕ) (SY : P.Y → ℕ) (h : AdditiveRep P SX SY) :
    AdditiveRepR P (fun x => (SX x : ℝ)) (fun y => (SY y : ℝ)) := by
  sorry

theorem sum_diffR (fX : P.X → ℝ) (fY : P.Y → ℝ) (L : List ((P.X × P.Y) × (P.X × P.Y))) :
    (L.map (diffR P fX fY)).sum
      = ((L.map (fun p => p.1.1)).map fX).sum + ((L.map (fun p => p.1.2)).map fY).sum
        - ((L.map (fun p => p.2.1)).map fX).sum - ((L.map (fun p => p.2.2)).map fY).sum := by
  sorry

/-- **Necessity, real form.** Any additive real representation satisfies cancellation. -/
theorem cancellation_of_additiveR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) :
    Cancellation P := by
  sorry

/-- **Necessity, shell form.** Any shell-wise additive real representation satisfies cancellation. -/
theorem cancellation_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) :
    Cancellation P := by
  sorry

/-- **Entropy export, real form.** -/
theorem export_of_repR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  sorry

/-- **Entropy export, weak form, real (z2, 2026-09-29).** Along a composite move the total entropy does not fall:
`S_X x + S_Y y ≤ S_X x' + S_Y y'`, i.e. `ΔS_Y ≥ -ΔS_X`. -/
theorem export_weak_of_repR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : AdditiveRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) : SX x + SY y ≤ SX x' + SY y' := by
  sorry

/-- **Entropy export, weak form, shell (z2, 2026-09-29).** The same for a shell-wise additive entropy. -/
theorem export_weak_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) : SX x + SY y ≤ SX x' + SY y' := by
  sorry

/-- **Entropy export, shell form.** -/
theorem export_of_shellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) (h : ShellRepR P SX SY) {x x' : P.X} {y y' : P.Y}
    (hm : P.acc (x, y) (x', y')) (hdesc : SX x' < SX x) : SY y < SY y' := by
  sorry

/-- **Our schema implies the index form.** The list of comparisons `i ↦ ((x i, y i), (x (π i), y (σ i)))`
has its X-coordinates permuted by `π` and its Y-coordinates by `σ` (`Equiv.Perm.ofFn_comp_perm`). -/
theorem cancellationFin_of_cancellation (h : Cancellation P) : CancellationFin P := by
  sorry

/-- **Sufficiency (CERTIFIED), total-preorder form.** On nonempty finite carriers, a total preorder satisfying
cancellation has an additive real representation, by the vendored Scott 1964 `theorem_3_1`. -/
theorem scott_sufficiency : ScottSufficiencyR := by
  sorry

/-- The store-first order of a shell order is a total preorder. -/
theorem storeFirst_weakOrder [h : ShellOrder P] : WeakOrder (storeFirst P) := by
  sorry

/-- **Shell cancellation implies store-first cancellation.** -/
theorem storeFirst_cancellation (hC : Cancellation P) : Cancellation (storeFirst P) := by
  sorry

/-- **Sufficiency, shell form (CERTIFIED).** On nonempty finite carriers, a shell order obeying the first law and
cancellation has a shell-wise additive real entropy. -/
theorem shell_sufficiency [hF : FiniteCarrier P] [ShellOrder P] [hL : FirstLaw P] [Nonempty P.X] [Nonempty P.Y]
    (hC : Cancellation P) : ∃ SX SY, ShellRepR P SX SY := by
  sorry

/-- **The entropy principle, finite shell form (CERTIFIED).** Under the five legs of the Caratheodory-form
Axiom-0 (no entropy symbol in any of them), on nonempty carriers a shell-wise additive real entropy EXISTS that
characterises accessibility. -/
theorem entropy_exists [h : CaratheodoryAxiomZero P] [Nonempty P.X] [Nonempty P.Y] :
    ∃ SX SY, ShellRepR P SX SY := by
  sorry

/-- **The characterisation (CERTIFIED).** For a finite shell order obeying the first law, on nonempty carriers,
cancellation holds iff a shell-wise additive real entropy exists. -/
theorem cancellation_iff_entropy [FiniteCarrier P] [ShellOrder P] [FirstLaw P] [Nonempty P.X] [Nonempty P.Y] :
    Cancellation P ↔ ∃ SX SY, ShellRepR P SX SY := by
  sorry

/-- **Entropy export, DERIVED from accessibility (CERTIFIED).** Under the five legs, there is a shell-wise
additive entropy such that whenever the self's entropy falls along a composite move, the environment's rises. -/
theorem entropy_export_derived [CaratheodoryAxiomZero P] [Nonempty P.X] [Nonempty P.Y] :
    ∃ SX SY, ShellRepR P SX SY ∧
      ∀ {x x' : P.X} {y y' : P.Y}, P.acc (x, y) (x', y') → SX x' < SX x → SY y < SY y' := by
  sorry

/-- Consistency is DERIVED: a self move and an environment move compose to a composite move. -/
theorem consistency_derived [h : ShellOrder P] {x x' : P.X} {y y' : P.Y} (hx : accX P x x') (hy : accY P y y') :
    P.acc (x, y) (x', y') := by
  sorry

open Classical in
/-- **Ordinal entropy is a theorem.** Under shell comparison and the first law, `c` reaches `c'` exactly when they
share a shell and the rank of `c` within the shell is at most that of `c'`. -/
theorem rank_characterises [Fintype (P.X × P.Y)] [h : ShellOrder P] [hf : FirstLaw P] (c c' : P.X × P.Y) :
    P.acc c c' ↔ qC P c = qC P c' ∧ rank P c ≤ rank P c' := by
  sorry

theorem m0_rep : AdditiveRep M0 (fun x => x.toNat) (fun y => y.toNat) := by
  sorry

/-- The five legs are jointly satisfiable. -/
theorem caratheodoryAxiomZero_satisfiable : Nonempty (CaratheodoryAxiomZero M0) := by
  sorry

theorem m1_shell (a b : Fin 4 × Fin 4) (hq : qC M1 a = qC M1 b) : bv a.1 + bv a.2 = bv b.1 + bv b.2 := by
  sorry

theorem m1_cancel : Cancellation M1 := by
  sorry

/-- The five legs are jointly satisfiable with a NON-CONSTANT store. -/
theorem caratheodoryAxiomZero_satisfiable_varying : Nonempty (CaratheodoryAxiomZero M1) := by
  sorry

/-- In the battery/grid model the composite store takes different values: there is more than one shell. -/
theorem battery_store_varies : qC M1 ((0 : Fin 4), (3 : Fin 4)) ≠ qC M1 ((0 : Fin 4), (0 : Fin 4)) := by
  sorry

/-- **The self's store moves.** Charging from (0,3) to (2,1) is a composite move on the shell of total store 3,
and it raises the battery's store by 2 units, taken from the grid: the cost of the move is not zero. -/
theorem battery_charging_moves_store :
    M1.acc ((0 : Fin 4), (3 : Fin 4)) ((2 : Fin 4), (1 : Fin 4)) ∧
      M1.qX (2 : Fin 4) = M1.qX (0 : Fin 4) + 2 := by
  sorry

theorem n1_weak : ShellOrder N1 := by
  sorry
theorem n1_first : FirstLaw N1 := by
  sorry
theorem n1_irrev : Irreversible N1 := by
  sorry
theorem n1_cancel : Cancellation N1 := by
  sorry
theorem finiteCarrier_independent : IsEmpty (FiniteCarrier N1) := by
  sorry

theorem n2_finite : FiniteCarrier N2 := by
  sorry
theorem n2_first : FirstLaw N2 := by
  sorry
theorem n2_irrev : Irreversible N2 := by
  sorry
theorem n2_cancel : Cancellation N2 := by
  sorry
/-- The two incomparable states lie on the same shell. -/
theorem n2_same_shell : qC N2 ((0 : Fin 3), ()) = qC N2 ((2 : Fin 3), ()) := by
  sorry
theorem shellOrder_independent : IsEmpty (ShellOrder N2) := by
  sorry

theorem n3_finite : FiniteCarrier N3 := by
  sorry
theorem n3_weak : ShellOrder N3 := by
  sorry
theorem n3_irrev : Irreversible N3 := by
  sorry
theorem n3_cancel : Cancellation N3 := by
  sorry
theorem firstLaw_independent : IsEmpty (FirstLaw N3) := by
  sorry

theorem n4_finite : FiniteCarrier N4 := by
  sorry
theorem n4_weak : ShellOrder N4 := by
  sorry
theorem n4_first : FirstLaw N4 := by
  sorry
theorem n4_cancel : Cancellation N4 := by
  sorry
theorem irreversible_independent : IsEmpty (Irreversible N4) := by
  sorry

theorem n5_finite : FiniteCarrier N5 := by
  sorry
theorem n5_weak : ShellOrder N5 := by
  sorry
theorem n5_first : FirstLaw N5 := by
  sorry
theorem n5_irrev : Irreversible N5 := by
  sorry
theorem cancellation_independent : ¬ Cancellation N5 := by
  sorry

end ProveDog.IAS.AxiomZeroCaratheodory
