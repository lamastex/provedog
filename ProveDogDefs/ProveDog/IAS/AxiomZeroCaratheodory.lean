/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.NhdsWithin

/-!
# Axm-FiniteSubstrateBounds, Caratheodory form with energy shells: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.AxiomZeroCaratheodory (the three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.IAS.AxiomZeroCaratheodory`) and the proof layer
(`ProveDog.ProveDog.IAS.AxiomZeroCaratheodory`). It holds no theorem and no instance.

Split from ProveDog's v4.32 development module `IasCert/Paper/AxiomZeroCaratheodory.lean` (namespace
`IasCert.Paper.AxiomZeroCaratheodory`; the ledger row Paper.AxiomZeroCaratheodory). The definitions are moved here
verbatim, in source order, into the namespace `ProveDog.IAS.AxiomZeroCaratheodory`: the self/environment pair
`CPair` (finite carriers X and Y, the composite accessibility `acc` on X x Y, the stores qX and qY), the composite
store `qC`, the isolated moves `accX` and `accY`, the five legs (`FiniteCarrier`, `ShellOrder`, `FirstLaw`,
`Irreversible`, `Cancellation`) and their bundle `CaratheodoryAxiomZero`, the total preorder `WeakOrder` (not a leg),
the representations (`AdditiveRep`, `AdditiveRepR`, `ShellRepR`) with their differences (`diff`, `diffR`), the two
sufficiency statements kept as definitions (`ScottSufficiency`, `ScottSufficiencyR`), the index form
`CancellationFin`, the store-first order `storeFirst`, the within-shell `rank`, the consistency models `M0` and `M1`
(with `bv` and `m1acc`) and the independence countermodels `N1` to `N5` (with `N5r`). No definition body uses a
theorem of the module. The instances that make `M0` and `M1` models are proofs, so they live in the proof layer.

IMPORTS. The source imported three Mathlib files and the vendored Scott 1964 module
`IasCert.Vendor.Scott1964.MeasurementStructures.Differences.Pair`; its definitions use the reals through that
import. This layer imports the source's three Mathlib files and the Mathlib files of the vendored closure (the
release copy, `ProveDog.ProveDog.Vendor.Scott1964`, VENDORED.md), never the vendored module itself, so the Mathlib
environment is the source's and no proof-library module enters the Defs layer's closure.

Labels such as Axm-FiniteSubstrateBounds refer to the IAS Book (the canon). The root is posited, never proved: the
module certifies a consistency model of all five legs (with constant and with non-constant store) and one
independence countermodel per leg, with the entropy principle derived from the legs.
-/

@[expose] public section

namespace ProveDog.IAS.AxiomZeroCaratheodory

/-- A self/environment pair presented by composite accessibility alone, with stores. -/
structure CPair where
  X   : Type
  Y   : Type
  acc : X × Y → X × Y → Prop
  qX  : X → ℕ
  qY  : Y → ℕ

variable (P : CPair)

/-- The composite store (additive over the product); the energy shell of `c` is the level set of `qC` through it. -/
def qC (c : P.X × P.Y) : ℕ := P.qX c.1 + P.qY c.2

/-- The self's accessibility, DEFINED: an isolated self move (any environment state, held fixed). -/
def accX (x x' : P.X) : Prop := ∀ y, P.acc (x, y) (x', y)

/-- The environment's accessibility, DEFINED likewise. -/
def accY (y y' : P.Y) : Prop := ∀ x, P.acc (x, y) (x, y')

/-- (A0.0) finite carriers. -/
class FiniteCarrier : Prop where
  finX : Finite P.X
  finY : Finite P.Y

/-- (A0.1) comparison within a shell: reflexive, transitive, and total on each energy shell. -/
class ShellOrder : Prop where
  refl       : ∀ c, P.acc c c
  trans      : ∀ a b c, P.acc a b → P.acc b c → P.acc a c
  shellTotal : ∀ a b, qC P a = qC P b → P.acc a b ∨ P.acc b a

/-- A total preorder (reflexive, transitive, total). Not a leg: it is what Scott's theorem needs, and the store-first
order of any shell order is one (`storeFirst_weakOrder`). -/
class WeakOrder : Prop where
  refl  : ∀ c, P.acc c c
  trans : ∀ a b c, P.acc a b → P.acc b c → P.acc a c
  total : ∀ a b, P.acc a b ∨ P.acc b a

/-- (A0.2) first law. -/
class FirstLaw : Prop where
  conserve : ∀ c c', P.acc c c' → qC P c = qC P c'

/-- (A0.3) irreversibility. -/
class Irreversible : Prop where
  asym : ∃ c c', P.acc c c' ∧ ¬ P.acc c' c

/-- (A0.4) cancellation. A comparison is a pair `(a, b)` of composite states. Premise comparisons are read
"a is at least b", i.e. `acc b a`. The list `last :: ps` must use the same X-coordinates on its left and right
sides, and the same Y-coordinates, as multisets. If every comparison in `ps` holds, the last one points the
other way: `acc last.1 last.2`. -/
def Cancellation : Prop :=
  ∀ (ps : List ((P.X × P.Y) × (P.X × P.Y))) (last : (P.X × P.Y) × (P.X × P.Y)),
    ((last :: ps).map (fun p => p.1.1)).Perm ((last :: ps).map (fun p => p.2.1)) →
    ((last :: ps).map (fun p => p.1.2)).Perm ((last :: ps).map (fun p => p.2.2)) →
    (∀ p ∈ ps, P.acc p.2 p.1) → P.acc last.1 last.2

/-- Axiom-0, Caratheodory form (energy shells): the five legs. -/
class CaratheodoryAxiomZero : Prop extends FiniteCarrier P, ShellOrder P, FirstLaw P, Irreversible P where
  cancel : Cancellation P

/-! ## Balance: an additive quantity sums to zero over a cancellation-shaped list -/

/-- The difference of an additive quantity across a comparison. -/
def diff (fX : P.X → ℤ) (fY : P.Y → ℤ) (p : (P.X × P.Y) × (P.X × P.Y)) : ℤ :=
  (fX p.1.1 + fY p.1.2) - (fX p.2.1 + fY p.2.2)

/-! ## Necessity: an additive representation satisfies cancellation -/

/-- An additive representation of the composite accessibility (the thing Caratheodory calls entropy). -/
def AdditiveRep (SX : P.X → ℕ) (SY : P.Y → ℕ) : Prop :=
  ∀ c c', P.acc c c' ↔ SX c.1 + SY c.2 ≤ SX c'.1 + SY c'.2

/-- **Sufficiency, ℕ-valued (STATED, not certified).** Kept as the statement for the ℕ-valued special case; the
certified form is real-valued (`scott_sufficiency`). -/
def ScottSufficiency : Prop :=
  ∀ (Q : CPair) [FiniteCarrier Q] [WeakOrder Q], Cancellation Q → ∃ SX SY, AdditiveRep Q SX SY

/-! ## Real-valued entropy (the codomain of the finite representation theorem) -/

/-- An additive REAL representation of the composite accessibility (for a total preorder). -/
def AdditiveRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) : Prop :=
  ∀ c c', P.acc c c' ↔ SX c.1 + SY c.2 ≤ SX c'.1 + SY c'.2

/-- A SHELL-WISE additive real representation: `acc c c'` iff `c` and `c'` share an energy shell and the additive
entropy does not decrease. This is the paper's additive entropy for the shell form. -/
def ShellRepR (SX : P.X → ℝ) (SY : P.Y → ℝ) : Prop :=
  ∀ c c', P.acc c c' ↔ (qC P c = qC P c' ∧ SX c.1 + SY c.2 ≤ SX c'.1 + SY c'.2)

/-- The difference of a real additive quantity across a comparison. -/
def diffR (fX : P.X → ℝ) (fY : P.Y → ℝ) (p : (P.X × P.Y) × (P.X × P.Y)) : ℝ :=
  (fX p.1.1 + fY p.1.2) - (fX p.2.1 + fY p.2.2)

/-- **Sufficiency, real form (the statement, for a total preorder).** For nonempty finite carriers, a total
preorder satisfying cancellation has an additive real representation. Certified as `scott_sufficiency`. -/
def ScottSufficiencyR : Prop :=
  ∀ (Q : CPair) [FiniteCarrier Q] [WeakOrder Q] [Nonempty Q.X] [Nonempty Q.Y],
    Cancellation Q → ∃ SX SY, AdditiveRepR Q SX SY

/-! ## Cancellation in index form (the encoding of the finite representation theorem) -/

/-- Cancellation with the comparisons indexed by `Fin (n+1)` and the coordinates permuted by `π`, `σ`:
if every comparison off index 0 holds, the one at index 0 points the other way. -/
def CancellationFin : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → P.X) (y : Fin (n + 1) → P.Y) (π σ : Equiv.Perm (Fin (n + 1))),
    (∀ i, i ≠ 0 → P.acc (x (π i), y (σ i)) (x i, y i)) → P.acc (x 0, y 0) (x (π 0), y (σ 0))

/-! ## The store-first order: from shell comparison to a total preorder -/

/-- The STORE-FIRST order: first by total store, then, within a shell, by `acc`. -/
def storeFirst : CPair where
  X   := P.X
  Y   := P.Y
  acc := fun (c c' : P.X × P.Y) => qC P c < qC P c' ∨ (qC P c = qC P c' ∧ P.acc c c')
  qX  := P.qX
  qY  := P.qY

/-! ## Derived structure -/

open Classical in
/-- The rank of a composite state WITHIN ITS SHELL: how many states of its shell lie strictly below it. -/
noncomputable def rank [Fintype (P.X × P.Y)] (c : P.X × P.Y) : ℕ :=
  (Finset.univ.filter (fun d => qC P d = qC P c ∧ P.acc d c ∧ ¬ P.acc c d)).card

/-! ## Consistency models -/

/-- One shell: two-state self and environment; accessibility = the total of the bits does not decrease; zero
store. -/
def M0 : CPair where
  X   := Bool
  Y   := Bool
  acc := fun c c' => c.1.toNat + c.2.toNat ≤ c'.1.toNat + c'.2.toNat
  qX  := fun _ => 0
  qY  := fun _ => 0

/-- The store of a battery or grid level, as an integer. -/
def bv (x : Fin 4) : ℤ := ((x : ℕ) : ℤ)

/-- Battery/grid accessibility: the battery's store does not fall, and the total store is conserved. -/
def m1acc (c c' : Fin 4 × Fin 4) : Prop := bv c.1 ≤ bv c'.1 ∧ bv c.1 + bv c.2 = bv c'.1 + bv c'.2

/-- Many shells, a NON-CONSTANT store: a battery (the self, `qX = x`) and a grid (the environment, `qY = y`), each
holding 0 to 3 units. A composite move stays on its shell (total store fixed) and never discharges the battery. -/
abbrev M1 : CPair := { X := Fin 4, Y := Fin 4, acc := m1acc, qX := fun x => (x : ℕ), qY := fun y => (y : ℕ) }

/-! ## Independence: each leg fails in a model of the other four -/

/-- (A0.0) fails: the same construction on ℕ. -/
def N1 : CPair where
  X   := ℕ
  Y   := ℕ
  acc := fun c c' => c.1 + c.2 ≤ c'.1 + c'.2
  qX  := fun _ => 0
  qY  := fun _ => 0

/-- (A0.1) fails (not total WITHIN ONE SHELL): X = Fin 3, Y = Unit, zero store, so every state is on the single
shell of total store 0; `acc` = weight non-decreasing AND invariant preserved, with weight (0,1,0) and invariant
(0,0,1). 0 → 1 is a strict move; 2 is incomparable with 0, on the same shell. -/
def N2 : CPair where
  X   := Fin 3
  Y   := Unit
  acc := fun c c' => (![0, 1, 0] c.1 : ℤ) ≤ ![0, 1, 0] c'.1 ∧ (![0, 0, 1] c.1 : ℤ) = ![0, 0, 1] c'.1
  qX  := fun _ => 0
  qY  := fun _ => 0

/-- (A0.2) fails: as M0, but the store moves with the bits. -/
def N3 : CPair where
  X   := Bool
  Y   := Bool
  acc := fun c c' => c.1.toNat + c.2.toNat ≤ c'.1.toNat + c'.2.toNat
  qX  := fun x => x.toNat
  qY  := fun y => y.toNat

/-- (A0.3) fails: everything accessible from everything. -/
def N4 : CPair where
  X   := Bool
  Y   := Bool
  acc := fun _ _ => True
  qX  := fun _ => 0
  qY  := fun _ => 0

/-- (A0.4) fails: the 2x2 flip. Rank (0,0)=0, (1,0)=1, (1,1)=0, (0,1)=1: the self's preference between 0 and 1
flips with the environment state, so no additive representation exists. -/
def N5r (c : Bool × Bool) : ℕ := if c.1 = c.2 then 0 else 1

def N5 : CPair where
  X   := Bool
  Y   := Bool
  acc := fun c c' => N5r c ≤ N5r c'
  qX  := fun _ => 0
  qY  := fun _ => 0

end ProveDog.IAS.AxiomZeroCaratheodory
