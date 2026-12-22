/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Nat
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range

/-!
# The canonical form of a mapped regular paving: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Canonical. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Canonical`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.Canonical`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Canonical` (namespace `ProveDog.L1MDE.Canonical`): the
definitions are moved here verbatim, in source order, into the namespace `ProveDog.RegularPaving.Canonical`: the
splitting scheme `Scheme` (the root box, with nonempty cells), `ConstOn`, `NSet` (`u ∈ 𝒩(φ)`), `InF` (`φ ∈ F_A`) and
`Represents`; MinimiseLeaves in pointer form (`mergeAt`, `minimiseAt`, `minimiseLeaves`); MinimiseLeaves in leaf-list
form (`SibEq` with its `Decidable` instance, `stackReduce`, `stackPass`, `minimiseStack`); the stack invariants
`StackInv`; and `ancSet`, the internal-node set of the paving of a final stack. No definition body uses a theorem.
`Label`, `truncate`, `parent` and `IsStrictLeftOf` are Labels', `AncClosed` and `leavesOf` ThresholdPaving's, from their
Defs layers, in the namespaces opened below.

Mathlib: the files the bodies use: `Set` (the cells), `Function.update`, `Finset.erase`,
`Finset.sup` with the `OrderBot ℕ` instance, `Finset.image`, `List.toFinset`, `Finset.biUnion` and `Finset.range`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Canonical

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

variable {X A B : Type*}

/-! ### The root box, functions on it, and `𝒩(φ)` -/

/-- A binary splitting scheme with nonempty cells (Dfn-Scheme; the regular scheme of a closed root box,
sec-mrp-forms): every node has a nonempty cell, the disjoint union of the cells of its two children. -/
structure Scheme (X : Type*) where
  /-- the cell `x_u` of the node `u` -/
  cell : Label → Set X
  /-- `x_u = x_{uL} ∪ x_{uR}` -/
  cell_split : ∀ (u : Label) (x : X), x ∈ cell u ↔ x ∈ cell (false :: u) ∨ x ∈ cell (true :: u)
  /-- the union is disjoint -/
  cell_disj : ∀ (u : Label) (x : X), x ∈ cell (false :: u) → x ∉ cell (true :: u)
  /-- every cell is nonempty -/
  cell_nonempty : ∀ u : Label, ∃ x, x ∈ cell u

/-- `φ` is constant on the cell of `u`. -/
def ConstOn (K : Scheme X) (φ : X → A) (u : Label) : Prop := ∀ x ∈ K.cell u, ∀ y ∈ K.cell u, φ x = φ y

/-- `u ∈ 𝒩(φ)`: `φ` is not constant on the cell of `u`. -/
def NSet (K : Scheme X) (φ : X → A) (u : Label) : Prop := ¬ ConstOn K φ u

/-- `φ ∈ F_A`: `φ` is constant on each leaf of some paving. -/
def InF (K : Scheme X) (φ : X → A) : Prop :=
  ∃ I : Finset Label, AncClosed (· ∈ I) ∧ ∀ l ∈ leavesOf I, ConstOn K φ l

/-- The MRP `(I, f)` represents `φ`: `φ = f l` on the cell of every leaf `l` (in either form, `f` is read at the
leaves). -/
def Represents (K : Scheme X) (φ : X → A) (I : Finset Label) (f : Label → A) : Prop :=
  ∀ l ∈ leavesOf I, ∀ x ∈ K.cell l, φ x = f l

/-! ### MinimiseLeaves, pointer form: the post-order pass -/

/-- The test and merge at `u` after the calls on its children: if both children are leaves with equal values, `u`
gets that value and the two leaves are pruned. -/
def mergeAt [DecidableEq A] (u : Label) (st : Finset Label × (Label → A)) : Finset Label × (Label → A) :=
  if (false :: u) ∉ st.1 ∧ (true :: u) ∉ st.1 ∧ st.2 (false :: u) = st.2 (true :: u) then
    (st.1.erase u, Function.update st.2 u (st.2 (false :: u)))
  else st

/-- MinimiseLeaves at `u` with `n` levels of recursion (alg:minimise-tree): if `u` is not a leaf, the calls on `uL`
and `uR`, then the test and merge at `u`. -/
def minimiseAt [DecidableEq A] : ℕ → Label → Finset Label × (Label → A) → Finset Label × (Label → A)
  | 0, _, st => st
  | n + 1, u, st => if u ∈ st.1 then mergeAt u (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)) else st

/-- MinimiseLeaves from the root, with one level of recursion more than the depth of the paving. -/
def minimiseLeaves [DecidableEq A] (I : Finset Label) (f : Label → A) : Finset Label × (Label → A) :=
  minimiseAt (I.sup List.length + 1) [] (I, f)

/-! ### MinimiseLeaves, leaf-list form: the stack pass -/

/-- The test of the stack pass: `p` (below) is `(uL, y)` and `q` (on top) is `(uR, y)`. -/
def SibEq (p q : Label × A) : Prop := p.1 = false :: parent q.1 ∧ q.1 = true :: parent q.1 ∧ p.2 = q.2

instance [DecidableEq A] (p q : Label × A) : Decidable (SibEq p q) := by
  unfold SibEq
  infer_instance

/-- Push `q` onto the stack (top first) and run the while loop: while the top two entries are `(uL, y)`, `(uR, y)`,
replace them by `(u, y)`. -/
def stackReduce [DecidableEq A] : Label × A → List (Label × A) → List (Label × A)
  | q, [] => [q]
  | q, p :: S => if SibEq p q then stackReduce (parent q.1, q.2) S else q :: p :: S

/-- The stack pass over the remaining input. -/
def stackPass [DecidableEq A] : List (Label × A) → List (Label × A) → List (Label × A)
  | S, [] => S
  | S, x :: xs => stackPass (stackReduce x S) xs

/-- MinimiseLeaves on a sorted leaf list (alg:minimise-sparse): the entries of the final stack, bottom to top. -/
def minimiseStack [DecidableEq A] (L : List (Label × A)) : List (Label × A) := (stackPass [] L).reverse

/-- The invariants of the stack (top first) with the input `xs` still to come: (a) bottom to top in strict left-right
order, every entry left of every input leaf to come; (b) `φ` is the entry's value on its cell (every reduction merges
two sibling cells of equal value); (c) no two entries are siblings of equal value; and every value satisfies `P`. -/
structure StackInv (K : Scheme X) (φ : X → A) (P : A → Prop) (xs S : List (Label × A)) : Prop where
  sorted : S.Pairwise fun q p => IsStrictLeftOf p.1 q.1
  val : ∀ p ∈ S, ∀ x ∈ K.cell p.1, φ x = p.2
  pval : ∀ p ∈ S, P p.2
  right : ∀ p ∈ S, ∀ r ∈ xs, IsStrictLeftOf p.1 r.1
  nosib : ∀ p ∈ S, ∀ p' ∈ S, ¬ SibEq p p'

/-! ### The paving `s_F` of the final stack -/

/-- `I(s_F)`: the strict ancestors of the labels of the entries. -/
def ancSet (F : List (Label × A)) : Finset Label :=
  (F.map Prod.fst).toFinset.biUnion fun a => (Finset.range a.length).image fun k => truncate k a

end ProveDog.RegularPaving.Canonical
