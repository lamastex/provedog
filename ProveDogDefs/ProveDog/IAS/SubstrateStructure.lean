/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Operations

/-!
# The substrate structure and its sub-signatures (Dfn-SubstrateStructure): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.SubstrateStructure (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.SubstrateStructure`) and, once its laws are lifted, by the proof layer. It holds no
theorem.

NEW in the release (no v4.32 port; IasCert has no carrier for this id): the canon's statement of
Dfn-SubstrateStructure (the IAS Book, bb-v1.2.2 l.385-407), over the primary state space X of Dfn-SubstrateSignature
(l.742-743: the bit-sequences the substrate's finite store can hold). The canon, in its words:

  The substrate signature is the finite many-sorted signature Sigma = U_{j in J} Sigma_j, fixed with the chain, whose
  sub-signatures, indexed by the names j in J, name the framework's coordinates: Sigma_OBG, Sigma_health, Sigma_Phi,
  Sigma_cap, Sigma_gate, Sigma_os, Sigma_immune, Sigma_Theta, Sigma_sigma, Sigma_lineage, and the byte-content carrier
  Sigma_byte (finite bit-strings). A substrate state x in X is presented as a finite Sigma-structure S_x, the substrate
  structure at x, whose byte-content reduct S_x|Sigma_byte is the bit-sequence x itself; XX = {S_x : x in X} is the
  state space so presented, identified with X by x |-> S_x, a set of Sigma-structures whose sizes are bounded by the
  finite store. Each cluster view is the reduct S|Sigma_j; the coverage graph is S|Sigma_OBG.

The model, and what it fixes:
- Mathlib's first-order languages are one-sorted (`FirstOrder.Language`), so `Signature`, `SigStructure`,
  `SubSignature` (closed under its symbols' sorts) and `reduct` are the many-sorted notions, stated minimally here.
- J is `Coord`, the canon's eleven names; each `sub j` is abstract (each is developed in its own section). X is a
  `Finset (List Bool)`. The canon reads a Sigma_byte-structure as a bit-string: that reading is `bits`, and "the
  byte-content reduct of S_x is x" is `bits (S_x|Sigma_byte) = x`.

Labels such as Dfn-SubstrateStructure refer to the IAS Book (the canon).

FIDELITY: partial: (a) the sub-signatures' symbols are abstract, so what the definition says of their content is not
fixed (Sigma_health's level in Unhealthy < Advisory < Structural per obligation-node, Sigma_sigma as the sigma-chain);
(b) Sigma_byte's identification with finite bit-strings is the abstract reading `bits`, not constructed; (c) "fixed
with the chain" is `Sig` being a parameter, the chain unmodelled; (d) "sizes bounded by the finite store" is no separate
bound (X, `Sig` and each S_x are finite); (e) the Status and In-words clauses (dynamics, lineage, capability lattice,
growth, Sat) are not stated, save the two laws of the Statements layer.
-/

@[expose] public section

namespace ProveDog.IAS.SubstrateStructure

universe u v

/-- A many-sorted signature: sorts, function symbols and relation symbols, each symbol with its arity and the sort of
each argument place, each function symbol with the sort of its value (constants are the 0-ary function symbols). -/
structure Signature where
  Sorts : Type u
  Funs : Type u
  Rels : Type u
  fnArity : Funs → Nat
  fnArg : (f : Funs) → Fin (fnArity f) → Sorts
  fnVal : Funs → Sorts
  relArity : Rels → Nat
  relArg : (r : Rels) → Fin (relArity r) → Sorts

/-- A finite signature: finitely many sorts, function symbols and relation symbols. -/
def Signature.IsFinite (Sig : Signature.{u}) : Prop := Finite Sig.Sorts ∧ Finite Sig.Funs ∧ Finite Sig.Rels

/-- A `Sig`-structure: a carrier for each sort and an interpretation of each symbol on arguments of its sorts. -/
structure SigStructure (Sig : Signature.{u}) where
  carrier : Sig.Sorts → Type v
  funMap : (f : Sig.Funs) → ((i : Fin (Sig.fnArity f)) → carrier (Sig.fnArg f i)) → carrier (Sig.fnVal f)
  relMap : (r : Sig.Rels) → ((i : Fin (Sig.relArity r)) → carrier (Sig.relArg r i)) → Prop

/-- A finite structure: every carrier is finite. -/
def SigStructure.IsFinite {Sig : Signature.{u}} (M : SigStructure.{u, v} Sig) : Prop := ∀ s, Finite (M.carrier s)

/-- A sub-signature of `Sig`: sets of its sorts, function symbols and relation symbols, closed under the symbols' sorts
(every argument and value sort of a member symbol is a member sort). -/
structure SubSignature (Sig : Signature.{u}) where
  sorts : Set Sig.Sorts
  funs : Set Sig.Funs
  rels : Set Sig.Rels
  funs_closed : ∀ f ∈ funs, (∀ i, Sig.fnArg f i ∈ sorts) ∧ Sig.fnVal f ∈ sorts
  rels_closed : ∀ r ∈ rels, ∀ i, Sig.relArg r i ∈ sorts

/-- A sub-signature as a signature in its own right: its members, with the arities and sorts they have in `Sig`. -/
def SubSignature.toSignature {Sig : Signature.{u}} (D : SubSignature Sig) : Signature.{u} where
  Sorts := {s // s ∈ D.sorts}
  Funs := {f // f ∈ D.funs}
  Rels := {r // r ∈ D.rels}
  fnArity := fun (f : {f // f ∈ D.funs}) => Sig.fnArity f.1
  fnArg := fun (f : {f // f ∈ D.funs}) (i : Fin (Sig.fnArity f.1)) =>
    ⟨Sig.fnArg f.1 i, (D.funs_closed f.1 f.2).1 i⟩
  fnVal := fun (f : {f // f ∈ D.funs}) => ⟨Sig.fnVal f.1, (D.funs_closed f.1 f.2).2⟩
  relArity := fun (r : {r // r ∈ D.rels}) => Sig.relArity r.1
  relArg := fun (r : {r // r ∈ D.rels}) (i : Fin (Sig.relArity r.1)) => ⟨Sig.relArg r.1 i, D.rels_closed r.1 r.2 i⟩

/-- The reduct `M|D` of a `Sig`-structure to a sub-signature `D`: the carriers of `D`'s sorts and the interpretations
of `D`'s symbols, everything else forgotten. -/
def SigStructure.reduct {Sig : Signature.{u}} (M : SigStructure.{u, v} Sig) (D : SubSignature Sig) :
    SigStructure.{u, v} D.toSignature where
  carrier := fun (s : {s // s ∈ D.sorts}) => M.carrier s.1
  funMap := fun (f : {f // f ∈ D.funs}) xs => M.funMap f.1 xs
  relMap := fun (r : {r // r ∈ D.rels}) xs => M.relMap r.1 xs

/-- `Sig` is the union of the sub-signatures `sub j`: each sort and each symbol of `Sig` lies in some `sub j`. -/
def IsUnion {J : Type*} {Sig : Signature.{u}} (sub : J → SubSignature Sig) : Prop :=
  (∀ s : Sig.Sorts, ∃ j, s ∈ (sub j).sorts) ∧ (∀ f : Sig.Funs, ∃ j, f ∈ (sub j).funs) ∧
    ∀ r : Sig.Rels, ∃ j, r ∈ (sub j).rels

/-- The names J of the sub-signatures, one per coordinate: OBG, health, Phi, cap, gate, os, immune, Theta, sigma,
lineage and the byte-content carrier. -/
inductive Coord
  | obg | health | phi | cap | gate | os | immune | theta | sigma | lineage | byte

/-- **The substrate structure (Dfn-SubstrateStructure).** Over the primary state space `X` and a finite many-sorted
substrate signature `Sig` fixed with the chain: `Sig` is the union of its sub-signatures `sub j`, `j : Coord`; `bits`
reads a byte-content structure as its bit-sequence; and `pres` presents each state x in X as a finite `Sig`-structure
S_x, the substrate structure at x, whose byte-content reduct is x itself. -/
structure Presentation (Sig : Signature.{u}) (X : Finset (List Bool)) where
  sub : Coord → SubSignature Sig
  sig_finite : Sig.IsFinite
  sig_union : IsUnion sub
  bits : SigStructure.{u, v} (sub .byte).toSignature → List Bool
  pres : {x // x ∈ X} → SigStructure.{u, v} Sig
  pres_finite : ∀ x : {x // x ∈ X}, (pres x).IsFinite
  byte_reduct : ∀ x : {x // x ∈ X}, bits ((pres x).reduct (sub .byte)) = x.1

variable {Sig : Signature.{u}} {X : Finset (List Bool)}

/-- The state space so presented, XX = {S_x : x in X}, identified with X by the presentation. -/
def Presentation.stateSpace (P : Presentation.{u, v} Sig X) : Set (SigStructure.{u, v} Sig) := Set.range P.pres

/-- The cluster view of the coordinate `j` at the state `x`: the reduct S_x|Sigma_j. -/
def Presentation.clusterView (P : Presentation.{u, v} Sig X) (x : {x // x ∈ X}) (j : Coord) :
    SigStructure.{u, v} (P.sub j).toSignature :=
  (P.pres x).reduct (P.sub j)

/-- The coverage graph at the state `x`: the reduct S_x|Sigma_OBG. -/
def Presentation.coverageGraph (P : Presentation.{u, v} Sig X) (x : {x // x ∈ X}) :
    SigStructure.{u, v} (P.sub .obg).toSignature :=
  P.clusterView x .obg

end ProveDog.IAS.SubstrateStructure
