/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SubstrateStructure
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Defs

/-!
# The continuing commons (Dfn-CommonsContinuing): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.CommonsContinuing (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.CommonsContinuing`) and, once its laws are lifted, by the proof layer. It holds no
theorem.

The canon, in its words:

  Let Sigma be the substrate signature of Dfn-SubstrateStructure, and let T be a finite set of Sigma-sentences, the
  presented axioms. The theory SOMA (the Substrate Of Mathematical Axioms) with parameter T is T, with its models taken
  in the class of finite Sigma-structures. For a substrate state s in XX, a finite Sigma-structure, write s |= SOMA when
  s satisfies every sentence of T, and let Sat_T = {s in XX : s |= SOMA} be the satisfaction set; we write Sat when T
  is fixed. The commons is continuing at s, with respect to T, when s in Sat_T.

  In words (l.1097): a commons is continuing exactly while its running substrate satisfies its own axioms. [...] The
  presented axioms are the parameters of the theory. Finiteness, leg (A0.0), is the restriction of the class of models,
  not a sentence of SOMA.

The model, and what it fixes:
- Mathlib's first-order syntax (`FirstOrder.Language`, its terms, formulas and sentences) is one-sorted, as for the
  signature in `ProveDog.IAS.SubstrateStructure`, so the many-sorted syntax over `Signature` is stated minimally here.
  Variables are typed de Bruijn indices: a context is a list of sorts, its head the most recently bound, and
  `Var Sig Γ s` a position of sort `s` in `Γ`. `Term Sig Γ s`: a variable of sort `s`, or a function symbol applied to
  terms of its argument sorts, of the symbol's value sort. `Formula Sig Γ`: falsum, the equality of two terms of one
  sort, a relation symbol applied to terms of its argument sorts, implication, and universal quantification over a sort
  (binding the head of the context). Negation, conjunction, disjunction and existential quantification are derived as
  usual; they are not declared.
- A Sigma-sentence, `Sentence Sig`, is a formula in the empty context: a closed formula.
- Satisfaction is Tarski's, by structural recursion: `Term.realize` and `Formula.Realize` in a `SigStructure` under an
  environment `Env M Γ`, a value in the carrier of each variable's sort. A sentence needs only the empty environment
  `Env.nil`, which every structure has, so a sentence's satisfaction is defined even where a carrier is empty (which
  `SigStructure` allows); a universal quantifier over an empty sort then holds.
- The presented axioms T are a `Finset (Sentence Sig)`. SOMA with parameter T is T itself, so it is no new object: its
  models are `ModelsSOMA T`, the finite structures (`SigStructure.IsFinite`) that satisfy every sentence of T. The
  finiteness is a condition on the structure, the restriction of the class of models, never a sentence of T.
- XX is the built `Presentation.stateSpace`, the range of x |-> S_x: a substrate state s is a `Sig`-structure in that
  range, the presentation `P` fixing Sigma and XX. `sat P T` is Sat_T, and `Continuing P T s` the commons continuing at
  s. Every S_x is finite (`Presentation.pres_finite`), so on XX "s |= SOMA" is the canon's "s satisfies every sentence
  of T".

Labels such as Dfn-CommonsContinuing refer to the IAS Book (the canon).

FIDELITY: exact (the definition, and the In words' finiteness clause, over the built substrate structure, with the
modelling points above). Not stated: the Status (SOMA realised in the running substrate as a subtree of the host's file
tree, a presentation of the theory; which sentences T contains, the legs of the two roots and the named conditions a
commons adopts, which the canon leaves to each use of Sat), the notation Sat for a fixed T, and Prp-SubstrateContinuity.
-/

@[expose] public section

namespace ProveDog.IAS.CommonsContinuing

open ProveDog.IAS.SubstrateStructure

universe u v

/-- A variable of sort `s` in the context `Γ` (a list of sorts, its head the most recently bound): a typed de Bruijn
index, `zero` the head of the context and `succ` a position further down. -/
inductive Var (Sig : Signature.{u}) : List Sig.Sorts → Sig.Sorts → Type u
  | zero {Γ : List Sig.Sorts} {s : Sig.Sorts} : Var Sig (s :: Γ) s
  | succ {Γ : List Sig.Sorts} {s t : Sig.Sorts} : Var Sig Γ s → Var Sig (t :: Γ) s

/-- A `Sig`-term of sort `s` in the context `Γ`: a variable of sort `s`, or a function symbol `f` applied to terms of
its argument sorts, a term of the value sort of `f` (a constant is a 0-ary function symbol). -/
inductive Term (Sig : Signature.{u}) (Γ : List Sig.Sorts) : Sig.Sorts → Type u
  | var {s : Sig.Sorts} : Var Sig Γ s → Term Sig Γ s
  | func (f : Sig.Funs) :
      ((i : Fin (Sig.fnArity f)) → Term Sig Γ (Sig.fnArg f i)) → Term Sig Γ (Sig.fnVal f)

/-- A many-sorted first-order `Sig`-formula in the context `Γ`: falsum, the equality of two terms of one sort, a
relation symbol applied to terms of its argument sorts, an implication, or the universal quantification over a sort
`s`, which binds the head of the context `s :: Γ`. The other connectives and the existential quantifier are derived
from these as usual. -/
inductive Formula (Sig : Signature.{u}) : List Sig.Sorts → Type u
  | falsum {Γ : List Sig.Sorts} : Formula Sig Γ
  | equal {Γ : List Sig.Sorts} {s : Sig.Sorts} : Term Sig Γ s → Term Sig Γ s → Formula Sig Γ
  | rel {Γ : List Sig.Sorts} (r : Sig.Rels) :
      ((i : Fin (Sig.relArity r)) → Term Sig Γ (Sig.relArg r i)) → Formula Sig Γ
  | imp {Γ : List Sig.Sorts} : Formula Sig Γ → Formula Sig Γ → Formula Sig Γ
  | all {Γ : List Sig.Sorts} (s : Sig.Sorts) : Formula Sig (s :: Γ) → Formula Sig Γ

/-- **A `Sig`-sentence (Dfn-CommonsContinuing).** A closed many-sorted first-order `Sig`-formula: a formula in the
empty context. -/
abbrev Sentence (Sig : Signature.{u}) : Type u := Formula Sig []

variable {Sig : Signature.{u}} {X : Finset (List Bool)}

/-- An environment of the `Sig`-structure `M` for the context `Γ`: a value, in the carrier of its sort, for each
variable of the context. -/
abbrev Env (M : SigStructure.{u, v} Sig) (Γ : List Sig.Sorts) :=
  (s : Sig.Sorts) → Var Sig Γ s → M.carrier s

/-- The empty environment, of the empty context: there is no variable to give a value to. -/
def Env.nil (M : SigStructure.{u, v} Sig) : (s : Sig.Sorts) → Var Sig [] s → M.carrier s :=
  fun _ x => nomatch x

/-- The environment `ρ` extended by the value `a`, of sort `s`, for the newly bound head of the context `s :: Γ`. -/
def Env.cons {M : SigStructure.{u, v} Sig} {Γ : List Sig.Sorts} {s : Sig.Sorts} (a : M.carrier s)
    (ρ : Env M Γ) : (t : Sig.Sorts) → Var Sig (s :: Γ) t → M.carrier t
  | _, .zero => a
  | t, .succ x => ρ t x

/-- The value of a term in the structure `M` under the environment `ρ` (Tarski): a variable takes its value in `ρ`,
and a function symbol is interpreted by `M` on the values of its arguments. -/
def Term.realize (M : SigStructure.{u, v} Sig) {Γ : List Sig.Sorts} (ρ : Env M Γ) :
    {s : Sig.Sorts} → Term Sig Γ s → M.carrier s
  | _, .var x => ρ _ x
  | _, .func f ts => M.funMap f fun i => Term.realize M ρ (ts i)

/-- **Satisfaction of a formula (Tarski).** `Formula.Realize M φ ρ`: the formula `φ` holds in the structure `M` under
the environment `ρ`. Falsum never holds; an equation holds when its two terms have one value; a relation symbol holds
when `M` relates the values of its arguments; an implication holds as in `Prop`; and the universal quantification over
the sort `s` holds when its body holds under `ρ` extended by every value in the carrier of `s`. -/
def Formula.Realize (M : SigStructure.{u, v} Sig) :
    {Γ : List Sig.Sorts} → Formula Sig Γ → Env M Γ → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, ρ => Term.realize M ρ t₁ = Term.realize M ρ t₂
  | _, .rel r ts, ρ => M.relMap r fun i => Term.realize M ρ (ts i)
  | _, .imp φ ψ, ρ => Formula.Realize M φ ρ → Formula.Realize M ψ ρ
  | _, .all s φ, ρ => ∀ a : M.carrier s, Formula.Realize M φ (Env.cons a ρ)

/-- **Satisfaction of a sentence (Dfn-CommonsContinuing).** `Satisfies M φ`, M |= phi: the sentence `φ` holds in the
structure `M`, under the empty environment. -/
def Satisfies (M : SigStructure.{u, v} Sig) (φ : Sentence Sig) : Prop :=
  Formula.Realize M φ (Env.nil M)

/-- **The models of SOMA with parameter `T` (Dfn-CommonsContinuing).** SOMA with parameter `T` is `T`, its models taken
in the class of finite `Sig`-structures: `ModelsSOMA T M`, M |= SOMA, when `M` is finite and satisfies every sentence
of `T`. Finiteness, leg (A0.0), is this restriction of the class of models, a condition on the structure
(`SigStructure.IsFinite`), not a sentence of `T`. -/
def ModelsSOMA (T : Finset (Sentence Sig)) (M : SigStructure.{u, v} Sig) : Prop :=
  M.IsFinite ∧ ∀ φ ∈ T, Satisfies M φ

/-- **The satisfaction set (Dfn-CommonsContinuing).** Sat_T = {s in XX : s |= SOMA}: the substrate states, the
structures S_x of the state space XX presented by `P`, that are models of SOMA with parameter `T`. -/
def sat (P : Presentation.{u, v} Sig X) (T : Finset (Sentence Sig)) : Set (SigStructure.{u, v} Sig) :=
  {s | s ∈ P.stateSpace ∧ ModelsSOMA T s}

/-- **The continuing commons (Dfn-CommonsContinuing).** The commons is continuing at the substrate state `s`, with
respect to the presented axioms `T`, when `s` lies in the satisfaction set Sat_T. -/
def Continuing (P : Presentation.{u, v} Sig X) (T : Finset (Sentence Sig)) (s : SigStructure.{u, v} Sig) : Prop :=
  s ∈ sat P T

end ProveDog.IAS.CommonsContinuing
