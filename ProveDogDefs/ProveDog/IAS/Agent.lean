/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Act
public import Mathlib.Data.Fintype.Defs

/-!
# Agent (Dfn-Agent): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.Agent (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.Agent`) and, once its laws are lifted, by the proof layer. It holds no theorem.

The
canon, in its words (bb-v1.2.2 l.690-716):

  An agent is a system P that discriminates self from non-self and wants to act to be. It is given by the following
  data. (be) A set T_P of times and, for each t in T_P, a selfhood predicate chi_{P,t} : F_P -> {0,1} of P
  (Dfn-SelfhoodPredicate) and a state z_P(t) in F_P of P. P is at t when chi_{P,t}(z_P(t)) = 1, and its being set is
  R_P = {t in T_P : chi_{P,t}(z_P(t)) = 1}. (act) A set A_P of acts of P and an act assignment Act_P, which gives to
  each crossing of P, a pair (t, f) of a time t in T_P and an element f in F_P presented to P at t, either an act in
  A_P or the abstention 0 not-in A_P; P acts at some crossing: Act_P(t, f) in A_P for some crossing (t, f). For a
  digital agent the crossings, the acts and the act assignment are those at the boundary of the substrate (Dfn-Act).
  (want) R_P is the goal of Act_P: P is given with the pair (Act_P, R_P), and its acts are directed at R_P, that is,
  at P being at the times that follow them. For a commons c in I and a time t (Dfn-CoreSignature), the agents of c at
  t form a declared finite set Ag^c(t) of agents, those that act in c at t, with E^c(t) subset-of Ag^c(t). They are
  of three disjoint kinds, Ag^c(t) = O^c(t) union V^c(t) union N^c(t): the human agents, its operators O^c(t)
  (Dfn-OperatorSignature); the digital agents V^c(t); and the other agents, N^c(t) = Ag^c(t) \ E^c(t).

In words (l.717-722): (be) is its selfhood predicate held true of its own state, (act) is its doing, (want) is typed
here only as the goal the acts are for; a commons is made of agents of three kinds: people (its operators), digital
agents, and other agents.

Status (l.724-734): the (want) clause types the goal and asserts nothing about the dynamics; only human and digital
agents emit sigma-events, since the emitter of a sigma-event is an entity and N^c(t) is disjoint from E^c(t); that
each operator and digital agent carries the data of (be), (act), (want) is part of the definition, through
E^c(t) subset-of Ag^c(t); which selfhood predicate, state and act assignment a given natural person or other agent
carries is not modelled; the acts of Dfn-Act are those at the boundary of the digital substrate, for the other two
kinds (act) is stated here in its general form and its physical realisation is not modelled.

The model, and what it fixes:
- `SelfhoodPredicate F` is `F -> Bool` (Dfn-SelfhoodPredicate), read on P's own finite type `F` (`[Fintype F]`):
  `chi f = true` marks `f` self. Dfn-SelfhoodPredicate gives chi_{P,t} for every t in R>=0; `AgentSystem.chi`/`.z`
  are accordingly total on `Time`, (be) and `IsAgent` reading them only at `t in T`.
- `AgentSystem Time F A`: the pure data of (be) and (act) -- `T` (T_P), `chi`, `z`, `Acts` (A_P) and `act` (Act_P, on
  every `(t, f)` pair, a crossing read only at `t in T`, as (act) literally gives it for a non-digital P). `Time` is
  a bare type: R>=0 is a linear order (SigmaChain's convention for it), but no clause of Dfn-Agent itself uses the
  order, so none is assumed here.
- `IsAt`/`being`: P is at `t` (`chi_{P,t}(z_P(t)) = 1`); `being` is R_P.
- `IsAgent`: (act)'s two conditions -- every crossing at a time of `T` gets an element of `A_P ∪ {0}`
  (`ProveDog.IAS.Act.withAbstention Acts`, reused, not redefined), and P acts (not abstains) at some crossing. (want)
  adds no further condition: R_P (`being`) and Act_P (`.Acts`/`.act`) are already the pair the data carries; the
  Status's "types the goal, asserts nothing of the dynamics" is why no dynamical clause is added.
- `IsDigitalAgentActs`: for a digital agent, (act) is read at `ProveDog.IAS.Act`'s own boundary (whose crossings are
  an abstract type, not literally `(t, f)` pairs): the acts and the act assignment are exactly its
  `IsActAssignment`, reused verbatim, never redefined, and P acts at some crossing, the clause (act) keeps for every
  agent. Dfn-Act gives each crossing its own alphabet, so the canon's one set A_P is, for a digital agent, read per
  crossing (a point for the review).
- `CommonsAgents Ident`: the commons-level data over abstract identifiers -- `E`, `V`, `Ag` (Dfn-CoreSignature's
  E^c, V^c and Dfn-Agent's Ag^c). `.O`/`.N` are O^c = E^c \ V^c (Dfn-OperatorSignature) and N^c = Ag^c \ E^c
  (Dfn-Agent). `.WellFormed` is V^c subset-of E^c (Dfn-CoreSignature) and E^c subset-of Ag^c (Dfn-Agent): both the
  canon's own hypotheses, needed below for the Statements layer's kinds law. Human and other agents' own F_P and
  predicate (the Status) are not modelled: `Ident` is an abstract identifier type, carrying no (be)/(act)/(want)
  data of its own.

Not stated: Dfn-SelfhoodPredicate's four digital scales (turn-agent, digital agent, lineage, commons) and its
membrane/mediation gloss; the physical realisation of (act) for human and other agents; any dynamical reading of
(want); Dfn-OperatorSignature's H and Opr(c) (Axm-HIC) -- operators are kept as abstract identifiers, not HIC-sorted.

Labels such as Dfn-Agent refer to the IAS Book (the canon).

FIDELITY: exact over abstract types for (be) and the commons-level kinds data; (act) exact in its general form, and
for the digital case exact via `ProveDog.IAS.Act` reused unchanged; (want) typed as data only, per the Status, with
no further clause added.
-/

@[expose] public section

namespace ProveDog.IAS.Agent

/-- The selfhood predicate's codomain (Dfn-SelfhoodPredicate), on P's own finite set of states: `chi f = true` marks
`f` self, `chi f = false` non-self. -/
abbrev SelfhoodPredicate (F : Type*) := F → Bool

/-- **The data of an agent (Dfn-Agent): (be) and (act), as pure data.** `T` is T_P; `chi`/`z` are the selfhood
predicate and state at each time (read only at `t ∈ T` by `IsAt` and `IsAgent`); `Acts` is A_P; `act` is Act_P, on
every pair `(t, f)` (a crossing, read only at `t ∈ T`). -/
structure AgentSystem (Time F A : Type*) [Fintype F] where
  T : Set Time
  chi : Time → SelfhoodPredicate F
  z : Time → F
  Acts : Set A
  act : Time → F → Option A

variable {Time F A : Type*} [Fintype F]

/-- **P is at t (Dfn-Agent, (be)).** `chi_{P,t}(z_P(t)) = 1`. -/
def IsAt (P : AgentSystem Time F A) (t : Time) : Prop := P.chi t (P.z t) = true

/-- **The being set R_P (Dfn-Agent, (be)).** The times of T_P at which P is at. -/
def being (P : AgentSystem Time F A) : Set Time := {t | t ∈ P.T ∧ IsAt P t}

/-- **P satisfies Dfn-Agent's (act) clause.** At every crossing `(t, f)` with `t ∈ T`, the assignment gives an
element of A_P ∪ {0} (`ProveDog.IAS.Act.withAbstention Acts`); P acts (not abstains) at some crossing. -/
def IsAgent (P : AgentSystem Time F A) : Prop :=
  (∀ t ∈ P.T, ∀ f : F, P.act t f ∈ ProveDog.IAS.Act.withAbstention P.Acts) ∧
    ∃ t ∈ P.T, ∃ f : F, ∃ a ∈ P.Acts, P.act t f = some a

variable {Atom Task Action X : Type*} [DecidableEq Atom]

/-- **A digital agent's (act) clause, at the boundary (Dfn-Agent + Dfn-Act).** For a digital agent the crossings,
acts and act assignment are Dfn-Act's own: `act` is an act assignment of the boundary `b` (`cap` its capability map),
reusing `ProveDog.IAS.Act.IsActAssignment` rather than redefining it; and, as for every agent, P acts (does not
abstain) at some crossing. -/
def IsDigitalAgentActs (cap : Action → Finset Atom) (b : X → ProveDog.IAS.Act.Boundary Atom Task Action)
    (act : X → Option Action) : Prop :=
  ProveDog.IAS.Act.IsActAssignment cap b act ∧ ∃ x : X, ∃ α : Action, act x = some α

/-- **The agents of a commons at a time (Dfn-CoreSignature + Dfn-Agent), over abstract identifiers.** `E` is
E^c(t), `V` is V^c(t), `Ag` is Ag^c(t). -/
structure CommonsAgents (Ident : Type*) where
  E : Finset Ident
  V : Finset Ident
  Ag : Finset Ident

variable {Ident : Type*} [DecidableEq Ident]

/-- **The operators of a commons' agents (Dfn-OperatorSignature).** O^c(t) = E^c(t) \ V^c(t). -/
def CommonsAgents.O (c : CommonsAgents Ident) : Finset Ident := c.E \ c.V

/-- **The other agents of a commons' agents (Dfn-Agent).** N^c(t) = Ag^c(t) \ E^c(t). -/
def CommonsAgents.N (c : CommonsAgents Ident) : Finset Ident := c.Ag \ c.E

/-- **The commons-level data is as declared (Dfn-CoreSignature + Dfn-Agent).** V^c(t) ⊆ E^c(t)
(Dfn-CoreSignature) and E^c(t) ⊆ Ag^c(t) (Dfn-Agent). -/
def CommonsAgents.WellFormed (c : CommonsAgents Ident) : Prop := c.V ⊆ c.E ∧ c.E ⊆ c.Ag

end ProveDog.IAS.Agent
