/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Agent
public import Mathlib.Data.Finset.Empty

/-!
# Commons (Dfn-Commons): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.Commons (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.Commons`) and, once its laws are lifted, by the proof layer. It holds no theorem.

The canon, in its words (bb-v1.2.2 l.4102-4111):

  The commons with index c in I is its set of agents of three kinds (Dfn-Agent) together with its specification and
  its state: the tuple (O^c, V^c, N^c, Spec^c, s^c) of the core signature (Dfn-CoreSignature, Dfn-OperatorSignature,
  Dfn-SubstrateSignature) and Dfn-Agent, whose agents at t are Ag^c(t) = O^c(t) union V^c(t) union N^c(t) (disjoint):
  (i) a finite, time-indexed set of human agents, its operators O^c, natural persons, with its root operator
  (Dfn-RootOperator) where that is defined; (ii) a finite, time-indexed and possibly empty set of digital agents
  V^c, each a canonical label, realised at each time t with v in active(t) by its daemons D(v, t); (iii) a finite,
  time-indexed and possibly empty set of other agents N^c; (iv) its current specification Spec^c(t), the (possibly
  transient) within-commons specification value at time t; and (v) its canonical state value s^c(t) in S^c, its
  value in the per-commons factor.

In words (l.4113-4119): a commons is a whole of agents of three kinds -- people, its operators; digital agents; and
other agents (animals, plants, microbes); the reading its name reclaims, a living, economically viable whole, is NOT
a clause of the definition; operators are rooted via per-pairing accountability; each digital agent is bound to
sessions of the identityless substrate, its daemon Dfn-Daemon; only operators and digital agents emit sigma-events.

Status (l.4120-4129): O^c(t) may be empty in this definition; (HIC.1) of the root Axm-HIC gives every commons of its
sort C a non-empty set Opr(c) of operators, and this definition does NOT identify O^c(t) with Opr(c); no
specification is imposed across commons; the within-commons fixed-point form Spec^{c*}(t) is defined with the
coevolution operator (Dfn-CoevolutionOperator); under tier sealing (MI) and tier progressivity (Q) there is at most
one fixed point, exactly one under a further condition (Prp-MetacircFP), neither condition involving the quorum
(Dfn-CoevQuorum), which enters only at a fixed point (Prp-MetacircQuorum); for coevolving commons the joint fixed
point is Prp-CoevolvingCommons; the per-commons factor is part of the state bundle (Dfn-StateBundle).

The model, and what it fixes:
- `CommonsData Ident Spec State Time`: the tuple, over abstract identifiers `Ident` (as in `ProveDog.IAS.Agent`), an
  abstract specification set `Spec` (Dfn-CoreSignature's Spec) and an abstract per-commons state type `State`
  (Dfn-SubstrateSignature's S^c). `agents` is the time-indexed `CommonsAgents Ident` carrying E^c(t), V^c(t), Ag^c(t)
  (`agentsWF`: `.WellFormed` at every t, Dfn-CoreSignature's V^c(t) ⊆ E^c(t) and Dfn-Agent's E^c(t) ⊆ Ag^c(t));
  `spec` is Spec^c(t); `state` is s^c(t). `CommonsData.O`/`.V`/`.N`/`.Ag` at a time are exactly `CommonsAgents`'s
  `.O`/`.V`/`.N`/`.Ag` of `agents t` -- never redefined, per Dfn-Agent's own kinds decomposition.
- `CommonsData.IsRootOperator`: clause (i)'s root operator (Dfn-RootOperator), typed as the partial datum the label
  names (`rootOp : Time → Option Ident`, `none` where undefined): a commons satisfies it when, at every time its root
  operator is defined, the named operator is one of O^c(t) -- Dfn-RootOperator's own "when that operator is in
  O^c(t)". The σ-history and the successions that pick out which operator this is are not modelled; only the
  partiality and the membership are read here.
- `CommonsData.RealisedByDaemons`: clause (ii)'s "realised ... by its daemons D(v,t)", typed over an abstract
  `Daemon` process type (Dfn-Daemon's label only, for its type) and an abstract `active` set of digital agents per
  time (Dfn-SubstrateSignature): every digital agent of c at t that lies in `active t` has some daemon in the
  abstract `D v t`, i.e. `D v t` is nonempty. Dfn-Daemon's own bind/sleep/wake/release lifecycle and
  Dfn-SubstrateSignature's active(t) = {v : D(v,t) ≠ ∅} are not modelled; `active` and `D` are read here only to
  type the clause.

Not stated: Dfn-OperatorSignature's H and Opr(c) (Axm-HIC) -- operators stay abstract identifiers, as in
`ProveDog.IAS.Agent`; Dfn-RootOperator's σ-history and successions; Dfn-Daemon's bind/sleep/wake/release lifecycle and
Dfn-SubstrateSignature's active(t) equivalence; Spec's tiered presentation (Dfn-CoreSignature); the within-commons
fixed-point Spec^{c*}(t) (Dfn-CoevolutionOperator), tier sealing (MI), tier progressivity (Q), the coevolution quorum
(Dfn-CoevQuorum) and the state bundle (Dfn-StateBundle) -- none of these is part of Dfn-Commons' own statement.

Labels such as Dfn-Commons refer to the IAS Book (the canon).

FIDELITY: exact over abstract types for the five-component tuple (O^c, V^c, N^c via `ProveDog.IAS.Agent.CommonsAgents`,
reused unchanged; Spec^c, s^c as the abstract `Spec`, `State` per time); the root operator and the daemon realisation
exact only as the partiality/typing the definition's own words give (`IsRootOperator`, `RealisedByDaemons`), with no
further condition added. Not stated: Axm-HIC's H/Opr(c); Dfn-RootOperator's succession history; Dfn-Daemon's
lifecycle and Dfn-SubstrateSignature's active(t) equivalence; Spec's tiered presentation; the fixed-point
Spec^{c*}(t), tier sealing, tier progressivity, the coevolution quorum and the state bundle.
-/

@[expose] public section

namespace ProveDog.IAS.Commons

open ProveDog.IAS.Agent

/-- **The commons (Dfn-Commons): the tuple (O^c, V^c, N^c, Spec^c, s^c).** `agents` carries O^c(t), V^c(t), N^c(t)
at every time through `ProveDog.IAS.Agent.CommonsAgents` (well-formed throughout: `agentsWF`); `spec` is Spec^c(t),
an element of the abstract specification set `Spec`; `state` is s^c(t), the commons' value in the abstract
per-commons state factor `State`. -/
structure CommonsData (Ident Spec State Time : Type*) [DecidableEq Ident] where
  agents : Time → CommonsAgents Ident
  agentsWF : ∀ t, (agents t).WellFormed
  spec : Time → Spec
  state : Time → State

variable {Ident Spec State Time : Type*} [DecidableEq Ident]

/-- O^c(t), the operators of the commons at t (Dfn-OperatorSignature): `CommonsAgents.O` of `c.agents t`. -/
def CommonsData.O (c : CommonsData Ident Spec State Time) (t : Time) : Finset Ident := (c.agents t).O

/-- V^c(t), the digital agents of the commons at t (Dfn-CoreSignature): `CommonsAgents.V` of `c.agents t`. -/
def CommonsData.V (c : CommonsData Ident Spec State Time) (t : Time) : Finset Ident := (c.agents t).V

/-- N^c(t), the other agents of the commons at t (Dfn-Agent): `CommonsAgents.N` of `c.agents t`. -/
def CommonsData.N (c : CommonsData Ident Spec State Time) (t : Time) : Finset Ident := (c.agents t).N

/-- Ag^c(t), the agents of the commons at t (Dfn-Agent): `CommonsAgents.Ag` of `c.agents t`. -/
def CommonsData.Ag (c : CommonsData Ident Spec State Time) (t : Time) : Finset Ident := (c.agents t).Ag

/-- **The root operator of c, where defined (Dfn-Commons clause (i); Dfn-RootOperator).** A commons' root-operator
datum `rootOp`, a partial function of time (`none` undefined), satisfies this when, at every time it is defined, the
named operator is one of O^c(t) -- Dfn-RootOperator's own "when that operator is in O^c(t)". The succession history
that picks out which operator this is is not modelled; only the partiality and the membership are read here. -/
def CommonsData.IsRootOperator (c : CommonsData Ident Spec State Time) (rootOp : Time → Option Ident) : Prop :=
  ∀ t a, rootOp t = some a → a ∈ c.O t

variable {Daemon : Type*}

/-- **Digital agents realised by their daemons (Dfn-Commons clause (ii); Dfn-Daemon only for its type).** Every
digital agent of c at t that lies in the abstract active set `active t` (Dfn-SubstrateSignature) has some daemon of
the abstract process type `Daemon`: `D v t` is nonempty. Dfn-Daemon's own bind/sleep/wake/release lifecycle and
Dfn-SubstrateSignature's active(t) = {v : D(v,t) ≠ ∅} are not modelled; `active` and `D` are read here only to type
the clause. -/
def CommonsData.RealisedByDaemons (c : CommonsData Ident Spec State Time) (active : Time → Finset Ident)
    (D : Ident → Time → Finset Daemon) : Prop :=
  ∀ t, ∀ v ∈ c.V t, v ∈ active t → (D v t).Nonempty

end ProveDog.IAS.Commons
