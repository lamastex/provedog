/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Defs

/-!
# Reproduction event with inheritance parameter kappa (Dfn-Reproduction): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.Reproduction (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.Reproduction`) and, once its laws are lifted, by the proof layer. It holds no
theorem.

The canon, in its words:

  A reproduction event in commons c for receiving operator O^c_i is a tuple (P, rho, kappa, A^c_{u'}): (1) the parent
  set P = {A^{c_p}_{u_p}}, p = 1..n, finite with n >= 1, of agents of commons in I, each given by a sigma-checkpoint,
  its state at one of its sigma-events, which may be that of any ancestor; the parents are admitted by a compatibility
  predicate compat of rho on sigma-checkpoints, compat = 1 on the sigma-checkpoint of each parent; (2) the reproduction
  procedure rho, a deterministic procedure that takes the parents' restricted snapshots and the anchoring commit kappa
  and returns the child's seed state, an element of P^(A^c_{u'}) x B^(A^c_{u'}); rho is itself versioned by a commit
  reference; (3) the inheritance parameter kappa, a commit of S^c at which the event is anchored, with per-parent
  commits kappa_p; the seed state at the child's first active time b_1 is
  rho({snapshot(S^{c_p}, kappa_p)|V^{c_p,i_p} : A^{c_p}_{u_p} in P}, kappa), i_p the operator index of u_p, V^{c_p,i_p}
  the agents whose label has operator index i_p, X |-> X|W a declared restriction of the states of S^{c_p} to the part
  that belongs to the agents of W; (4) the child A^c_{u'}: at arity 1 the parent A^c_u lies in c under O^c_i, rho is
  snapshot-and-restrict, kappa_p = kappa, and the child is A^c_{u k}, k in N_{>0}, on the parent's offspring edge; at
  arity >= 2 the child is a recombinant A^c_{i j'}, with a fresh index j' not in J^{c,i} that is then added to J^{c,i},
  and O^c_i may differ from every parent's operator.

The model, and what it fixes:
- `Frame`: what an event reads. The labels of Dfn-OpPrefixLabel are NOT built: a label A^c_u is a commons with an
  abstract word u, and words carry an operator-index map (u's first letter i), an offspring map (u |-> u k, the
  offspring edge) and a root map ((i, j) |-> the root word i j), with no law assumed of them. `V c` is V^c, its time
  dropped, and `Vop c i` is V^{c,i}. The states of every S^c lie in one type `St`, the restricted parts in one type
  `Part`, and the seed states of every child in one product `Priv × Bcast` (P^(v) x B^(v)).
- `Parent`: A^{c_p}_{u_p} with the sigma-event of its sigma-checkpoint and its commit kappa_p. A sigma-checkpoint is the
  state at that event, so the event identifies it; it lies on the parent's chain `xi c_p u_p`, a list, as
  `ProveDog.IAS.SigmaChain.commonsChain` takes each agent's chain. "Any ancestor" is a permission: no ancestry is
  needed.
- `Procedure`: rho as a function (deterministic) of the SET of restricted snapshots, as the canon writes it, and of the
  anchoring commit, with `compat` and the commit `version`. `Kappa` is named as in the core's later `Birth` record
  , which is not stated here.
- `Event`: the tuple with c, the receiving operator's index i, and J^{c,i} just before (`roots`) and just after
  (`rootsAfter`). `seed` is item 3's right-hand side. `IsReproduction` is items 1 and 4: P non-empty (finite, a
  Finset), one sigma-checkpoint per agent, each parent a digital agent of its commons with its checkpoint on its chain
  and admitted by compat; arity 1 with J^{c,i} unchanged (Dfn-OpPrefixLabel: A^c_{u k} is no root label); arity >= 2.
- Snapshot-and-restrict: on one restricted snapshot X, rho returns X read as a seed state. The canon leaves that reading
  implicit (X is a part of S^c's states, the seed is in P x B); the model names it, the declared map `Frame.load`.
- A point named, not changed: the restriction is to the whole roster V^{c_p,i_p}, so two parents of one operator in one
  commons at one commit hand rho the same restricted snapshot, and rho, reading the canon's set, sees it once.

Not stated: the times (b_1, V^c(t), J^{c,i}(t)); that kappa and kappa_p are commits of S^c and S^{c_p}; any tie between
kappa_p and the parent's sigma-checkpoint (the canon states none); the In words (kappa between HEAD and template,
chosen by the operator); the Status beyond bit-exact re-checkability (the specification in force at kappa, the
pairing-private belief, the subgraphs that reach an ancestor's checkpoint, a recombinant not a root agent).

Labels such as Dfn-Reproduction refer to the IAS Book (the canon).

FIDELITY: partial: items 1-4 over abstract types (labels not built; one state, part and seed type for all commons and
agents; a sigma-checkpoint by its sigma-event; `load` declared for snapshot-and-restrict; J^{c,i} unchanged at arity 1
read from Dfn-OpPrefixLabel); the times, the commit membership of kappa and kappa_p, the In words and the Status
beyond its first law are missing.
-/

@[expose] public section

namespace ProveDog.IAS.Reproduction

/-- What a reproduction event reads (Dfn-Reproduction): the digital agents of each commons, the abstract label maps
(Dfn-OpPrefixLabel, labels not built), the per-commons state at a commit, the declared restriction, and the reading of
a restricted snapshot as a seed state. -/
structure Frame (Commons Word Kappa St Part Priv Bcast : Type*) where
  /-- The digital agents V^c of each commons, as label words (Dfn-CoreSignature), the time dropped. -/
  V : Commons → Set Word
  /-- The operator index of a label word, its first letter i (Dfn-OpPrefixLabel). -/
  opIdx : Word → ℕ
  /-- The offspring edge u ↦ u k of the operator-rooted tree (Dfn-OpPrefixLabel). -/
  offspring : Word → ℕ → Word
  /-- The root word i j of the operator index i and the root index j (Dfn-OpPrefixLabel). -/
  root : ℕ → ℕ → Word
  /-- snapshot(S^c, κ): the state of the per-commons factor S^c at the commit κ (Dfn-SubstrateSignature). -/
  snapshot : Commons → Kappa → St
  /-- The declared restriction X ↦ X|W of the states of S^c to the part that belongs to the agents of W. -/
  restrict : Commons → Set Word → St → Part
  /-- A restricted snapshot read as a seed state, what snapshot-and-restrict returns (declared; not the canon's). -/
  load : Part → Priv × Bcast

/-- A parent A^{c_p}_{u_p} (Dfn-Reproduction, items 1 and 3): its commons, its label word, the sigma-event at which its
sigma-checkpoint is taken, and its per-parent commit κ_p. -/
structure Parent (Commons Word Ev Kappa : Type*) where
  commons : Commons
  word : Word
  ckpt : Ev
  kappa : Kappa

/-- A reproduction procedure ρ (Dfn-Reproduction, item 2): deterministic, a function from the parents' restricted
snapshots and the anchoring commit to the child's seed state; its compatibility predicate on sigma-checkpoints, each
read by its sigma-event; and the commit reference that versions it. -/
structure Procedure (Ev Kappa Part Priv Bcast : Type*) where
  run : Finset Part → Kappa → Priv × Bcast
  compat : Ev → Bool
  version : Kappa

/-- A reproduction event (P, ρ, κ, A^c_{u'}) in the commons `commons` for the receiving operator of index `op`
(Dfn-Reproduction): the child is A^c_{child}; `roots` and `rootsAfter` are J^{c,i} just before and just after it. -/
structure Event (Commons Word Ev Kappa Part Priv Bcast : Type*) where
  commons : Commons
  op : ℕ
  parents : Finset (Parent Commons Word Ev Kappa)
  rho : Procedure Ev Kappa Part Priv Bcast
  kappa : Kappa
  child : Word
  roots : Finset ℕ
  rootsAfter : Finset ℕ

variable {Commons Word Ev Kappa St Part Priv Bcast : Type*}

/-- The arity n of an event, the number of its parents. -/
def Event.arity (e : Event Commons Word Ev Kappa Part Priv Bcast) : ℕ := e.parents.card

/-- V^{c,i}: the digital agents of `c` whose label has operator index `i` (Dfn-Reproduction, item 3). -/
def Frame.Vop (F : Frame Commons Word Kappa St Part Priv Bcast) (c : Commons) (i : ℕ) : Set Word :=
  {u | u ∈ F.V c ∧ F.opIdx u = i}

/-- A parent's restricted snapshot, snapshot(S^{c_p}, κ_p)|V^{c_p, i_p} (Dfn-Reproduction, item 3). -/
def restricted (F : Frame Commons Word Kappa St Part Priv Bcast) (p : Parent Commons Word Ev Kappa) : Part :=
  F.restrict p.commons (F.Vop p.commons (F.opIdx p.word)) (F.snapshot p.commons p.kappa)

/-- **The seed state (Dfn-Reproduction, item 3).** The child's state at its first active time b_1: ρ applied to the set
of the parents' restricted snapshots and to the anchoring commit κ. -/
def seed [DecidableEq Part] (F : Frame Commons Word Kappa St Part Priv Bcast)
    (e : Event Commons Word Ev Kappa Part Priv Bcast) : Priv × Bcast :=
  e.rho.run (e.parents.image (restricted F)) e.kappa

/-- ρ is snapshot-and-restrict (Dfn-Reproduction, item 4, arity 1): on one restricted snapshot `X`, whatever the
commit, it returns `X` read as a seed state by `load`. -/
def SnapshotAndRestrict (load : Part → Priv × Bcast) (rho : Procedure Ev Kappa Part Priv Bcast) : Prop :=
  ∀ (X : Part) (κ : Kappa), rho.run {X} κ = load X

/-- **A reproduction event (Dfn-Reproduction, items 1 and 4).** `xi c u` is the sigma-chain of the agent A^c_u. The
parents are finite (a Finset) and at least one, one sigma-checkpoint per agent, each a digital agent of its commons
whose checkpoint is a sigma-event of its chain that compat admits. At arity 1 the parent lies in c under O^c_i, κ_p = κ,
ρ is snapshot-and-restrict, the child is on the parent's offspring edge u ↦ u k with k > 0, and J^{c,i} is unchanged.
At arity ≥ 2 the child is the root word i j' of a fresh j' ∉ J^{c,i}, then added to J^{c,i}. -/
def IsReproduction (F : Frame Commons Word Kappa St Part Priv Bcast) (xi : Commons → Word → List Ev)
    (e : Event Commons Word Ev Kappa Part Priv Bcast) : Prop :=
  e.parents.Nonempty ∧
  (∀ p ∈ e.parents, p.word ∈ F.V p.commons ∧ p.ckpt ∈ xi p.commons p.word ∧ e.rho.compat p.ckpt = true) ∧
  (∀ p ∈ e.parents, ∀ q ∈ e.parents, p.commons = q.commons → p.word = q.word → p = q) ∧
  (e.arity = 1 → ∀ p ∈ e.parents, p.commons = e.commons ∧ F.opIdx p.word = e.op ∧ p.kappa = e.kappa ∧
    SnapshotAndRestrict F.load e.rho ∧ (∃ k : ℕ, 0 < k ∧ e.child = F.offspring p.word k) ∧
    e.rootsAfter = e.roots) ∧
  (2 ≤ e.arity → ∃ j : ℕ, j ∉ e.roots ∧ e.child = F.root e.op j ∧ e.rootsAfter = insert j e.roots)

end ProveDog.IAS.Reproduction
