/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Defs

/-!
# Act, the acts available at the boundary (Dfn-Act): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.Act (the three layers: definitions, statements, proofs). This is the `ProveDogDefs`
layer: the definitions only, trusted, imported by the Statements layer (`ProveDogStatements.ProveDog.IAS.Act`) and,
once its laws are lifted, by the proof layer. It holds no theorem.

NEW in the release (no v4.32 carrier): the canon's statement of Dfn-Act (the IAS Book, bb-v1.2.2 l.1448-1468), with
the typing of Rmk-KineticActKinds (l.1470-1474). Neither near carrier is the canon's object: `IasCert.Paper.Act`
(KernelFeasible.lean l.101) is the kernel's four controls (emit, clear, tier, pop), with no capability, verdict or
abstention; `IasCert.Paper.NonSelfLiftable.Admissible` (l.42) is the capability clause alone. The canon, in its words:

  The boundary of the substrate is the capability lattice of Dfn-IPLiKiDiProjection together with the decision point
  of Dfn-DecisionPoint; a crossing is an item presented at it. The acts available at a crossing form the
  capability-admissible alphabet A: the actions whose capability a is admissible under the active taskset T of the
  crossing in the sense of Dfn-NonSelfLiftable, a <= phi(T) rcomp Deny (Dfn-CapRelativeComplement), and whose verdict
  at the decision point is allow or warn; a distinguished abstention 0 is adjoined. An act assignment Act assigns to
  each crossing one element of A ∪ {0}: at each crossing the acting entity acts (an element of A, an act) or abstains
  (0).

The model, and what it fixes:
- Cap is `Finset At`, finite sets of capability atoms ordered by inclusion, with Finset's set difference as the
  relative complement (Dfn-CapRelativeComplement, l.1437). A state's lattice, the subsets of its finite atom set, is an
  interval of it; an open atom type carries the field of atoms that grows across states (l.1444).
- `phi allowlist T`, the IPLiKiDi projection (Dfn-IPLiKiDiProjection, l.3213-3215): the union of the allowlists of the
  tasks of T (`Finset.sup` on this lattice). A taskset is a `Finset`: over a finite atom set every taskset has a finite
  sub-taskset with the same scope, so no alphabet is lost. `Admissible`: Dfn-NonSelfLiftable's (l.3276-3277).
- `Decision`, the four decisions of Dfn-DecisionPoint (l.3462), and `Decision.Passes`, allow or warn, on which the call
  runs (l.3469-3470). A verdict is read by its decision: its obligations play no part in Dfn-Act. The order, the
  combining rule and the fail-safe are Dfn-DecisionPoint's, not stated here.
- `Boundary`: the boundary at one crossing: the allowlists and the deny tier of the crossing's lattice, the crossing's
  active taskset, and the decision point's verdict on each action. Crossings are an abstract type; `cap` gives each
  action its capability.
- `alphabet cap b` is the crossing's A; `withAbstention A` is A ∪ {0}, `none` the abstention 0 and `some α` the act α;
  `IsActAssignment cap b act`: at each crossing `x`, `act x` is in A ∪ {0} of the boundary `b x` there.
- `ActKind` and `ofKind` (Rmk-KineticActKinds, l.1471): a kind map types each action digital or kinetic, so
  A = A_dig ⊔ A_kin with A_k = `ofKind kind k A`. Admissibility is kind-blind: `alphabet` never reads the kind, and the
  abstention has none.

Not stated: the Status's readings (the abstention as the controlled chain's idle control and the operator controls
outside A, Dfn-ControlledSubstrateChain; Sigma_cap and Sigma_gate of the substrate structure; the negentropic
boundary), its openness, affinity and contrariety (an observation, an intent and an optional structure: no law), and
Rmk-KineticActKinds' journaling, its form of evidence and its authority clause (a kinetic act's capability admissible
only while the authority over the actuated body is).

Labels such as Dfn-Act refer to the IAS Book (the canon).

FIDELITY: exact (Dfn-Act, over abstract types, with the modelling points above); Rmk-KineticActKinds partial: its
typing and kind-blindness only.
-/

@[expose] public section

namespace ProveDog.IAS.Act

/-- The decisions of the decision point (Dfn-DecisionPoint), ordered allow < warn < hold < deny in the canon; hold
routes the call to an operator of the commons for approval. -/
inductive Decision where
  | allow
  | warn
  | hold
  | deny
  deriving DecidableEq, Repr

/-- The decision lets the call run (Dfn-DecisionPoint: the call runs only on allow or warn). -/
def Decision.Passes (d : Decision) : Prop := d = Decision.allow ∨ d = Decision.warn

/-- The kind of an act's effect (Rmk-KineticActKinds): a digital act changes the substrate's own state, a kinetic act
the physical world outside it. -/
inductive ActKind where
  | digital
  | kinetic
  deriving DecidableEq, Repr

/-- The boundary at one crossing (Dfn-Act): the allowlists and the deny tier of the capability lattice, the active
taskset of the crossing, and the decision of the decision point's verdict on each action. -/
structure Boundary (At V Action : Type*) where
  /-- Each task's allowlist: the atoms its allowlist patterns match (Dfn-IPLiKiDiProjection). -/
  allowlist : V → Finset At
  /-- The deny tier, the root-of-trust denies (Dfn-CapRelativeComplement). -/
  deny : Finset At
  /-- The active taskset of the crossing. -/
  taskset : Finset V
  /-- The decision of the decision point's verdict on each action at the crossing. -/
  verdict : Action → Decision

variable {At V Action X : Type*} [DecidableEq At]

/-- The IPLiKiDi projection (Dfn-IPLiKiDiProjection): a taskset's capability scope, the union of its tasks'
allowlists. -/
def phi (allowlist : V → Finset At) (T : Finset V) : Finset At := T.biUnion allowlist

/-- Admissibility (Dfn-NonSelfLiftable): an action of capability `a` is admissible under the taskset `T` when
`a ≤ phi T \ Deny`, the order of the capability lattice being inclusion. -/
def Admissible (allowlist : V → Finset At) (deny : Finset At) (T : Finset V) (a : Finset At) : Prop :=
  a ⊆ phi allowlist T \ deny

/-- **The capability-admissible alphabet A of a crossing (Dfn-Act).** The actions whose capability is admissible
under the crossing's active taskset and whose verdict at the decision point is allow or warn. -/
def alphabet (cap : Action → Finset At) (b : Boundary At V Action) : Set Action :=
  {α | Admissible b.allowlist b.deny b.taskset (cap α) ∧ (b.verdict α).Passes}

/-- The alphabet with the abstention adjoined, A ∪ {0}: `none` is the abstention 0, `some α` the act α of A. -/
def withAbstention (A : Set Action) : Set (Option Action) := {m | m = none ∨ ∃ α ∈ A, m = some α}

/-- **An act assignment (Dfn-Act).** At each crossing `x`, the boundary there being `b x`, one element of that
crossing's A ∪ {0}: the acting entity acts, with an act of the crossing's alphabet, or abstains. -/
def IsActAssignment (cap : Action → Finset At) (b : X → Boundary At V Action) (act : X → Option Action) : Prop :=
  ∀ x, act x ∈ withAbstention (alphabet cap (b x))

/-- The acts of one kind in an alphabet (Rmk-KineticActKinds): `ofKind kind .digital A` is A_dig and
`ofKind kind .kinetic A` is A_kin, so A = A_dig ⊔ A_kin. -/
def ofKind (kind : Action → ActKind) (k : ActKind) (A : Set Action) : Set Action := {α | α ∈ A ∧ kind α = k}

end ProveDog.IAS.Act
