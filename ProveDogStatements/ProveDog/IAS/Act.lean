/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Act
public import Mathlib.Order.Disjoint

/-!
# Act, the acts available at the boundary (Dfn-Act): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.Act (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: two laws that check Dfn-Act's definition (bb-v1.2.2 l.1448-1468).
- A characterising lemma: an action is an act of a crossing exactly when its capability lies within the scope of the
  crossing's active taskset, is disjoint from the deny tier, and its verdict at the decision point is allow or warn.
  It splits the canon's a <= phi(T) rcomp Deny by the relative complement (Dfn-CapRelativeComplement), and it is
  Rmk-KineticActKinds' admissibility clause (l.1471) word for word, kind-blind.
- A non-vacuity lemma: abstaining at every crossing is an act assignment, whatever the boundary, so the abstention 0
  is always available.

NEW theorems: stated here.

Labels such as Dfn-Act refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Act

variable {At V Action X : Type*} [DecidableEq At]

/-- **The alphabet, characterised (Dfn-Act).** An action is an act of the crossing exactly when its capability lies
within the capability scope of the active taskset, is disjoint from the deny tier, and its verdict at the decision
point is allow or warn. -/
theorem mem_alphabet_iff (cap : Action → Finset At) (b : Boundary At V Action) (α : Action) :
    α ∈ alphabet cap b ↔
      cap α ⊆ phi b.allowlist b.taskset ∧ Disjoint (cap α) b.deny ∧
        (b.verdict α = Decision.allow ∨ b.verdict α = Decision.warn) := by
  sorry

/-- **The abstention is always available (Dfn-Act, non-vacuity).** Abstaining at every crossing is an act
assignment, whatever the boundary at each crossing. -/
theorem isActAssignment_abstain (cap : Action → Finset At) (b : X → Boundary At V Action) :
    IsActAssignment cap b (fun _ => none) := by
  sorry

end ProveDog.IAS.Act
