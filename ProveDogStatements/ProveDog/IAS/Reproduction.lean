/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Reproduction

/-!
# Reproduction event with inheritance parameter kappa (Dfn-Reproduction): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.Reproduction (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: two laws that check Dfn-Reproduction's definition (bb-v1.2.2 l.4744-4783).
- The claim the canon's Status makes of it (l.4775-4776): "The parameter kappa is discrete, a commit reference, so a
  reproduction is bit-exactly re-checkable from rho and the parents' snapshots." Two events with the same rho, the same
  kappa and the same set of the parents' restricted snapshots have the same seed state, whatever their frames, the
  parents' checkpoints, the children and the operators. Near definitional: rho is a function.
- A non-vacuity lemma at arity 1 (item 4, l.4763-4765, classical single-parent reproduction): for a digital agent
  A^c_u, a sigma-event of its chain that compat admits, a snapshot-and-restrict rho, a commit kappa and k > 0, an
  arity-1 reproduction event exists with that parent, the child A^c_{u k} on the parent's offspring edge, and the seed
  the parent's snapshot at kappa restricted to V^{c,i}, read as a seed state.

NEW theorems: stated here.

Labels such as Dfn-Reproduction refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Reproduction

variable {Commons Word Ev Kappa St Part Priv Bcast : Type*} [DecidableEq Part]

/-- **Bit-exact re-checkability (Dfn-Reproduction, its Status).** Two events with the same procedure ρ, the same
anchoring commit κ and the same set of the parents' restricted snapshots, each read in its own frame, have the same
seed state. -/
theorem seed_eq_of_restricted_eq (F F' : Frame Commons Word Kappa St Part Priv Bcast)
    (e e' : Event Commons Word Ev Kappa Part Priv Bcast) (hrho : e.rho = e'.rho) (hkappa : e.kappa = e'.kappa)
    (hsnap : e.parents.image (restricted F) = e'.parents.image (restricted F')) :
    seed F e = seed F' e' := by
  sorry

/-- **An arity-1 reproduction event exists (Dfn-Reproduction, non-vacuity).** For a digital agent A^c_u of `c`, a
sigma-event `x` of its chain that ρ's compat admits, a snapshot-and-restrict ρ, a commit κ and `k > 0`, there is a
reproduction event in `c` for the parent's own operator with the one parent A^c_u at `x` and κ_p = κ, anchored at κ,
whose child A^c_{u k} is on the parent's offspring edge and whose seed is the parent's restricted snapshot at κ, read
as a seed state. -/
theorem exists_isReproduction_arity_one (F : Frame Commons Word Kappa St Part Priv Bcast)
    (xi : Commons → Word → List Ev) (rho : Procedure Ev Kappa Part Priv Bcast) (c : Commons) (u : Word) (x : Ev)
    (κ : Kappa) (k : ℕ) (hu : u ∈ F.V c) (hx : x ∈ xi c u) (hcompat : rho.compat x = true)
    (hrho : SnapshotAndRestrict F.load rho) (hk : 0 < k) :
    ∃ e : Event Commons Word Ev Kappa Part Priv Bcast, IsReproduction F xi e ∧ e.arity = 1 ∧
      e.parents = {(⟨c, u, x, κ⟩ : Parent Commons Word Ev Kappa)} ∧ e.commons = c ∧ e.op = F.opIdx u ∧
      e.rho = rho ∧ e.kappa = κ ∧ e.child = F.offspring u k ∧
      seed F e = F.load (restricted F (⟨c, u, x, κ⟩ : Parent Commons Word Ev Kappa)) := by
  sorry

end ProveDog.IAS.Reproduction
