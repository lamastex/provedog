/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.SubsetPrivateMemory
public import Mathlib.Data.Finset.Basic

/-!
# Subset-private memory (Dfn-SubsetPrivateMemory): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.SubsetPrivateMemory (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the law that checks Dfn-SubsetPrivateMemory's definition at its atomic instance (|S| = 1,
S = {v}), the instance Prp-MemInviol is about: exactly one entity is permitted, v itself. A NEW theorem: stated here.

Labels such as Dfn-SubsetPrivateMemory refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.SubsetPrivateMemory

variable {Entity Space : Type*}

/-- **The atomic instance permits exactly its one entity (Dfn-SubsetPrivateMemory, |S| = 1).** -/
theorem permitted_atomic_iff (v e : Entity) (sp : Space) :
    Permitted (atomic v sp) e ↔ e = v := by
  sorry

end ProveDog.IAS.SubsetPrivateMemory
