/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Subset-private memory (Dfn-SubsetPrivateMemory): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.SubsetPrivateMemory (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.SubsetPrivateMemory`) and, once its law is lifted, by the proof layer. It holds no
theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-SubsetPrivateMemory (the IAS Book, bb-v1.2.2
l.798-824), replacing the partial carrier of the OS dialect (`IasCert.OSSubset.LReadIso.privMem` and its siblings:
the singleton S = {agent l} at mode 0700, with the general access set not stated). The canon, in its words:

  Let E^c = O^c disjoint-union V^c be the entity set of commons c, operators and digital agents. For any non-empty
  subset S of E^c, a subset-private memory M_S is a substrate-space together with its declared access set S, the
  entities intended to read and write it, and its access predicate: an entity e in E^c is permitted to read and write
  M_S if and only if e in S.

The model, and what it fixes:
- `Entity` is the entities' type (operators and digital agents alike: the definition does not tell them apart);
  `Space` an abstract type of substrate-spaces. A memory is a space with a non-empty finite access set
  (`Memory`); `OfCommons entities M` says its access set lies in the commons' entity set E^c.
- `Permitted M e`, the access predicate: e is permitted to read and write M exactly when e is in the access set. One
  predicate for reads and writes, as in the canon.
- `atomic v sp`, the canon's first instance (|S| = 1, S = {v}).
- Who in fact reads or writes is not part of the definition (the canon's Status); that enforcement is
  Dfn-EnforcedAccessPath's and Prp-MemInviol's.

Labels such as Dfn-SubsetPrivateMemory refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.SubsetPrivateMemory

/-- **A subset-private memory (Dfn-SubsetPrivateMemory)**: a substrate-space with its declared, non-empty access
set. -/
structure Memory (Entity Space : Type*) where
  space : Space
  access : Finset Entity
  access_nonempty : access.Nonempty

variable {Entity Space : Type*}

/-- The access predicate: an entity is permitted to read and write the memory exactly when it is in the access set. -/
def Permitted (M : Memory Entity Space) (e : Entity) : Prop := e ∈ M.access

/-- The memory belongs to a commons with entity set `entities`: its access set is a subset of E^c. -/
def OfCommons (entities : Finset Entity) (M : Memory Entity Space) : Prop := M.access ⊆ entities

/-- The atomic instance (|S| = 1, S = {v}): the memory of one entity, such as a canonical label's memory directory. -/
def atomic (v : Entity) (sp : Space) : Memory Entity Space :=
  ⟨sp, {v}, Finset.singleton_nonempty v⟩

end ProveDog.IAS.SubsetPrivateMemory
