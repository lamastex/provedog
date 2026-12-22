/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Chain

/-!
# Self-certifying commons identity: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.CommonsIdentity (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.IAS.CommonsIdentity`) and the proof layer (`ProveDog.ProveDog.IAS.CommonsIdentity`). It
holds no theorem.

Split from ProveDog's v4.32 development module `IasCert/Paper/CommonsIdentity.lean` (namespace
`IasCert.Paper.CommonsIdentity`; the ledger row Paper.CommonsIdentity, Prp-SelfCertifyingIdentity). The definitions
are moved here verbatim, in source order, into the namespace `ProveDog.IAS.CommonsIdentity`: a key event `KEvent` (the
key it reveals and a digest committing to the next key), one step of a log `Step`, a valid key event log `ValidLog`
(non-empty, every step revealing the committed key) and the identity of a log `ident` (the digest of its genesis
event). No definition body uses a theorem of the module.

The model, from the source's header: self-certifying names (SFS, Mazieres et al. 1999) and key event logs with
pre-rotation (KERI, Smith 2019), borrowed, not reinvented. Cryptography enters only as two named conditions, never as
axioms: `H` and `G` injective on the values used (collision resistance, idealised), and a party can sign with `k` only
if it holds `k`'s secret (unforgeability).

Labels such as Prp-SelfCertifyingIdentity refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.CommonsIdentity

/-- A key event: the key it reveals, and a digest committing to the next key. -/
structure KEvent (Key Dig : Type*) where
  key  : Key
  next : Dig

variable {Key Dig Id : Type*}

/-- One step of a log reveals the committed key. -/
def Step (H : Key → Dig) (e f : KEvent Key Dig) : Prop :=
  H f.key = e.next

/-- A valid key event log: non-empty, every step reveals the key the previous event committed to. -/
def ValidLog (H : Key → Dig) (L : List (KEvent Key Dig)) : Prop :=
  L ≠ [] ∧ L.IsChain (Step H)

/-- The self-certifying identity of a log: the digest of its genesis event. -/
def ident (G : KEvent Key Dig → Id) (L : List (KEvent Key Dig)) (h : L ≠ []) : Id :=
  G (L.head h)

end ProveDog.IAS.CommonsIdentity
