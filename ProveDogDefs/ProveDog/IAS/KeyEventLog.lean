/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.CommonsIdentity

/-!
# The self-certifying commons identity (Dfn-CommonsIdentity): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.KeyEventLog (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by the Statements layer
(`ProveDogStatements.ProveDog.IAS.KeyEventLog`) and, once its laws are lifted, by the proof layer. It holds no theorem.

NEW in the release (no v4.32 port): the canon's statement of Dfn-CommonsIdentity (the IAS Book, bb-v1.2.2
l.4132-4137), over the ported carrier `ProveDog.IAS.CommonsIdentity` (the key events `KEvent`, the step `Step`, the
valid log `ValidLog`, the identity `ident`: the key chain and G(e_0), which Prp-SelfCertifyingIdentity's certificate
uses, left unchanged). This module adds what that carrier lacks: each event signed with its own key, the genesis
event also signed with the founders' current keys, and the current key. The canon, in its words:

  A key event e = (k, n) carries a public key k and a digest n that commits to the next key. A key event log of a
  commons is a non-empty sequence e_0, e_1, ..., e_m in which each event after the first reveals the key its
  predecessor committed to, H(k_(i+1)) = n_i, and each event is signed with its own key; e_0 is the genesis event,
  created and signed by the commons itself at its establishment and, for a commons established by other commons (its
  founders), also signed with the founders' current keys. The identity of the commons is the digest G(e_0) of its
  genesis event, and its current key is the key of the last event.

The model, and what it fixes:
- Signatures are idealised as a relation `signedBy e k` (event e carries a signature made with key k); that only a
  key's holder can sign is Prp-SelfCertifyingIdentity's hypothesis, not part of the definition.
- `founders` lists the founders' current keys; it is empty for a commons no other commons established. That the
  commons itself created e_0 is not modelled beyond its signature with e_0's own key.
- The identity is the carrier's `ident G L h` = G(e_0); the current key is `currentKey L h`, the last event's key.

Labels such as Dfn-CommonsIdentity refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.KeyEventLog

open ProveDog.IAS.CommonsIdentity

variable {Key Dig : Type*}

/-- **A key event log (Dfn-CommonsIdentity).** A valid log (non-empty, each event revealing the key its predecessor
committed to), each event signed with its own key, and its genesis event also signed with each founder's current key. -/
def IsLog (H : Key → Dig) (signedBy : KEvent Key Dig → Key → Prop) (founders : List Key)
    (L : List (KEvent Key Dig)) : Prop :=
  ValidLog H L ∧ (∀ e ∈ L, signedBy e e.key) ∧ ∀ e0, L.head? = some e0 → ∀ k ∈ founders, signedBy e0 k

/-- The current key of a log: the key of its last event. -/
def currentKey (L : List (KEvent Key Dig)) (h : L ≠ []) : Key := (L.getLast h).key

end ProveDog.IAS.KeyEventLog
