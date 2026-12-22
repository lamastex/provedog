/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Logic.Function.Basic

/-!
# DORMAYADIE, `\clear` is a loss-free control action under Sigma-retention: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.Dormayadie (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.IAS.Dormayadie`) and the proof layer (`ProveDog.ProveDog.IAS.Dormayadie`). It holds no
theorem.

Split from ProveDog's v4.32 development module `IasCert/Paper/Dormayadie.lean` (namespace `IasCert.Paper`; the ledger
row Paper.Dormayadie). The definitions are moved here verbatim, in source order, into the namespace
`ProveDog.IAS.Dormayadie`: the state `St` (a process's working context `ctx` and its retained snapshot `snap`), the
helpers `externaliseVal` and `recoverVal`, the three control actions `externalise`, `clear` and `recover`, and the
precondition `sigmaReachable`. No definition body uses a theorem of the module.

The model, from the source's header: `St` abstracts the two Sigma-relevant fields of the Haskell state of ias-core's
`Ias.Clear` (iplikidi/src/Ias/Clear.hs): `ctx` is the working-context store (`none` = an absent process) and `snap`
is the function that reads i's externalised snapshot off the Sigma-event set. The laws depend on Sigma only through
that function's value at i; the parse/encode round trip and the single-snapshot invariant are the Haskell's, tested
there by QuickCheck. `clear` and `recover` act through `Option.map` on the current cell, so neither brings an absent
context into being (`M.adjust`, never `M.insert`).

Labels such as Prp-Dormayadie refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.Dormayadie

variable {Pid Context : Type*} [DecidableEq Pid] [Zero Context]

/-- A faithful abstraction of `GState`'s two Sigma-relevant fields: `ctx` is `gsCtx` (the working-context store;
`none` = an absent process), and `snap` is `ctxSnapshot · gsSigma` (i's externalised snapshot on the Sigma-chain). -/
structure St (Pid Context : Type*) where
  ctx  : Pid → Option Context
  snap : Pid → Option Context

/-- The snapshot i carries after `externalise` (helper; a top-level `match` so it parses cleanly outside the
`{ s with ... }` structure-update). -/
def externaliseVal (i : Pid) (s : St Pid Context) : Option Context :=
  match s.ctx i with
  | none   => s.snap i
  | some c => some c

/-- The cell i carries after `recover` (helper; top-level `match`). -/
def recoverVal (i : Pid) (s : St Pid Context) : Option Context :=
  match s.snap i with
  | none   => s.ctx i
  | some c => (s.ctx i).map (fun _ => c)

/-- `externalise i`: emit i's context to the Sigma-chain (the Sigma-before-clear discipline). No-op if i is absent.
Mirrors `Ias.Clear.externalise`. -/
def externalise (i : Pid) (s : St Pid Context) : St Pid Context :=
  { s with snap := Function.update s.snap i (externaliseVal i s) }

/-- `clear i`: the `\clear` control action -- drop i's working context to the zero cell. `Option.map` keeps `none` as
`none`: an absent context is NOT resurrected (the `M.adjust`, not `M.insert`, semantics of `Ias.Clear.clear`). -/
def clear (i : Pid) (s : St Pid Context) : St Pid Context :=
  { s with ctx := Function.update s.ctx i ((s.ctx i).map (fun _ => (0 : Context))) }

/-- `recover i`: reconstruct i's context from its Sigma-snapshot, if any. Restores an EXISTING process only --
`Option.map` over the current cell never resurrects an absent one (mirrors `Ias.Clear.recover`'s `M.adjust`). -/
def recover (i : Pid) (s : St Pid Context) : St Pid Context :=
  { s with ctx := Function.update s.ctx i (recoverVal i s) }

/-- `sigmaReachable i`: i's CURRENT context is recoverable from Sigma. The DORMAYADIE precondition. An absent context
is trivially reachable (nothing to lose). Mirrors `Ias.Clear.sigmaReachable`. -/
def sigmaReachable (i : Pid) (s : St Pid Context) : Prop :=
  match s.ctx i with
  | none   => True
  | some c => s.snap i = some c

end ProveDog.IAS.Dormayadie
