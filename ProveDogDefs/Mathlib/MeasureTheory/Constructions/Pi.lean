/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# The coordinate swap of a sample and its ghost: the definition (the Defs layer)

Map home: ProveDog.Mathlib.MeasureTheory.Constructions.Pi. Of the three layers (definitions,
statements, proofs), this is the `ProveDogDefs` layer: the definitions only, trusted, imported by
both the Statements layer (`ProveDogStatements.Mathlib.MeasureTheory.Constructions.Pi`) and the
proof layer (`ProveDog.Mathlib.MeasureTheory.Constructions.Pi`). It holds no theorem.

`MeasureTheory.swapAt σ` swaps `x j` and `x' j` in a pair `(x, x')` of samples of size `n`, exactly
at the coordinates `j` where `σ j` holds.

Split from `ProveDog.DecisionTheory.VC.GhostSwap` of the v4.32 development. The definition is moved
verbatim from the shared namespace `ProveDog.DecisionTheory.VC` to Mathlib's `MeasureTheory`, with
the source's `variable` line, so its signature is the source's. The upstream PR may state it more
generally; this file does not.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Swap `x j` and `x' j` exactly where `σ j` holds. -/
def swapAt {n : ℕ} (σ : Fin n → Bool) (z : (Fin n → X) × (Fin n → X)) : (Fin n → X) × (Fin n → X) :=
  (fun j => if σ j then z.2 j else z.1 j, fun j => if σ j then z.1 j else z.2 j)

end MeasureTheory
