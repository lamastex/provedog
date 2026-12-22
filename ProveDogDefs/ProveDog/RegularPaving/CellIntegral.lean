/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The book's cells as measure-theoretic objects, and the histogram: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.CellIntegral. Of the three layers (definitions, statements, proofs), this
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.CellIntegral`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.CellIntegral`). It holds no theorem.

Split from the module `ProveDog.ProveDog.RegularPaving.CellIntegral` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.CellIntegral`): the definitions are moved here verbatim, in source order, with the source's
`noncomputable` mark: `bookInterval` (the book's interval `[a, b)` on one axis, closed at `b` when `b` is the upper end
of the closed root box), `NonNested` (no label of a finite set is an ancestor-or-self of another, as the leaves of a
paving) and `hist` (the histogram of a finite label set, as a function on `ℝ^d`). No body uses a theorem. The bodies
use Locate's `bookCell` and Labels' `AncOrSelf`, so this layer imports those two Defs layers (Locate's re-exports
Aspect's) and narrow Mathlib (`ℝ`, `Set.indicator`, the finite sum). Its `open` lines name only those two
definitions; Labels' is opened at its new namespace, `ProveDog.RegularPaving.Labels` (the source opened the v4.32
development's `L1MDE.Labels`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.CellIntegral

open ProveDog.RegularPaving.Labels (AncOrSelf)
open ProveDog.RegularPaving.Locate (bookCell)

/-! ### The book's interval on one axis -/

/-- **The book's interval** `[a, b)` on one axis, closed at `b` exactly when `b` is the upper end `c` of the closed root
box on that axis (sec-rp: "an interval reaching the upper end of the root box on its coordinate stays closed"). -/
def bookInterval (a b c : ℝ) : Set ℝ := {t | a ≤ t ∧ t ≤ b ∧ (b ≠ c → t < b)}

variable {d : ℕ} [NeZero d]

/-- **Non-nested labels** (an antichain, as the leaves of a paving): no label of `L` is an ancestor-or-self (Labels'
`AncOrSelf`) of another label of `L`. -/
def NonNested (L : Finset (List Bool)) : Prop := ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ¬ AncOrSelf l l'

/-- **The histogram** of the finite label set `L` with values `val`, as a function on `ℝ^d`: the sum over `l ∈ L` of
`val l` on the book's cell of `l` (Dfn-MRP, the SRP histogram `f_{n,s}(x) = val(u)` for `x ∈ x_u`, and `0`
outside the leaves). For non-nested `L` it is the value of the one leaf whose cell holds `x`
(`hist_eq_of_mem`, `hist_eq_of_locate`, `hist_eq_zero`). -/
noncomputable def hist (xlo w0 : Fin d → ℝ) (L : Finset (List Bool)) (val : List Bool → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ l ∈ L, (bookCell xlo w0 l).indicator (fun _ => val l) x

end ProveDog.RegularPaving.CellIntegral
