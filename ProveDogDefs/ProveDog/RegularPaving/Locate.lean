/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Aspect

/-!
# Point location in the regular scheme on a general root box: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Locate. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Locate`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Locate`).
It holds no theorem.

Split from the module `ProveDog.ProveDog.RegularPaving.Locate` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.Locate`): the definitions are moved here verbatim, in source order, with the source's
`noncomputable` marks: `mid` (the midpoint of the cut of the box of a label), `locate` (the depth-`L` label of a point)
and `bookCell` (the book's cell of a label). No body uses a theorem. The bodies use only Aspect's definitions (`box`,
`widths`, `splitAxis`, `closedBox`), so this layer imports Aspect's Defs layer and not Labels' (a label here is a plain
`List Bool`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Locate

open ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

/-! ### The midpoint of a cut, and the label of a point -/

/-- The midpoint of the cut of the box of `q`, on its split axis `ι_{|q|} = splitAxis w0 |q|`. -/
noncomputable def mid (xlo w0 : Fin d → ℝ) (q : List Bool) : ℝ :=
  (box xlo w0 q).1 (splitAxis w0 q.length) + widths w0 q.length (splitAxis w0 q.length) / 2

/-- The depth-`L` label of the cell holding the point `x`: at each depth, the right child (`true`) exactly when the
midpoint of the cut is at most `x` on the split axis (Dfn-RP; the left child is half-open at the cut). -/
noncomputable def locate (xlo w0 x : Fin d → ℝ) : ℕ → List Bool
  | 0 => []
  | L + 1 => decide (mid xlo w0 (locate xlo w0 x L) ≤ x (splitAxis w0 (locate xlo w0 x L).length)) ::
      locate xlo w0 x L

/-! ### The book's cells -/

/-- **The book's cell of the label `q`** (sec-rp, the convention of the closed root box: "Every box below it is
then a product of half-open intervals, except that an interval reaching the upper end of the root box on its coordinate
stays closed"). On each axis `i` the interval is `[lo_i, lo_i + w_i)`, closed at `lo_i + w_i` exactly when that is the
upper end `xlo_i + w0_i` of the closed root box. Stated as: the closed box of `q`, and on each axis `x_i < lo_i + w_i`
unless `lo_i + w_i = xlo_i + w0_i`. (Aspect's `cell` is the plain half-open box, open at every upper end.) -/
def bookCell (xlo w0 : Fin d → ℝ) (q : List Bool) : Set (Fin d → ℝ) :=
  {x | x ∈ closedBox xlo w0 q ∧
    ∀ i, (box xlo w0 q).1 i + (box xlo w0 q).2 i ≠ xlo i + w0 i → x i < (box xlo w0 q).1 i + (box xlo w0 q).2 i}

end ProveDog.RegularPaving.Locate
