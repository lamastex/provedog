/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Prop-NeighbourLabels, grid coordinates from the labels: the definitions (the Defs layer)

Map home: ProveDog.RegularPaving (section 4.2)
. Of the three layers (definitions, statements, proofs), this is the `ProveDogDefs` layer: the
definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.NeighbourLabels`) and the proof layer
(`ProveDog.ProveDog.RegularPaving.NeighbourLabels`). It holds no theorem.

The book, Prop-NeighbourLabels (l.2449-2459).

Ported from the v4.32 module `ProveDog.ProveDog.RegularPaving.NeighbourLabels` (provedog/ProveDog/ProveDog/
RegularPaving/NeighbourLabels.lean, lines 1-437: its header, the Labels part and section Cube; namespace unchanged,
`ProveDog.RegularPaving.NeighbourLabels`): `turns`, `nCuts`, `axisBits`, `ofBitsMSB`, `coord` and `interleave`, moved
verbatim, computable as in the source. The source opened `IasCert.L1MDE.Labels`; this file opens the release's
`ProveDog.RegularPaving.Labels`, whose `Label`, `bit` and `enc` are the same definitions (moved verbatim from the v4.32
Labels). IasCert's Labels has no `heap` or `low` definition: `heap_bit` and `low_cons` are theorem names, and
`lab(u) - 2^j` is written `enc p - 2 ^ p.length` in the statements, so no label definition is added here.

Not ported: the source's `gridEquiv`, an `Equiv` between the depth-`j` labels and the grid. Its four fields are the
theorems `coord_lt`, `length_interleave`, `interleave_coord` and `coord_interleave`, which this batch states (with the
same names) in the Statements layer; a Defs body cannot use a statement of that layer, and this layer holds no theorem.
Its content (a bijection onto the grid, with inverse `interleave`) is stated there as `gridEquiv_bijective` (injective
on the depth-`j` labels, onto the grid) together with `coord_lt` and the two inverse laws.

Two more, for the geometry of Prop-NeighbourLabels (i), (iii) and (iv) on the release's general root box:
- `cellWidth`, `h_{j,i} = w_i 2^{-n_i(j)}`: the definition of the source's section Shift (its line 594), the
  definition only; `noncomputable` as in the source (division in `ℝ`).
- `gridCell` (new): the box of (i) at the grid point `c`, closed at its upper end on axis `i` exactly when that end is
  the upper end of the closed root box, the book's convention (sec-rp; the same test as Locate's `bookCell`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.NeighbourLabels

open ProveDog.RegularPaving.Labels

variable {d : ℕ}

/-! ### Prop-NeighbourLabels (ii): the grid coordinates -/

/-- The turns of `u = ρ b_1 ⋯ b_j` with their depths, in the order of `t`: `(t - 1, b_t)`, the turn made along the
axis `ι_t` that cuts the nodes of depth `t - 1`. -/
def turns : Label → List (ℕ × Bool)
  | [] => []
  | b :: p => turns p ++ [(p.length, b)]

/-- `n_i(j) = |{t ≤ j : ι_t = i}|`, with `ι_{s+1} = ax s`. -/
def nCuts (ax : ℕ → Fin d) (j : ℕ) (i : Fin d) : ℕ := ((Finset.range j).filter fun s => ax s = i).card

/-- The bits `b_t` with `ι_t = i`, in the order of `t`. -/
def axisBits (ax : ℕ → Fin d) (p : Label) (i : Fin d) : List Bool :=
  ((turns p).filter fun q => ax q.1 = i).map Prod.snd

/-- The integer whose binary digits, most significant first, are the bits of the list. -/
def ofBitsMSB (l : List Bool) : ℕ := Nat.ofDigits 2 (l.map bit).reverse

/-- `c_i(u)`: the integer whose binary digits, most significant first, are the bits `b_t` with `ι_t = i`. -/
def coord (ax : ℕ → Fin d) (p : Label) (i : Fin d) : ℕ := ofBitsMSB (axisBits ax p i)

/-- The inverse of `u ↦ c(u)` at depth `j`: the deepest turn `b_j` is the least significant digit of `c_{ι_j}`, and the
label of depth `j - 1` above it is that of the coordinates with this digit removed. So the digits of `c_1, ..., c_d` are
interleaved along `ι_1, ..., ι_j`, most significant first on each axis (`coord_interleave`, `length_axisBits`). -/
def interleave (ax : ℕ → Fin d) : ℕ → (Fin d → ℕ) → Label
  | 0, _ => []
  | j + 1, c => (c (ax j) % 2 == 1) :: interleave ax j (Function.update c (ax j) (c (ax j) / 2))

/-! ### Prop-NeighbourLabels (i): the widths and the boxes of the grid -/

/-- `h_{j,i} = w_i 2^{-n_i(j)}`: the width along axis `i` of the cells of depth `j` (the v4.32 module's section Shift,
the definition only). -/
noncomputable def cellWidth (ax : ℕ → Fin d) (w : Fin d → ℝ) (j : ℕ) (i : Fin d) : ℝ := w i / 2 ^ nCuts ax j i

/-- **The box of Prop-NeighbourLabels (i) at the grid point `c`**, on the root box with lower corner `xlo` and widths
`w`: on each axis `i` the interval `[xlo_i + c_i h_{j,i}, xlo_i + (c_i + 1) h_{j,i})`, closed at its upper end exactly
when that end is the upper end `xlo_i + w_i` of the closed root box (the book's convention, sec-rp; the same test as
Locate's `bookCell`). -/
def gridCell (xlo w : Fin d → ℝ) (ax : ℕ → Fin d) (j : ℕ) (c : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, xlo i + (c i : ℝ) * cellWidth ax w j i ≤ x i ∧
    x i ≤ xlo i + ((c i : ℝ) + 1) * cellWidth ax w j i ∧
    (xlo i + ((c i : ℝ) + 1) * cellWidth ax w j i ≠ xlo i + w i →
      x i < xlo i + ((c i : ℝ) + 1) * cellWidth ax w j i)}

end ProveDog.RegularPaving.NeighbourLabels
