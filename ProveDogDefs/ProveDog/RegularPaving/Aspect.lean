/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Logic.Function.Basic

/-!
# Lem-Aspect, the regular scheme on a general root box: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.Aspect. Of the three layers (definitions, statements, proofs), this is
the `ProveDogDefs` layer: the definitions, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.RegularPaving.Aspect`) and the proof layer (`ProveDog.ProveDog.RegularPaving.Aspect`).
Split from the module `ProveDog.ProveDog.RegularPaving.Aspect` of the v4.32 development (namespace unchanged,
`ProveDog.RegularPaving.Aspect`): the definitions are moved here verbatim, in source order, with the source's
`noncomputable` marks.

The widths of a box and its first widest coordinate (`widest`, `narrowest`, `aspect`, `firstWidest`, `bisect`), and
the regular scheme on the root box with lower corner `xlo` and widths `w0` (`widths`, `splitAxis`, `box`, `cell`,
`closedBox`, `diamK`, `above`).

It holds two theorems: the bodies of `widest`, `narrowest` and `firstWidest` use the
theorems `univ_nonempty_fin` (the index finset of `Fin d` is nonempty) and `exists_widest` (some coordinate
attains the largest width), so each sits here with its proof, just before the first definition that needs it, and
not in the Statements layer.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.Aspect

variable {d : ℕ} [NeZero d]

/-! ### Widths: widest, narrowest, aspect ratio, first widest coordinate -/

/-- The index finset of `Fin d` is nonempty (`d ≥ 1`): alias of Mathlib's Finset.univ_nonempty. -/
theorem univ_nonempty_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
  @Finset.univ_nonempty (Fin d) _ ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩

/-- The widest width `max_j v_j`. -/
noncomputable def widest (v : Fin d → ℝ) : ℝ := Finset.univ.sup' univ_nonempty_fin v

/-- The narrowest width `min_j v_j`. -/
noncomputable def narrowest (v : Fin d → ℝ) : ℝ := Finset.univ.inf' univ_nonempty_fin v

/-- The aspect ratio of a box of widths `v`: its widest width over its narrowest (Lem-Aspect). -/
noncomputable def aspect (v : Fin d → ℝ) : ℝ := widest v / narrowest v

/-- Some coordinate attains the largest width: Mathlib's Finite.exists_max on `Fin d`. -/
theorem exists_widest (v : Fin d → ℝ) : ∃ i, ∀ j, v j ≤ v i := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  exact Finite.exists_max v

/-- The first widest coordinate `ι = min argmax_j v_j` (Dfn-RP): the LEAST index attaining the largest width (Mathlib's
`Fin.find`), so ties go to the first. -/
noncomputable def firstWidest (v : Fin d → ℝ) : Fin d :=
  Fin.find (fun i => ∀ j, v j ≤ v i) (exists_widest v)

/-- Regular bisection of a box of widths `v`: both children have the widths `v` with the first widest one halved. -/
noncomputable def bisect (v : Fin d → ℝ) : Fin d → ℝ :=
  Function.update v (firstWidest v) (v (firstWidest v) / 2)

/-! ### The regular scheme on the root box -/

/-- `w_k`: the widths of the boxes of depth `k`, from the root widths alone; `w_{k+1}` halves the first widest width of
`w_k` (Lem-Aspect (ii): the split axes are computed by halving one width per depth). -/
noncomputable def widths (w0 : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w0
  | k + 1 => bisect (widths w0 k)

/-- `ι_k`, the split axis of depth `k`: the first widest coordinate of `w_k`. -/
noncomputable def splitAxis (w0 : Fin d → ℝ) (k : ℕ) : Fin d := firstWidest (widths w0 k)

/-- The lower corner and the widths of the box of the reversed path `q` in the regular scheme on the root box with
lower corner `xlo` and widths `w0`: a box is cut at the midpoint of its own first widest coordinate, the left child
(`false`) keeping the lower half (Dfn-RP). -/
noncomputable def box (xlo w0 : Fin d → ℝ) : List Bool → (Fin d → ℝ) × (Fin d → ℝ)
  | [] => (xlo, w0)
  | b :: q =>
      (Function.update (box xlo w0 q).1 (firstWidest (box xlo w0 q).2)
          (if b then (box xlo w0 q).1 (firstWidest (box xlo w0 q).2) +
              (box xlo w0 q).2 (firstWidest (box xlo w0 q).2) / 2
            else (box xlo w0 q).1 (firstWidest (box xlo w0 q).2)),
        bisect (box xlo w0 q).2)

/-- The cell of `q`: the half-open box `∏_i [lo_i, lo_i + w_i)`. -/
def cell (xlo w0 : Fin d → ℝ) (q : List Bool) : Set (Fin d → ℝ) :=
  {x | ∀ i, (box xlo w0 q).1 i ≤ x i ∧ x i < (box xlo w0 q).1 i + (box xlo w0 q).2 i}

/-- The closure of the cell of `q`: the closed box `∏_i [lo_i, lo_i + w_i]`. -/
def closedBox (xlo w0 : Fin d → ℝ) (q : List Bool) : Set (Fin d → ℝ) :=
  {x | ∀ i, (box xlo w0 q).1 i ≤ x i ∧ x i ≤ (box xlo w0 q).1 i + (box xlo w0 q).2 i}

/-- `diam_k = √d · a · (2^{-k} vol(x_ρ))^{1/d}`, with `a = max(2, a_ρ)` and `vol(x_ρ) = ∏_i w_i` (Lem-Aspect (iii)). -/
noncomputable def diamK (w0 : Fin d → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt d * max 2 (aspect w0) * ((1 / 2 : ℝ) ^ k * ∏ i, w0 i) ^ (1 / (d : ℝ))

/-- The coordinates whose width exceeds `T / 2` (the count in the proof of (iv)). -/
noncomputable def above (T : ℝ) (v : Fin d → ℝ) : Finset (Fin d) := Finset.univ.filter fun i => T / 2 < v i

end ProveDog.RegularPaving.Aspect
