/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GDepthFinite
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Cor-CoarsenEvery, the threshold merge with the depth counted from a unit scale: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery (every declaration is ours; three layers: definitions,
statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery`). It holds no theorem. Its ledger row is
`L1MDE.CorCoarsenEvery` (provedog/decision-universe.json); the home is in L1MDE because `π*_n` is MergeNoG's.

New in the release: these are NEW statements' definitions, not split from the v4.32 development. The root box `B_n` is
the box with lower corner `xlo n ω` and widths `w n ω`, and its regular scheme (Dfn-RP: each cell cut at the midpoint of
its first widest side) is Aspect's (`ProveDog.RegularPaving.Aspect`: `widths`, `box`, `cell`), the regular scheme on a
general root box in absolute coordinates; the sample's labels and its depth-`D` count table are Locate's `locate` and
GDepthFinite's `cmap`, on which Lem-Threshold (i) is already stated for any root box holding the sample. (ARP's
`defaultRule` is the same scheme in root-relative coordinates; Aspect's is used because Locate and GDepthFinite build on
it.) The definitions, in order, with the clause of Cor-CoarsenEvery each renders:
- `unitDepth u w`: `L`, the least depth at which every width of the cells of the regular scheme on a root box of widths
  `w` is at most the unit `u` (the book's `L_n` is `unitDepth 1 (w n ω)`; "any length fixed before the data are seen
  may serve as the unit"). All cells of one depth have the widths `widths w k` (Lem-Aspect (ii)), so the condition is
  stated on `widths`. It is the infimum `sInf` of the depths that qualify, with no proof term in the body: the set is
  nonempty when `0 < u` (a statement for the proof layer), so the infimum is its least element;
- `leafCells xlo w I`: the cells of the leaves of the tree with internal nodes `I` in the scheme on the root box
  `xlo, w`, indexed by `Fin` (as CorCoarsen's `leafLab`, through `Finset.equivFin`), the family on which the histogram
  `f_{n,s}` is taken;
- `cutDepth w u D' n ω`: `D_n = L_n + D'_n`;
- `thrEvery`: the internal nodes of `s*_n`, the threshold paving of the first `n` points on `B_n` cut off at depth `D_n`
  with count limit `cap_n` (Dfn-Threshold's `S_{#,D}`: ThresholdPaving's `internalSet`, as CorCoarsen's `thr`, on
  `B_n` instead of the fixed cube);
- `thrStarEvery`: the internal nodes of `π*_n = π*_{D_n}`, the paving the merge returns when it keeps each over-full
  depth-`D_n` cell as an atom (Lem-MergeNoG (iii)'s `I*`: MergeNoG's `starSet`, as CorMergeNoG's `thrStar`, on `B_n`).

`unitDepth` uses the noncomputable `sInf` on `ℕ` (`Mathlib.Order.Lattice.Nat`); `leafCells` uses `Finset.equivFin`
(`Mathlib.Data.Fintype.EquivFin`); the count tables list the first `n` points with `List.finRange`
(`Mathlib.Data.List.FinRange`), as CorCoarsen's `cmap` does; `firstN` asks a measurable space on `Fin d → ℝ`
(`Mathlib.MeasureTheory.MeasurableSpace.Constructions`, `...BorelSpace.Real`). Each is `noncomputable` because its body
is (Aspect's widths and cells, `sInf`, `Finset.equivFin`, `internalSet`, `starSet`). No body uses a theorem.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery

open ProveDog.RegularPaving ProveDog.RegularPaving.ThresholdPaving ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {d : ℕ} [NeZero d]

/-! ### The depth counted from a unit scale -/

/-- **`L`, the unit depth** (Cor-CoarsenEvery: "the least depth at which every width of the cells of the regular
scheme on `B_n` is at most `1`"): the least `k` with every width of `widths w k`, the widths of the depth-`k` cells of
the regular scheme on a root box of widths `w` (Lem-Aspect (ii)), at most the unit `u`. The book's `L_n` is
`unitDepth 1 (w n ω)`; any `u > 0` fixed before the data are seen may serve as the unit. -/
noncomputable def unitDepth (u : ℝ) (w : Fin d → ℝ) : ℕ := sInf {k : ℕ | ∀ j, Aspect.widths w k j ≤ u}

/-- **The cells of the leaves** of the tree whose internal nodes are `I` (ThresholdPaving's `leavesOf`), in the regular
scheme on the root box with lower corner `xlo` and widths `w` (Aspect's `cell`), indexed by `Fin` through
`Finset.equivFin`: the partition of the root box on which the histogram `f_{n,s}` of a paving `s` is taken. -/
noncomputable def leafCells (xlo w : Fin d → ℝ) (I : Finset (List Bool)) :
    Fin (leavesOf I).card → Set (Fin d → ℝ) :=
  fun k => Aspect.cell xlo w ((leavesOf I).equivFin.symm k).1

/-- **`D_n = L_n + D'_n`** (Cor-CoarsenEvery): the cut-off depth at `n` on the outcome `ω`, `L_n` the unit depth of
the root box `B_n` of widths `w n ω` and `D'_n` fixed in advance. -/
noncomputable def cutDepth {Ω : Type*} (w : ℕ → Ω → Fin d → ℝ) (u : ℝ) (D' : ℕ → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  unitDepth u (w n ω) + D' n

/-! ### The two pavings of the sample on `B_n` -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The internal nodes of `s*_n`** (Cor-CoarsenEvery): the nodes of the regular scheme on `B_n` (lower corner
`xlo n ω`, widths `w n ω`) shallower than `D_n` that hold more than `cap_n` of the first `n` points, the threshold paving
of the sample on `B_n` cut off at depth `D_n` with count limit `cap_n` (Dfn-Threshold's `S_{#,D_n}`; Cor-Coarsen's `thr`
on `B_n`). -/
noncomputable def thrEvery (xlo w : ℕ → Ω → Fin d → ℝ) (u : ℝ) (D' cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ)
    (n : ℕ) (ω : Ω) : Finset (List Bool) :=
  internalSet (cap n)
    (GDepthFinite.cmap (xlo n ω) (w n ω) ((List.finRange n).map (firstN ξ n ω)) (cutDepth w u D' n ω))
    (cutDepth w u D' n ω)

/-- **The internal nodes of `π*_n = π*_{D_n}`** (Cor-CoarsenEvery; Lem-MergeNoG (iii)): `I*` for the first `n` points
on `B_n`, the nodes shallower than `D_n` that hold more than `cap_n` points not all in one depth-`D_n` cell, so that
the merge keeps each over-full depth-`D_n` cell as an atom (MergeNoG's `starSet`; CorMergeNoG's `thrStar` on `B_n`). -/
noncomputable def thrStarEvery (xlo w : ℕ → Ω → Fin d → ℝ) (u : ℝ) (D' cap : ℕ → ℕ) (ξ : ℕ → Ω → Fin d → ℝ)
    (n : ℕ) (ω : Ω) : Finset (List Bool) :=
  MergeNoG.starSet (cutDepth w u D' n ω) (cap n)
    (GDepthFinite.cmap (xlo n ω) (w n ω) ((List.finRange n).map (firstN ξ n ω)) (cutDepth w u D' n ω))

end Main

end ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery
