/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Lem-Threshold for points of `R^d`, and the finiteness of `D^G`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite. This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GDepthFinite`)
and the proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite`). It holds no theorem.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite` (already at its home; the
namespace `ProveDog.DecisionTheory.L1MDE.GDepthFinite` is unchanged): the definitions are moved here verbatim, in
source order, with the source's `noncomputable` marks: `cmap` (the count map of the points at depth `M`: each point
counted at its depth-`M` label), `nodeCount` (`#(u)`, the count at `u` of the count map at `u`'s own depth) and
`IsGDepth` (`D` is the (G)-depth `D^G`: (G) holds at `D` and at no smaller depth). No body uses a theorem. The bodies
use Locate's `locate`, CountMap's `CountMap` and `countOf`, Labels' `Label` and ThresholdPaving's `CondG`, so this
layer imports and opens those Defs layers (`ProveDogDefs.ProveDog.RegularPaving.Locate`, `...CountMap`, `...Labels`,
`...ThresholdPaving`), in place of ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap` and
`L1MDE.ThresholdPaving`; no definition uses Depth's `gDepth` or a GDepthBound name (GDepthBound has no Defs layer), so
this layer neither imports nor opens them.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.GDepthFinite

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.RegularPaving.Locate

variable {d : ℕ} [NeZero d]

/-- The count map of the points `xs` at depth `M`: each point counted at its depth-`M` label. -/
noncomputable def cmap (xlo w0 : Fin d → ℝ) (xs : List (Fin d → ℝ)) (M : ℕ) : CountMap :=
  countOf (xs.map fun x => locate xlo w0 x M)

/-- `#(u)`: the number of the points whose label at `u`'s own depth is `u` (defined at every depth). -/
noncomputable def nodeCount (xlo w0 : Fin d → ℝ) (xs : List (Fin d → ℝ)) (u : Label) : ℕ :=
  cmap xlo w0 xs u.length u

/-- `D` is the (G)-depth `D^G` of the points (Dfn-Threshold): (G) holds at `D`, and at no smaller depth. -/
noncomputable def IsGDepth (xlo w0 : Fin d → ℝ) (xs : List (Fin d → ℝ)) (cap D : ℕ) : Prop :=
  CondG D cap (cmap xlo w0 xs D) ∧ ∀ D' : ℕ, CondG D' cap (cmap xlo w0 xs D') → D ≤ D'

end ProveDog.DecisionTheory.L1MDE.GDepthFinite
