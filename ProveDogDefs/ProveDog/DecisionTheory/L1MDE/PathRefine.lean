/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Lem-PathRefine, Thm-DSSC (iii)-(iv) and Prop-OpCost (vii) on Scan: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine (beside DSSC and Scan; the three layers: definitions,
statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements
layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PathRefine`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.PathRefine` (namespace `ProveDog.L1MDE.PathRefine`). The
definitions are moved here verbatim, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.PathRefine`:
the model (`Holds`, `OnLeaves`, the structures `PtPaving` and `States`, `cellVol`, `histVal`, `Hist`, `InRows`,
`inRow`, `rowW`, `rowsInt`, `kappa`), Thm-DSSC (iv)'s `Neighbour`, and Prop-OpCost (vii)'s counts on Scan (`moves`,
`truncs`, `truncTotal`, `cmps`). No definition body uses a theorem of the module; each keeps the source's
`noncomputable` mark, and `truncs` and `cmps` decide Scan's `InLeafAt` classically, as in the source. The labels and
`AncOrSelf` (with its `Decidable` instance, used by `histVal`, `inRow` and `kappa`) are Labels', `AncClosed` and
`leavesOf` ThresholdPaving's, from their Defs layers, in the namespaces opened below in place of the v4.32
development's `L1MDE.Labels` and `L1MDE.ThresholdPaving`; Scan's `advance` and `InLeafAt` (Scan's Defs layer) are
written `Scan.advance` and `Scan.InLeafAt`, as in the source, and resolve through the sibling namespace
`ProveDog.DecisionTheory.L1MDE.Scan`. No definition uses SparseUnion, DSSC, Union or Canonical, so this layer neither
imports nor opens them. Mathlib: `ℝ` (`Mathlib.Basic.Real.Basic`, for the source's deprecated
`Mathlib.Data.Real.Basic`), `Finset.filter`, `Finset.card`, `Finset.range` and the `∑` notation.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.PathRefine

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

variable {ι : Type*}

/-! ### The model -/

/-- The cell of `u` holds a point of the sample: a point label lies at or below `u`. -/
def Holds (pts : Finset Label) (u : Label) : Prop := ∃ x ∈ pts, AncOrSelf u x

/-- No leaf of the paving `S` strictly contains the cell `c` (then `c` is a node of `S`, a union of its leaves). -/
def OnLeaves (S : Finset Label) (c : Label) : Prop := ∀ l ∈ leavesOf S, AncOrSelf l c → l = c

/-- The paving `s` and its sample: `S` ancestor-closed, the points below its leaves, every internal node holding one. -/
structure PtPaving (S pts : Finset Label) : Prop where
  anc : AncClosed (· ∈ S)
  out : ∀ x ∈ pts, x ∉ S
  holds : ∀ u ∈ S, Holds pts u

/-- States `T i` that `s` refines, and `N` the union of their stored leaves (the leaves holding points). -/
structure States (S pts N : Finset Label) (T : ι → Finset Label) : Prop where
  anc : ∀ i, AncClosed (· ∈ T i)
  sub : ∀ i, T i ⊆ S
  supp : ∀ n, n ∈ N ↔ ∃ i, n ∈ leavesOf (T i) ∧ Holds pts n

/-- The volume of the cell of `u` when the root box has volume `V`: every split halves a cell. -/
noncomputable def cellVol (V : ℝ) (u : Label) : ℝ := V / 2 ^ u.length

/-- The histogram value of a leaf `l`: its count of points over `n'` times its volume (`n' = |pts|`). -/
noncomputable def histVal (pts : Finset Label) (V : ℝ) (l : Label) : ℝ :=
  ((pts.filter fun x => AncOrSelf l x).card : ℝ) / ((pts.card : ℝ) * cellVol V l)

/-- `f i` is the histogram of the state `T i`: `histVal l` at every node at or below a leaf `l` of `T i`. -/
def Hist (pts : Finset Label) (V : ℝ) (T : ι → Finset Label) (f : ι → Label → ℝ) : Prop :=
  ∀ i, ∀ l ∈ leavesOf (T i), ∀ u, AncOrSelf l u → f i u = histVal pts V l

/-- `x` lies in a row of `F` whose `θ` entry exceeds its `ϑ` entry: `A_{θ,ϑ}` as the scan reads it from the rows. -/
def InRows (F : List (Label × (ι → ℝ))) (θ ϑ : ι) (x : Label) : Prop := ∃ p ∈ F, AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ

/-- `1` when `x` lies in the row `p` and `p`'s `θ` entry exceeds its `ϑ` entry, else `0`. -/
noncomputable def inRow (θ ϑ : ι) (x : Label) (p : Label × (ι → ℝ)) : ℕ :=
  if AncOrSelf p.1 x ∧ p.2 ϑ < p.2 θ then 1 else 0

/-- The term `vol(c) f_τ(c)` a row adds to `∫_{A_{θ,ϑ}} f_τ` when its `θ` entry exceeds its `ϑ` entry. -/
noncomputable def rowW (V : ℝ) (θ ϑ τ : ι) (p : Label × (ι → ℝ)) : ℝ :=
  if p.2 ϑ < p.2 θ then cellVol V p.1 * p.2 τ else 0

/-- `∫_{A_{θ,ϑ}} f_τ` computed from the rows (Thm-DSSC (ii)'s sum over the cells). -/
noncomputable def rowsInt (V : ℝ) (θ ϑ τ : ι) (F : List (Label × (ι → ℝ))) : ℝ := (F.map (rowW V θ ϑ τ)).sum

/-- `κ*(l)`: the validation points in the cell `l`, the pushforward of the records to `l`. -/
def kappa (recs : List (Label × ℕ)) (l : Label) : ℕ := (recs.map fun r => if AncOrSelf l r.1 then r.2 else 0).sum

/-! ### Thm-DSSC (iv) -/

/-- `a` is a stored leaf of `s` next to `x` in the left-right order, on its left or on its right. -/
def Neighbour (S pts : Finset Label) (x a : Label) : Prop :=
  a ∈ leavesOf S ∧ Holds pts a ∧
    ((IsStrictLeftOf a x ∧ ∀ b ∈ leavesOf S, Holds pts b → ¬ (IsStrictLeftOf a b ∧ IsStrictLeftOf b x)) ∨
      (IsStrictLeftOf x a ∧ ∀ b ∈ leavesOf S, Holds pts b → ¬ (IsStrictLeftOf x b ∧ IsStrictLeftOf b a)))

/-! ### Prop-OpCost (vii): the scan's pointer and per-record work -/

/-- The pointer moves of the scan over a partition's records from pointer `p` (each pass of the loop at line 332 moves
it by one leaf). -/
noncomputable def moves (cs : List Label) : ℕ → List Label → ℕ
  | _, [] => 0
  | p, v :: vs => (Scan.advance cs v p - p) + moves cs (Scan.advance cs v p) vs

/-- The truncations the scan spends on a record whose loop starts at pointer `p`: one per test of the loop at line 332
made with the pointer inside the list (the `&&` short-circuits at its end), so one per pointer move and one when it
stops inside; one for the test at line 342 when the pointer is inside; one at line 366 when the record lies in no
row. -/
noncomputable def truncs (cs : List Label) (v : Label) (p : ℕ) : ℕ := by
  classical
  exact (Scan.advance cs v p - p) + (if Scan.advance cs v p < cs.length then 2 else 0) +
    (if Scan.InLeafAt cs v (Scan.advance cs v p) then 0 else 1)

/-- The truncations over a partition's records, the pointer carried from record to record. -/
noncomputable def truncTotal (cs : List Label) : ℕ → List Label → ℕ
  | _, [] => 0
  | p, v :: vs => truncs cs v p + truncTotal cs (Scan.advance cs v p) vs

/-- The density comparisons for a record at pointer `p` with `k` candidates: the double loop at lines 357--365 runs over
`i < j < k` (for each `i`, `k - (i + 1)` values of `j`), and only when the record lies in the row at the pointer. -/
noncomputable def cmps (k : ℕ) (cs : List Label) (v : Label) (p : ℕ) : ℕ := by
  classical
  exact if Scan.InLeafAt cs v p then ∑ i ∈ Finset.range k, (k - (i + 1)) else 0

end ProveDog.DecisionTheory.L1MDE.PathRefine
