/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic

/-!
# Lem-Scan, the scan of `scheffeSetsValidationCount`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Scan (the three layers: definitions, statements, proofs). This is the
`ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Scan`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.Scan`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Scan`. The definitions are moved here verbatim, in source order,
into the namespace `ProveDog.DecisionTheory.L1MDE.Scan`: `ScanTest` (the loop's test at line 332), `before`
(`|{l : c_l ≺ v}|`), `advance` (the loop at lines 332--334), `ptrs` (the pointers after each record), `Sorted`
(condition (S)), `InLeafAt` (the test at line 342), `AddsAt` (what the code adds at a pointer) and `scanCount` (the
entry of the count matrix that the scan builds). No definition body uses a theorem of the module. As in the source
they sit in a `noncomputable section` under `open Classical`: `advance` decides `ScanTest` and `scanCount` decides
`AddsAt` classically. The labels are Labels' (`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace
`ProveDog.RegularPaving.Labels` is opened in place of the v4.32 development's `L1MDE.Labels`; no definition here uses
DSSC, so this layer neither imports DSSC nor opens its namespace.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Scan

open ProveDog.RegularPaving.Labels

noncomputable section

open Classical

variable {ι : Type*}

/-- The test of the loop at line 332, `isLeftOf(v.truncate(|c|), c)`. -/
def ScanTest (v c : Label) : Prop := truncate c.length v = c ∨ IsStrictLeftOf (truncate c.length v) c

/-- `|{l : c_l ≺ v}|`. -/
def before (cs : List Label) (v : Label) : ℕ := cs.countP fun c => decide (IsStrictLeftOf c v)

/-- The loop at lines 332--334: from pointer `p`, advance past every leaf whose test fails. -/
def advance (cs : List Label) (v : Label) (p : ℕ) : ℕ :=
  p + ((cs.drop p).takeWhile fun c => !decide (ScanTest v c)).length

/-- The pointers after each record of a partition, the scan starting at 0. -/
def ptrs (cs : List Label) : ℕ → List Label → List ℕ
  | _, [] => []
  | p, v :: vs => advance cs v p :: ptrs cs (advance cs v p) vs

/-- (S): the records are in left-right order (repeated labels allowed). -/
def Sorted (vs : List Label) : Prop := vs.Pairwise fun v w => v = w ∨ IsStrictLeftOf v w

/-- The test at line 342 at pointer `p`: the pointer is inside the list and the record's truncation is the leaf
there. -/
def InLeafAt (cs : List Label) (v : Label) (p : ℕ) : Prop :=
  ∃ h : p < cs.length, truncate (cs[p]'h).length v = cs[p]'h

/-- What the code does for a record and the ordered pair `(θ, ϑ)` at its pointer `p` (lines 342, 357--365): the record
lies in the leaf at `p` and `f_θ` exceeds `f_ϑ` there. -/
def AddsAt (cs : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (v : Label) (p : ℕ) : Prop :=
  ∃ h : p < cs.length, truncate (cs[p]'h).length v = cs[p]'h ∧ f ϑ (cs[p]'h) < f θ (cs[p]'h)

/-- The entry `(θ, ϑ)` of the count matrix that the scan builds over a partition's records, from pointer `p`. -/
def scanCount (cs : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) : ℕ → List (Label × ℕ) → ℕ
  | _, [] => 0
  | p, r :: rs => (if AddsAt cs f θ ϑ r.1 (advance cs r.1 p) then r.2 else 0) +
      scanCount cs f θ ϑ (advance cs r.1 p) rs

end

end ProveDog.DecisionTheory.L1MDE.Scan
