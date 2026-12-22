/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Scan, the scan of `scheffeSetsValidationCount`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Scan (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers (its own, DSSC's and Labels') and Mathlib, never a proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's, so that
each statement elaborates with the same instances on both sides. The source's `noncomputable section` with
`open Classical` is kept as a plain `section` (a Statements module carries no modifier: the statements gate), so
`open Classical` stays scoped as in the source: the statement of `yCount_cons` decides `InSet` classically, as `yCount`
does.

Split from ProveDog's v4.32 development module `L1MDE.Scan`, after the proofs. The names move from `L1MDE.Scan` to
`ProveDog.DecisionTheory.L1MDE.Scan`, and the namespaces opened from `L1MDE.Labels` and `L1MDE.DSSC` to
`ProveDog.RegularPaving.Labels` and `ProveDog.DecisionTheory.L1MDE.DSSC`; the statements are otherwise unchanged. The
source's `ancOrSelf_of_truncate_eq` is not here: it duplicated the one moved into Labels from the v4.32 development's
`L1MDE.MergeWalk` (`ProveDog.RegularPaving.Labels.ancOrSelf_of_truncate_eq`, the same statement up to binder names), so
it is dropped, and the proofs use Labels' one.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Scan

open ProveDog.RegularPaving.Labels ProveDog.DecisionTheory.L1MDE.DSSC

section

open Classical

variable {ι : Type*}

/-- If `c` is an ancestor-or-self of `v`, then `c` is not strictly left of `v`. -/
theorem not_strictLeft_of_ancOrSelf {c v : Label} (h : AncOrSelf c v) : ¬ IsStrictLeftOf c v := by
  sorry

/-- `v` truncated to the depth of `c` is strictly left of `c` exactly when `v` is strictly left of `c`. -/
theorem strictLeft_trunc_iff (v c : Label) : IsStrictLeftOf (truncate c.length v) c ↔ IsStrictLeftOf v c := by
  sorry

/-- Under (R) for the pair, the loop's test holds exactly when `c` is not strictly left of `v`. -/
theorem scanTest_iff {v c : Label} (hR : ¬ IsAncestorOf v c) : ScanTest v c ↔ ¬ IsStrictLeftOf c v := by
  sorry

/-- If `cs.Pairwise IsStrictLeftOf`, the longest prefix of `cs` whose members are strictly left of `v` has length
`before cs v`. -/
theorem takeWhile_length_eq_before (v : Label) (cs : List Label) (h : cs.Pairwise IsStrictLeftOf) :
    (cs.takeWhile fun c => decide (IsStrictLeftOf c v)).length = before cs v := by
  sorry

/-- If `p ≤ (l.takeWhile q).length`, then `(l.drop p).takeWhile q` is `(l.takeWhile q).drop p`. -/
theorem takeWhile_drop {α : Type*} (q : α → Bool) :
    ∀ (l : List α) (p : ℕ), p ≤ (l.takeWhile q).length → (l.drop p).takeWhile q = (l.takeWhile q).drop p := by
  sorry

/-- If `f` and `g` agree on every member of `l`, then `l.takeWhile f = l.takeWhile g`. -/
theorem takeWhile_congr' {α : Type*} {f g : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.takeWhile f = l.takeWhile g := by
  sorry

/-- Under (R) for `v`, from any pointer at or below `before cs v`, the loop stops at `before cs v`. -/
theorem advance_eq {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {v : Label}
    (hR : ∀ c ∈ cs, ¬ IsAncestorOf v c) {p : ℕ} (hp : p ≤ before cs v) :
    advance cs v p = before cs v := by
  sorry

/-- If `v = w` or `v` is strictly left of `w`, then `before cs v ≤ before cs w`. -/
theorem before_mono {cs : List Label} {v w : Label} (h : v = w ∨ IsStrictLeftOf v w) :
    before cs v ≤ before cs w := by
  sorry

/-- **Lem-Scan, the pointer.** Under (S) and (R), the pointer after each record `v` is `|{l : c_l ≺ v}|`. -/
theorem lem_scan_ptrs {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) :
    ∀ (vs : List Label) (p : ℕ), Sorted vs → (∀ v ∈ vs, ∀ c ∈ cs, ¬ IsAncestorOf v c) →
      (∀ v ∈ vs, p ≤ before cs v) → ptrs cs p vs = vs.map (before cs) := by
  sorry

theorem lem_scan_ptrs_zero {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {vs : List Label}
    (hS : Sorted vs) (hR : ∀ v ∈ vs, ∀ c ∈ cs, ¬ IsAncestorOf v c) : ptrs cs 0 vs = vs.map (before cs) := by
  sorry

/-- The pointer stays within the leaves: it moves at most `M` times. -/
theorem before_le_length (cs : List Label) (v : Label) : before cs v ≤ cs.length := by
  sorry

/-- If `v` lies in a leaf `c`, the pointer `before cs v` is the position of `c`. -/
theorem scan_finds_leaf {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) {v c : Label} (hc : c ∈ cs)
    (hcv : AncOrSelf c v) : ∃ h : before cs v < cs.length, cs[before cs v]'h = c := by
  sorry

/-- **Lem-Scan, the membership test.** At the pointer `before cs v`, the test at line 342 holds exactly when `v` lies in
some leaf. -/
theorem inLeafAt_iff {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (v : Label) :
    InLeafAt cs v (before cs v) ↔ ∃ c ∈ cs, AncOrSelf c v := by
  sorry

/-- **Lem-Scan, the matrix entry.** At the pointer `before cs v`, the code adds the record to the entry `(θ, ϑ)` exactly
when `v` lies in the Yatracos set `A_{θ,ϑ}` (`InSet` of ProveDog.DecisionTheory.L1MDE.DSSC). -/
theorem codeAdds_iff_inSet {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ) (θ ϑ : ι)
    (v : Label) : AddsAt cs f θ ϑ v (before cs v) ↔ InSet cs f θ ϑ v := by
  sorry

/-- `yCount` of `r :: rs` is `r.2` when `InSet leaves f θ ϑ r.1` holds and `0` otherwise, plus `yCount` of `rs`. -/
theorem yCount_cons (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (r : Label × ℕ) (rs : List (Label × ℕ)) :
    yCount leaves f θ ϑ (r :: rs) = (if InSet leaves f θ ϑ r.1 then r.2 else 0) + yCount leaves f θ ϑ rs := by
  sorry

/-- If `cs` is strictly left-right sorted, the record labels satisfy (S), no record label is a strict ancestor of a
member of `cs` (R), and `p ≤ before cs r.1` for every record `r`, then `scanCount cs f θ ϑ p rs = yCount cs f θ ϑ rs`.
-/
theorem scanCount_eq_yCount_from {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ)
    (θ ϑ : ι) : ∀ (rs : List (Label × ℕ)) (p : ℕ), Sorted (rs.map (·.1)) →
      (∀ r ∈ rs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) → (∀ r ∈ rs, p ≤ before cs r.1) →
      scanCount cs f θ ϑ p rs = yCount cs f θ ϑ rs := by
  sorry

/-- **Lem-Scan with Thm-DSSC (i).** Under (S) and (R), the entry `(θ, ϑ)` of the count matrix that
`scheffeSetsValidationCount` builds over a partition's records is `yCount` of those records: the count of
ProveDog.DecisionTheory.L1MDE.DSSC, which adds over partitions (`yCount_flatten`) and does not depend on their order
(`yCount_perm`). -/
theorem scanCount_eq_yCount {cs : List Label} (hcs : cs.Pairwise IsStrictLeftOf) (f : ι → Label → ℝ) (θ ϑ : ι)
    {rs : List (Label × ℕ)} (hS : Sorted (rs.map (·.1))) (hR : ∀ r ∈ rs, ∀ c ∈ cs, ¬ IsAncestorOf r.1 c) :
    scanCount cs f θ ϑ 0 rs = yCount cs f θ ϑ rs := by
  sorry

end

end ProveDog.DecisionTheory.L1MDE.Scan
