/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ExactTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact, as written (exactness under distribution): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's, for
`optListing`; ThmExact's, for `distCount`, `seqCount`, `records` and `driverCounts`; RangeSafe's, for `cutDepth`;
Pipeline's, for `localEmitted`; Exact's, for `ReachIn`, `SEBStep`, `BackStep` and `BackFrom`; MergeNoGDist's, for
`localWalk`; MergeNoG's, for `outFinset`, `internalOf` and `starSet`; MergeWalk's, for `SafeDepth`, `localCounts`,
`raiseD`, `driverAtoms` and `mergeOutput`; OneDelta's, for `OnPath`; Scan's, for `Sorted`; CertifiedSearch's, for `arc`;
ThresholdPaving's, for `CondG`, `IsLeaf`, `AncClosed`, `internalSet` and `leavesOf`; CountMap's, for `CountMap`,
`AtDepth`, `mass` and `total`; and Labels', for `Label`, `IsStrictLeftOf` and `IsAncestorOf`) and Mathlib, never a proof
module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its Mathlib
imports are the proof module's (which imports no tactic file), so that each statement (`ℝ` with `|·|` and `max`,
`Relation.ReflTransGen`, the iterate `f^[n]`, `Finset.card`, `Finset.Nonempty`, the set-builder `{o | ...}`) elaborates
with the same instances on both sides. The `variable` line and the `open` lines are part of the statements and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem` of the v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.ExactTheorem`). No theorem sits in a Defs layer, so both are here. Their text
is that of the v4.32 development with one change of the same kind as ThmExact's: `thm_exact_book` names
CertifiedSearch's `arc` in full (twice), and that full name is now `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc`
(the same definition, moved with its module). The namespaces opened move from ProveDog's v4.32 development modules
`L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.MergeWalk`, `L1MDE.MergeNoG` and `L1MDE.Exact` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk`, `ProveDog.DecisionTheory.L1MDE.MergeNoG` and
`ProveDog.DecisionTheory.L1MDE.Exact`. The selective `open`s name only definitions: Pipeline's `localEmitted`,
OneDelta's `OnPath`, Scan's `Sorted`, ThmExact's `distCount`, `seqCount`, `records` and `driverCounts`, RangeSafe's
`cutDepth` and MergeNoGDist's `localWalk`, at their new namespaces. The theorems the source also opened (Pipeline's
`mbar_bound`, Backtrack's `lem_backtrack`, ThmExact's `distCount_eq_seqCount`, `thm_exact_regroup`,
`thm_exact_one_partition`, `thm_exact_records_mbar` and `thm_exact_certified`, RangeSafe's `safe_cutDepth` and
`cutDepth_le_of_atDepth`, MergeNoGDist's `lem_mergeNoG_iv_walks`, MergeNoGLemma's `exists_sorted_listing`) live in proof
modules, which this layer never imports, and no statement names them; Backtrack and MergeNoGLemma have no Defs layer, so
they are neither imported nor opened here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ExactTheorem

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG ProveDog.DecisionTheory.L1MDE.Exact
open ProveDog.DecisionTheory.L1MDE.Pipeline (localEmitted)
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath)
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted)
open ProveDog.DecisionTheory.L1MDE.ThmExact (distCount seqCount records driverCounts)
open ProveDog.DecisionTheory.L1MDE.RangeSafe (cutDepth)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)

variable {D cap : ℕ} {c : CountMap}

/-- **The driver's listing under (G)** (Thm-Exact (i), the merge half; (X3): "the driver runs `W(0)` on the sorted union
of the partitions' outputs"). With partition `p`'s stored labels listed in left-right order (`xs p`), the `Option`
listing `optListing xs` meets Pipeline's hypotheses `hnone`, `hsome`; Pipeline's local walks over it are MergeNoGDist's
`localWalk` over `xs` (the same walk `walkD ... none`, nothing for an empty partition); so, with at least one stored
label, the collected outputs admit a strictly left-right listing (MergeNoGLemma's `exists_sorted_listing`): the listing
hypothesis of ThmExact's `thm_exact_records_mbar`. -/
theorem listing_G (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p) :
    (∀ p, optListing xs p = none → ∀ l, l ∉ (localCounts part p c).support) ∧
    (∀ p x0 rest, optListing xs p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) ∧
    localEmitted δ cap part c (optListing xs) =
      (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) ∧
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c (optListing xs))) := by
  sorry

/-- **Thm-Exact, as written** (exactness under distribution). Fix the training sample (`c` at depth `D`), `cap`, the
validation records and the rounds. Let `δ ≤ D` be safe for `part` (range partitioning's `δ = 1 + max_i |c_i|` is safe
and at most `D`), let each partition list its stored labels in left-right order (any number of partitions, any
grouping), carry its local counts on its records, and let the validation records of each round be spread over any
partitions with (C), (E), (S), (R). Then (X3)'s sort exists, and:
(iii) every round and every pair has the same validation count, for every grouping;
under (G), for every left-right listing of the collected outputs,
(i) the merged histogram is `s*` with its stored leaves and their counts, and the terminal state of every run of
SEBTreeMC with leaf cap `mbar > D floor(n'/(cap+1))`, for example `1 + ceil(D n'/cap)` when `cap ≥ 1`;
(ii) every function of the merged histogram (the path `P`, every arc length along it) is the sequential one;
(iii) every function of the histogram and the counts (the scored states, the scores bit for bit, the estimate, the
report) is the sequential one;
(iv) every statement about the sequential estimate holds for the distributed one, Thm-Certified written out, and
Lem-Backtrack places every scored state on an SEBTreeMC path that ends at `s*`;
without (G), for every left-right listing, (i) the merged histogram is `π*_D` (`s*` under (G)), and (ii)-(iv) hold for
every function of it and the counts. -/
theorem thm_exact_book {R ι β : Type*} (hc : AtDepth D c)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
      cnt (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) = mass (localCounts part p c) e)
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    -- the hypothesis on `δ`: range partitioning's `δ = 1 + max_i |c_i|` is safe and at most `D` (Cor-Safe (b))
    (∀ (part' : Label → ℕ) (ls : List Label), ls.Pairwise IsStrictLeftOf → (∀ l, l ∈ c.support ↔ l ∈ ls) →
      SafeDepth part' (cutDepth part' ls) c ∧ cutDepth part' ls ≤ D) ∧
    -- (X3): the driver's left-right sort of the collected outputs exists
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
    -- (iii) the validation counts: every round, every pair, every grouping
    distCount cells f parts = seqCount cells f recs ∧
    (∀ parts₂ : R → List (List (Label × ℕ)), (∀ Θ, (parts₂ Θ).flatten.Perm recs) →
      (∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1))) →
      ∀ searchC : (R → ι → ι → ℕ) → β, searchC (distCount cells f parts) = searchC (distCount cells f parts₂)) ∧
    (Sorted (recs.map (·.1)) → ∀ searchC : (R → ι → ι → ℕ) → β,
      searchC (distCount cells f parts) = searchC (distCount cells f fun _ => [recs])) ∧
    -- under (G)
    (CondG D cap c →
      -- (i) the leaf cap `1 + ceil(D n' / cap)`
      (1 ≤ cap → D * (total c / (cap + 1)) < 1 + (D * total c + cap - 1) / cap) ∧
      -- (iv) Lem-Backtrack, every leaf cap
      (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
        (∀ S : Finset Label, BackFrom (internalSet cap c D) c S →
            (AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
              ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v) ∧
            ReachIn D cap mbar c S.card S ∧
            Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D)) ∧
          (¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S') ∧
          (∀ next : Finset Label → Finset Label,
            (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) → next ∅ = ∅ →
              (∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D))) ∧
              ∀ start : ℕ → Finset Label, start 0 = internalSet cap c D →
                (∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) →
                  ∀ r j, OnPath next (internalSet cap c D) (next^[j] (start r)) ∧
                    BackFrom (internalSet cap c D) c (next^[j] (start r)))) ∧
      ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
        (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
        -- (i) `s*`, with its stored leaves and their counts
        mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        -- (i) the terminal state of every run of SEBTreeMC with `mbar > D floor(n'/(cap+1))`
        (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
          (∃ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S ∧ ¬ ∃ S', SEBStep D cap mbar c S S') ∧
          ∀ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S → k ≤ (internalSet cap c D).card ∧
            ((¬ ∃ S', SEBStep D cap mbar c S S') → S = internalSet cap c D ∧
              mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
              records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
                records c {u | u ∈ leavesOf S ∧ 0 < mass c u})) ∧
        -- (ii) the path and its arc lengths: every function of the histogram's records
        (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
          F (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) =
            F (records c {u | IsLeaf cap c u ∧ 0 < mass c u})) ∧
        -- (iii) the scored states, their counts and scores, the estimate and the report
        search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts) =
          search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs) ∧
        -- (iv) every statement about the sequential estimate
        (∀ Q : β → Prop, Q (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts))) ∧
        -- (iv) Thm-Certified, written out
        ∀ (errOf : β → ℝ) (err d score : ℕ → ℝ), (∀ i, |err i - err (i + 1)| ≤ d i) → (∀ t, 0 ≤ err t) →
          ∀ (ξ ε0 Δbar : ℝ), 0 ≤ ξ → 0 ≤ ε0 → ∀ (Lp : ℕ) (U : Finset ℕ), 0 ∈ U → Lp ∈ U →
            (∀ s ∈ U, 2 * (score s - Δbar) ≤ err s) →
            (∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
              ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
                max (ξ * (score s + score s' - 2 * Δbar -
                  ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0) →
            (∀ s ∈ U, errOf (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) ≤
              3 * err s + 4 * Δbar) →
            ∀ t ≤ Lp, errOf (search (records (driverCounts cnt (y0 :: ys))
                (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) (distCount cells f parts)) ≤
              3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar) ∧
    -- without (G)
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      -- (i) `π*_D`, which is `s*` under (G)
      internalOf (outFinset cap c y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D) ∧
      -- (ii) every function of the merged histogram
      (∀ (γ : Type) (F : Finset Label → γ), F (internalOf (outFinset cap c y0 ys)) = F (starSet D cap c)) ∧
      -- (iii) every function of the histogram and the counts; (iv) every statement about the estimate
      ∀ searchN : Finset Label → (R → ι → ι → ℕ) → β,
        searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts) =
            searchN (starSet D cap c) (seqCount cells f recs) ∧
          ∀ Q : β → Prop, Q (searchN (starSet D cap c) (seqCount cells f recs)) →
            Q (searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts))) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ExactTheorem
