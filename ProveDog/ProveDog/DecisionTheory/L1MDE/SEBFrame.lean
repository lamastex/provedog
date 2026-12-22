/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finsupp.Defs

/-!
# Lem-SEBFrame, SEBTreeMC in a frame: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBFrame. Of the three layers (definitions, statements, proofs), this is the proof layer. The module adds no
definition, so it has no Defs layer of its own. Each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBFrame`, which this
module never imports. It imports the Defs layers of Exact, ThresholdPaving, CountMap and Labels; the proof modules of
ThresholdPaving (for its frozen `mass_root`, `mass_eq_apply_of_depth`, `mem_internalSet_iff`, `ancClosed_internalSet`,
`card_internalSet_le`, `exists_leafOf` and `mem_leavesOf`), CountMap (for `mass_children`), Labels (for `enc_bounds`
and `dec_enc`) and Exact (for `ancClosed_insert_leaf`), all cited, never re-proved; and narrow Mathlib (no tactic file:
every tactic used is core's).

A NEW theorem set, proved fresh: there is no v4.32 source. A frame enters through its counts `m` on the frame tree and
the partition hypothesis `hpart` below depth `D` (the Statements layer's reading of Dfn-Frame). Every hypothesis is the
statement's own. The largest-count clause of `hrun` in (ii) is not used: the priority and the ties order the path, never
the terminal state. The proofs:
- `exists_frameSet`: `S_θ` is a filter of the finite set of the labels `dec n`, `n < 2 ^ D`, which holds every label of
  depth `< D` (`enc v < 2 ^ (|v| + 1)` by `enc_bounds`, and `dec (enc v) = v`), as ThresholdPaving's
  `shallow_leaves_mass_le` bounds the shallow labels through `enc`.
- `frameSet_ancClosed` and `frameSet_card_le`, by reduction to the identity frame: the count map `c` that holds `m l` at
  each label `l` of depth `D` and nothing elsewhere is a count map at depth `D`, and `hpart` with CountMap's
  `mass_children` gives `mass c v = m v` at every depth `<= D`, from depth `D` up. So `S_θ` is ThresholdPaving's
  `internalSet cap c D` and `m [] = total c` (`mass_root`); `ancClosed_internalSet` and Lem-Threshold (i)'s count
  `card_internalSet_le` give the two parts of (i). The cells of one depth are disjoint and each holds at least `cap + 1`
  of the `n' = m []` points: that is `card_internalSet_le`'s own argument, read through `c`.
- `lem_sebFrame_ii`: along the run, each state is ancestor-closed (Exact's `ancClosed_insert_leaf`), lies inside `S_θ`
  and has one node per split (an induction as PQThreshold's `splitRun_inv`). The stop is `s k = S_θ` as SEB's
  `countCrit_iff` argues: below `S_θ`, the leaf of `s k` above a missing node of `S_θ` (`exists_leafOf`) lies in `S_θ`,
  which is ancestor-closed by `frameSet_ancClosed`, so the run has not stopped; at `S_θ`, every leaf is outside `S_θ`.
- `frameCount_mass` is CountMap's `mass_children`; `frameSet_mass` is ThresholdPaving's `mem_internalSet_iff`.

Three private helpers (suffix `_aux`): `frame_mem_range_aux` (a label of depth `< d` is some `dec n`, `n < 2 ^ d`),
`frame_countMap_aux` (the count map `c`, with `mass c v = m v` at depth `<= D`) and `frame_internalSet_aux`
(`S_θ = internalSet cap c D` and `m [] = total c`).

`first` puts the expected step first and a direct proof after it, each closing its goal on its own, in:
`frame_countMap_aux` (the count map as `Finsupp.onFinset` with `Finsupp.onFinset_apply`, names of the v4.32 Mathlib
sources that no built release module uses yet, against `rfl` for the application, against the `Finsupp` structure built
by hand over `Finset.filter`; the three evaluations of its `if`, `simp [h]` against the `if_pos` / `if_neg` rewrite),
`lem_sebFrame_ii` (the empty state, as Exact's `reach_inv`: `Finset.notMem_empty` against `simp at`,
`Finset.empty_subset` against an `intro`, `Finset.card_empty` against `rfl`; the card step, `omega` against a rewrite by
`Finset.card_insert_of_notMem`; `Finset.Subset.antisymm` against `ext`) and `frameSet_mass` (`mem_internalSet_iff`
through the definitions of `InternalD` and `Internal`, against the explicit two-way proof).

Labels such as Lem-SEBFrame refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBFrame

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

variable {D cap : ℕ} {m : Label → ℕ}

/-! ### Helpers (private to this proof module) -/

/-- Every label of depth `< d` is `dec n` for some `n < 2 ^ d`: the labels of depth `< d` lie in one finite set. -/
private theorem frame_mem_range_aux {d : ℕ} {v : Label} (hv : v.length < d) :
    v ∈ (Finset.range (2 ^ d)).image dec := by
  rw [Finset.mem_image]
  refine ⟨enc v, ?_, dec_enc v⟩
  rw [Finset.mem_range]
  have hb := (enc_bounds v).2
  have hp : 2 ^ (v.length + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Under `hpart`, the counts `m` are the masses of a count map at depth `D`, at every depth `<= D`: the count map that
holds `m l` at each label `l` of depth `D` and nothing elsewhere. -/
private theorem frame_countMap_aux
    (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v)) :
    ∃ c : CountMap, AtDepth D c ∧ ∀ v : Label, v.length ≤ D → mass c v = m v := by
  have hf : ∀ l : Label, (if l.length = D then m l else 0) ≠ 0 →
      l ∈ (Finset.range (2 ^ (D + 1))).image dec := by
    intro l hl
    have hlen : l.length = D := by
      by_cases h : l.length = D
      · exact h
      · exfalso
        apply hl
        first
        | (simp [h]; done)
        | rw [if_neg h]
    exact frame_mem_range_aux (show l.length < D + 1 by omega)
  obtain ⟨c, hcl⟩ : ∃ c : CountMap, ∀ l : Label, c l = if l.length = D then m l else 0 := by
    first
    | exact ⟨Finsupp.onFinset _ (fun l => if l.length = D then m l else 0) hf, fun _ => Finsupp.onFinset_apply⟩
    | exact ⟨Finsupp.onFinset _ (fun l => if l.length = D then m l else 0) hf, fun _ => rfl⟩
    | exact ⟨⟨((Finset.range (2 ^ (D + 1))).image dec).filter (fun l => (if l.length = D then m l else 0) ≠ 0),
        fun l => if l.length = D then m l else 0,
        fun l => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hf l h, h⟩⟩⟩, fun _ => rfl⟩
  have hc : AtDepth D c := by
    intro l hl
    have h1 : c l ≠ 0 := Finsupp.mem_support_iff.1 hl
    rw [hcl] at h1
    by_cases h : l.length = D
    · exact h
    · exfalso
      apply h1
      first
      | (simp [h]; done)
      | rw [if_neg h]
  refine ⟨c, hc, ?_⟩
  have hdeep : ∀ k : ℕ, ∀ v : Label, v.length + k = D → mass c v = m v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvD : v.length = D := by omega
      rw [mass_eq_apply_of_depth hc hvD, hcl]
      first
      | (simp [hvD]; done)
      | rw [if_pos hvD]
    | succ k ih =>
      intro v hv
      rw [mass_children hc (show v.length < D by omega), ih (false :: v) (show v.length + 1 + k = D by omega),
        ih (true :: v) (show v.length + 1 + k = D by omega)]
      exact (hpart v (show v.length < D by omega)).symm
  intro v hv
  exact hdeep (D - v.length) v (by omega)

/-- Under `hpart`, `S_θ` is ThresholdPaving's `S_{cap,D}` of a count map `c` at depth `D`, and `n' = m []` is the
number of points of `c`: every frame's `S_θ` is the identity frame's `S_{cap,D}` of its counts. -/
private theorem frame_internalSet_aux
    (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) :
    ∃ c : CountMap, AtDepth D c ∧ S = internalSet cap c D ∧ m [] = total c := by
  obtain ⟨c, hc, hmass⟩ := frame_countMap_aux hpart
  refine ⟨c, hc, ?_, ((hmass [] (Nat.zero_le _)).symm).trans (mass_root c)⟩
  ext v
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (hS v).1 h
    have h3 : cap < mass c v := by
      rw [hmass v (show v.length ≤ D by omega)]
      exact h1
    have hin : InternalD D cap c v := ⟨h3, h2⟩
    exact (mem_internalSet_iff hc).2 hin
  · intro h
    have hin : InternalD D cap c v := (mem_internalSet_iff hc).1 h
    have h2 : v.length < D := hin.2
    have h3 : cap < mass c v := hin.1
    rw [hmass v (show v.length ≤ D by omega)] at h3
    exact (hS v).2 ⟨h3, h2⟩

/-! ### Lem-SEBFrame (i) -/

/-- **`S_θ` is a finite set.** For every count function `m` on the frame tree, the nodes of depth `< D` holding more
than `cap` points form a finite set: so `S_θ` exists as a set of internal nodes. -/
theorem exists_frameSet (D cap : ℕ) (m : Label → ℕ) :
    ∃ S : Finset Label, ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D := by
  refine ⟨((Finset.range (2 ^ D)).image dec).filter (fun v => cap < m v ∧ v.length < D), fun v => ?_⟩
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · intro h
    exact Finset.mem_filter.2 ⟨frame_mem_range_aux h.2, h⟩

/-- **Lem-SEBFrame (i), the first part.** If the children's cells partition the parent's below depth `D` (`hpart`),
`S_θ` contains the parent of each of its elements other than the root, and so every ancestor of each of them. -/
theorem frameSet_ancClosed (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) : AncClosed (· ∈ S) := by
  obtain ⟨c, hc, hSeq, -⟩ := frame_internalSet_aux hpart hS
  rw [hSeq]
  exact ancClosed_internalSet hc

/-- **Lem-SEBFrame (i), the second part.** If the children's cells partition the parent's below depth `D`, `S_θ` has
at most `D ⌊n'/(cap + 1)⌋` elements, `n' = m []` the count of the root's cell: its nodes of one depth have disjoint
cells, each holding at least `cap + 1` of the `n'` points, at each of the depths `0, ..., D - 1`. -/
theorem frameSet_card_le (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) :
    S.card ≤ D * (m [] / (cap + 1)) := by
  obtain ⟨c, -, hSeq, ht⟩ := frame_internalSet_aux hpart hS
  rw [hSeq, ht]
  exact card_internalSet_le cap c D

/-- **Lem-SEBFrame (i)**, as written. If the children's cells partition the parent's below depth `D`, then
`S_θ = {v : #_θ(v) > cap, |v| < D}` is a finite set that contains the parent of each of its elements other than the
root and has at most `D ⌊n'/(cap + 1)⌋` elements, `n' = m []`; so it is the set of internal nodes of a paving `s*_θ` of
`θ`. -/
theorem lem_sebFrame_i (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v)) :
    ∃ S : Finset Label, (∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D) ∧ AncClosed (· ∈ S) ∧
      S.card ≤ D * (m [] / (cap + 1)) := by
  obtain ⟨S, hS⟩ := exists_frameSet D cap m
  exact ⟨S, hS, frameSet_ancClosed hpart hS, frameSet_card_le hpart hS⟩

/-! ### Lem-SEBFrame (ii) -/

/-- **Lem-SEBFrame (ii)**, as written. If the children's cells partition the parent's below depth `D`, let
SEBTreeMC(`θ`) start from the root (`s 0 = ∅`) and make `k` splits, the `j`-th splitting a leaf `x j` of `s j` with
`#_θ(x j) > cap` and `|x j| < D` of largest count among such leaves, ties broken in any way, with no leaf cap. Then
`s k` lies inside `S_θ` and has `k` elements, so no run makes more than `|S_θ|` splits; the run has stopped (no leaf of
`s k` holds more than `cap` points at depth `< D`) exactly when `s k = S_θ`, that is, at `s*_θ`, and then it made
exactly `|S_θ|` splits. The priority and the ties order the path, never the terminal state. -/
theorem lem_sebFrame_ii (hpart : ∀ v : Label, v.length < D → m v = m (false :: v) + m (true :: v))
    {S : Finset Label} (hS : ∀ v : Label, v ∈ S ↔ cap < m v ∧ v.length < D)
    {k : ℕ} {s : ℕ → Finset Label} {x : ℕ → Label} (h0 : s 0 = ∅)
    (hrun : ∀ j < k, x j ∈ leavesOf (s j) ∧ cap < m (x j) ∧ (x j).length < D ∧
      (∀ v ∈ leavesOf (s j), cap < m v → v.length < D → m v ≤ m (x j)) ∧ s (j + 1) = insert (x j) (s j)) :
    s k ⊆ S ∧ (s k).card = k ∧ k ≤ S.card ∧
      ((¬ ∃ v ∈ leavesOf (s k), cap < m v ∧ v.length < D) ↔ s k = S) ∧
      ((¬ ∃ v ∈ leavesOf (s k), cap < m v ∧ v.length < D) → k = S.card) := by
  have hinv : ∀ j ≤ k, AncClosed (· ∈ s j) ∧ s j ⊆ S ∧ (s j).card = j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      refine ⟨?_, ?_, ?_⟩
      · intro i u hu
        first
        | exact absurd hu (Finset.notMem_empty u)
        | (simp at hu; done)
      · first
        | exact Finset.empty_subset _
        | (intro v hv
           exact absurd hv (Finset.notMem_empty v))
      · first
        | exact Finset.card_empty
        | rfl
    | succ j ih =>
      intro hj
      obtain ⟨hI, hsub, hcard⟩ := ih (by omega)
      obtain ⟨hxL, hxm, hxD, -, hs⟩ := hrun j (by omega)
      have hnot : x j ∉ s j := ((mem_leavesOf hI).1 hxL).1
      have hc := Finset.card_insert_of_notMem hnot
      rw [hs]
      refine ⟨ProveDog.DecisionTheory.L1MDE.Exact.ancClosed_insert_leaf hI hxL, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with h | h
        · rw [h]
          exact (hS (x j)).2 ⟨hxm, hxD⟩
        · exact hsub h
      · first
        | omega
        | rw [hc, hcard]
  obtain ⟨hI, hsub, hcard⟩ := hinv k (Nat.le_refl k)
  have hSanc : AncClosed (· ∈ S) := frameSet_ancClosed hpart hS
  have hle : k ≤ S.card := by
    have h := Finset.card_le_card hsub
    omega
  have hiff : (¬ ∃ v ∈ leavesOf (s k), cap < m v ∧ v.length < D) ↔ s k = S := by
    constructor
    · intro hno
      have hsup : S ⊆ s k := by
        intro v hv
        by_cases hvk : v ∈ s k
        · exact hvk
        · exfalso
          obtain ⟨i, -, hw⟩ := exists_leafOf hI hvk
          have hwS : truncate i v ∈ S := hSanc i v hv
          exact hno ⟨truncate i v, (mem_leavesOf hI).2 hw, (hS (truncate i v)).1 hwS⟩
      first
      | exact Finset.Subset.antisymm hsub hsup
      | (ext v
         exact ⟨fun h => hsub h, fun h => hsup h⟩)
    · intro hkS
      rintro ⟨v, hv, hvm, hvD⟩
      have hvS : v ∈ s k := by
        rw [hkS]
        exact (hS v).2 ⟨hvm, hvD⟩
      exact ((mem_leavesOf hI).1 hv).1 hvS
  refine ⟨hsub, hcard, hle, hiff, fun hno => ?_⟩
  have h2 : (s k).card = S.card := by rw [hiff.1 hno]
  omega

/-! ### The identity frame -/

/-- **The identity frame meets `hpart`.** On a count map `c` at one finest depth `D` (the regular paving of the frame
`(x_ρ, id, 𝔞_0, x_ρ, 0)`), the counts `mass c` satisfy the partition hypothesis of Lem-SEBFrame: every node above
depth `D` holds exactly the points of its two children (CountMap's `mass_children`). -/
theorem frameCount_mass {c : CountMap} (hc : AtDepth D c) :
    ∀ v : Label, v.length < D → mass c v = mass c (false :: v) + mass c (true :: v) :=
  fun _ hv => mass_children hc hv

/-- **The identity frame's `S_θ` is `S_{cap,D}`.** On a count map `c` at one finest depth `D`, the set `S_θ` of the
counts `mass c` is ThresholdPaving's `internalSet cap c D`, so Lem-SEBFrame (i) for this frame is Lem-Threshold (i)
(with `n' = mass c [] = total c`), and (ii) is Lem-SEB's terminal state. -/
theorem frameSet_mass {c : CountMap} (hc : AtDepth D c) :
    ∀ v : Label, v ∈ internalSet cap c D ↔ cap < mass c v ∧ v.length < D := by
  intro v
  first
  | exact mem_internalSet_iff hc
  | exact ⟨fun h => ⟨((mem_internalSet_iff hc).1 h).1, ((mem_internalSet_iff hc).1 h).2⟩,
      fun h => (mem_internalSet_iff hc).2 ⟨h.1, h.2⟩⟩

end ProveDog.DecisionTheory.L1MDE.SEBFrame

#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.exists_frameSet
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.frameSet_ancClosed
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.frameSet_card_le
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.lem_sebFrame_i
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.lem_sebFrame_ii
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.frameCount_mass
#print axioms ProveDog.DecisionTheory.L1MDE.SEBFrame.frameSet_mass
