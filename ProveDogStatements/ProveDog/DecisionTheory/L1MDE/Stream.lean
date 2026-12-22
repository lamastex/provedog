/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.LinearOrder

/-!
# Lem-Merge (iii), the streaming merge walk: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Stream (the three layers: definitions, statements, proofs). This is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layers (this module's, and those of MergeWalk, CountMap and Labels) and Mathlib, never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. It imports the
same Mathlib files as the proof module, less the tactic files, so that each statement elaborates to the same term on
both sides. No statement names a declaration of Raise, PropBlock or ThresholdPaving, so their namespaces are not opened
here and only Raise's Defs layer is present (through this module's Defs layer).

Split from ProveDog's v4.32 development module `L1MDE.Stream`, after the proofs. The declarations move from the
namespace `L1MDE.Stream` to `ProveDog.DecisionTheory.L1MDE.Stream`; the statements are unchanged. The namespaces opened
move from `L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.MergeWalk` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.DecisionTheory.L1MDE.MergeWalk` (`walkD`, `raiseD` and `emittedD` are
MergeWalk's).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Stream

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.MergeWalk

/-! ### Sums over a covering list of cells (from ThmExact, with their proofs) -/

theorem listSum_eq_zero (Q : Label → ℕ) : ∀ t : List Label, (∀ y ∈ t, Q y = 0) → (t.map Q).sum = 0 := by
  sorry

/-- Over a strictly left-right sorted list (no label twice), a sum with one nonzero term is that term. -/
theorem listSum_eq_single (Q : Label → ℕ) {y₀ : Label} : ∀ (as : List Label), as.Pairwise IsStrictLeftOf →
    y₀ ∈ as → (∀ y ∈ as, y ≠ y₀ → Q y = 0) → (as.map Q).sum = Q y₀ := by
  sorry

/-- A list of sums over one count map is the sum over the map of the list. -/
theorem listSum_finsupp_sum (v : CountMap) (F : Label → ℕ) (H : Label → Label → ℕ → ℕ)
    (hF : ∀ y, F y = v.sum (H y)) :
    ∀ as : List Label, (as.map F).sum = v.sum fun l n => (as.map fun y => H y l n).sum := by
  sorry

/-- **A node holds exactly the points of a covering list of cells below it.** If the cells `M` are in strictly
left-right order, all lie at or below `A`, and every stored label below `A` lies below one of them, then
`#(A) = Σ_{m ∈ M} #(m)`. -/
theorem mass_eq_sum_cover {c : CountMap} {A : Label} (M : List Label) (hM : M.Pairwise IsStrictLeftOf)
    (hbelow : ∀ m ∈ M, AncOrSelf A m) (hcov : ∀ l ∈ c.support, AncOrSelf A l → ∃ m ∈ M, AncOrSelf m l) :
    (M.map (mass c)).sum = mass c A := by
  sorry

/-! ### The look-ahead of one decision -/

theorem runSum_eq (κ : Label → ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), runSum κ A s ys = s + ((runOf A ys).map κ).sum := by
  sorry

theorem le_runSum (κ : Label → ℕ) (A : Label) : ∀ (s : ℕ) (ys : List Label), s ≤ runSum κ A s ys := by
  sorry

/-- **The look-ahead decides `#_W(A) <= cap` exactly.** Its verdict is `runSum <= cap`: the partial sums never
decrease, so stopping as soon as the sum exceeds `cap`, or at the first record outside `A`, decides it (Lem-Merge
(iii)'s proof; counts of `0` included). -/
theorem lookEnds_iff (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookEnds κ cap A s ys = true ↔ runSum κ A s ys ≤ cap := by
  sorry

/-- **The look-ahead reads at most `cap + 1 - s` records** when every count is at least `1` (Lem-Merge (iii), the
buffer: from the sum `s >= 2` of a decision, at most `max(cap - 1, 0)` records beyond the current atom). -/
theorem lookReads_le (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), (∀ y ∈ ys, 1 ≤ κ y) → lookReads κ cap A s ys ≤ cap + 1 - s := by
  sorry

/-- The look-ahead adds at most `cap + 1 - s` records when every count is at least `1`. -/
theorem lookAdds_le (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), (∀ y ∈ ys, 1 ≤ κ y) → lookAdds κ cap A s ys ≤ cap + 1 - s := by
  sorry

/-- A look-ahead reads at most one record more than it adds (the first record outside `A`). -/
theorem lookReads_le_lookAdds (κ : Label → ℕ) (cap : ℕ) (A : Label) :
    ∀ (s : ℕ) (ys : List Label), lookReads κ cap A s ys ≤ lookAdds κ cap A s ys + 1 := by
  sorry

/-- **A count of `0` voids the buffer bound** (Prop-OpCost (iv), last sentence): if every record lies below `A` and
has count `0`, a look-ahead that starts within `cap` reads all of them, however many. -/
theorem lookReads_zero_counts (κ : Label → ℕ) (cap : ℕ) (A : Label) {s : ℕ} (hs : s ≤ cap) :
    ∀ (ys : List Label), (∀ y ∈ ys, κ y = 0) → (∀ y ∈ ys, AncOrSelf A y) → lookReads κ cap A s ys = ys.length := by
  sorry

/-- Every member of the run `runOf A ys` is a member of `ys` at or below `A`. -/
theorem mem_runOf {A : Label} : ∀ (ys : List Label) (y : Label), y ∈ runOf A ys → y ∈ ys ∧ AncOrSelf A y := by
  sorry

/-- If `ys` is strictly left-right sorted, so is the run `runOf A ys`. -/
theorem runOf_pairwise {A : Label} : ∀ (ys : List Label), ys.Pairwise IsStrictLeftOf →
    (runOf A ys).Pairwise IsStrictLeftOf := by
  sorry

/-- In a strictly left-right sorted stream after `x`, every record below `A ⊒ x` lies in the run below `A`
(the records below `A` are contiguous, `Labels.ancOrSelf_between`). -/
theorem mem_runOf_of_below {A x : Label} (hAx : AncOrSelf A x) : ∀ (ys : List Label),
    (∀ y ∈ ys, IsStrictLeftOf x y) → ys.Pairwise IsStrictLeftOf → ∀ (y : Label), y ∈ ys → AncOrSelf A y →
      y ∈ runOf A ys := by
  sorry

/-! ### The streaming walk -/

/-- **The run's sum is `#(A)`** (Lem-Merge (iii)'s proof): at a decision that passes the depth and overlap tests, the
stored labels below `A = t ∧ x` lie below `t`, below `x`, or below a record of the run (none below the emitted part, as
`A` does not contain the last emitted subtree), so `#(A) = #(t) + κ(x) + Σ_run κ`. -/
theorem runSum_eq_mass {δ cap : ℕ} {κ : Label → ℕ} {c : CountMap} {e : Option Label} {w x : Label} {n : ℕ}
    {rest : List Label} (hinv : StreamInv δ cap κ c e w n (x :: rest)) (hxw : ¬ AncOrSelf w x)
    (hov : ∀ e0, e = some e0 → ¬ AncOrSelf (join w x) e0) :
    runSum κ (join w x) (n + κ x) rest = mass c (join w x) := by
  sorry

/-- Emitting `w` keeps the emitted list, preceded by the last emitted subtree, strictly left-right sorted. -/
theorem pairwise_emit {e : Option Label} {w : Label} {L : List Label}
    (hlast : ∀ e0, e = some e0 → IsStrictLeftOf e0 w) (h : ((some w).toList ++ L).Pairwise IsStrictLeftOf) :
    (e.toList ++ w :: L).Pairwise IsStrictLeftOf := by
  sorry

/-- **The streaming walk emits what `W(δ)` emits** (Lem-Merge (iii), by induction on the input list): from an
invariant state, `streamWalk` and `walkD` return the same list, and that list, preceded by the last emitted subtree,
is strictly left-right sorted. -/
theorem stream_eq_walkD (δ cap : ℕ) (κ : Label → ℕ) (c : CountMap) (rest : List Label) :
    ∀ (e : Option Label) (w : Label) (n : ℕ), StreamInv δ cap κ c e w n rest →
      streamWalk δ cap κ e w n rest = walkD δ cap c e w rest ∧
      (e.toList ++ walkD δ cap c e w rest).Pairwise IsStrictLeftOf := by
  sorry

/-! ### The raising, one subtree late -/

/-- With one emitted subtree, the raising is `e|_δ` (Dfn-Walk). -/
theorem raiseD_alone {δ : ℕ} {E : Set Label} {e : Label} (h : ∀ e' ∈ E, e' = e) :
    raiseD δ E e = truncate δ e := by
  sorry

/-- **The neighbour-join raising is `raiseD`** (Lem-CountWalk (d), index-free): in a non-nested family `E`, if `p` is
the left neighbour of `e` and `n` its right neighbour (every other member lies at or left of `p`, or at or right of
`n`), then `raiseNb δ p e n = raiseD δ E e`, for every depth limit `δ`. -/
theorem raiseNb_eq_raiseD (δ : ℕ) {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) (p nx : Option Label)
    (hp : ∀ q, p = some q → q ∈ E ∧ IsStrictLeftOf q e)
    (hn : ∀ m, nx = some m → m ∈ E ∧ IsStrictLeftOf e m)
    (hcls : ∀ e' ∈ E, e' ≠ e → (∃ q, p = some q ∧ (e' = q ∨ IsStrictLeftOf e' q)) ∨
      (∃ m, nx = some m ∧ (e' = m ∨ IsStrictLeftOf m e'))) :
    raiseNb δ p e nx = raiseD δ E e := by
  sorry

/-- **The delayed raising is the raising**, along a strictly left-right sorted stream: from any position (left
neighbour `p`, current `e`, the rest `post`), `delayRaise` returns `raiseD δ E` of each subtree in order. -/
theorem delayRaise_eq (δ : ℕ) {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e') :
    ∀ (post : List Label) (p : Option Label) (e : Label), e ∈ E → (∀ y ∈ post, y ∈ E) →
      (e :: post).Pairwise IsStrictLeftOf → (∀ q, p = some q → q ∈ E ∧ IsStrictLeftOf q e) →
      (∀ e' ∈ E, e' = e ∨ e' ∈ post ∨ ∃ q, p = some q ∧ (e' = q ∨ IsStrictLeftOf e' q)) →
      delayRaise δ p e post = (e :: post).map (raiseD δ E) := by
  sorry

/-- **The delayed raising of a sorted emitted stream is `raiseD` over the emitted set.** -/
theorem raiseStream_eq (δ : ℕ) : ∀ (L : List Label), L.Pairwise IsStrictLeftOf →
    raiseStream δ L = L.map (raiseD δ {x | x ∈ L}) := by
  sorry

/-- **Lem-Merge (iii), the emission and the raising.** Let the atoms `x0 :: rest` arrive in strictly left-right order,
each record carrying its count (`κ y = #(y)`), and let the atoms cover the stored labels (so Dfn-Walk's `#_W` is `#`
on every node the walk reads). Then the streaming walk emits exactly what `W(δ)` emits on the materialised list
(`walkD`), and its output, raised one subtree late from the neighbours' joins, is `W(δ)`'s raised output. -/
theorem lem_merge_iii (δ cap : ℕ) {κ : Label → ℕ} {c : CountMap} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hκ : ∀ y ∈ x0 :: rest, κ y = mass c y)
    (hcov : ∀ l ∈ c.support, ∃ y ∈ x0 :: rest, AncOrSelf y l) :
    streamWalk δ cap κ none x0 (κ x0) rest = walkD δ cap c none x0 rest ∧
      streamOutput δ cap κ x0 rest = (walkD δ cap c none x0 rest).map (raiseD δ (emittedD δ cap c x0 rest)) := by
  sorry

/-! ### The buffer -/

/-- The records held never exceed `max(cap, 1)`, from any state whose count is at least `1` and whose read-ahead is
within bounds, when every count is at least `1`. -/
theorem streamBuf_le (δ cap : ℕ) (κ : Label → ℕ) : ∀ (rest : List Label) (e : Option Label) (w : Label) (n a : ℕ),
    (∀ y ∈ rest, 1 ≤ κ y) → 1 ≤ n → a + 1 ≤ max cap 1 → streamBuf δ cap κ e w n a rest ≤ max cap 1 := by
  sorry

/-- **Lem-Merge (iii), the buffer.** With every count at least `1`, the streaming walk never holds more than
`max(cap, 1) <= cap + 1` records, whatever the number of atoms. -/
theorem lem_merge_iii_buffer (δ cap : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamBuf δ cap κ none x0 (κ x0) 0 rest ≤ max cap 1 ∧ streamBuf δ cap κ none x0 (κ x0) 0 rest ≤ cap + 1 := by
  sorry

/-! ### The additions: Prop-OpCost (iv) -/

/-- If `w` is not at or above `y`, then `joinSlack w y = y.length - (join w y).length`. -/
theorem joinSlack_of_not {w y : Label} (h : ¬ AncOrSelf w y) : joinSlack w y = y.length - (join w y).length := by
  sorry

/-- If `w` is at or above `y`, then `joinSlack w y = y.length - w.length - 1`. -/
theorem joinSlack_of_anc {w y : Label} (h : AncOrSelf w y) : joinSlack w y = y.length - w.length - 1 := by
  sorry

/-- If `w ≺ x`, then `1 ≤ joinSlack w x`. -/
theorem slack_pos {w x : Label} (hwx : IsStrictLeftOf w x) : 1 ≤ joinSlack w x := by
  sorry

/-- For `w ≺ x ≺ y`, `w` is not at or above `y`. -/
theorem not_anc_of_right {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y) :
    ¬ AncOrSelf w y := by
  sorry

/-- For `w ≺ x ≺ y` with `y` below `A = w ∧ x`: `w ∧ y = A`. -/
theorem join_eq_of_between {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y)
    (hAy : AncOrSelf (join w x) y) : join w y = join w x := by
  sorry

/-- For `w ≺ x ≺ y` with `y` below `A = w ∧ x`: `x ∧ y` lies strictly below `A` (`x` lies in `A`'s right subtree, and
in the left subtree of `x ∧ y`). -/
theorem join_length_lt_of_between {w x y : Label} (hwx : IsStrictLeftOf w x) (hxy : IsStrictLeftOf x y)
    (hAy : AncOrSelf (join w x) y) : (join w x).length < (join x y).length := by
  sorry

/-- For `y` not below `A = w ∧ x`: `A ∧ y = w ∧ y`. -/
theorem join_join_of_not {w x y : Label} (hAy : ¬ AncOrSelf (join w x) y) : join (join w x) y = join w y := by
  sorry

/-- A node containing `x` and a record `y` right of `x` is strictly shallower than `y`. -/
theorem length_lt_of_below {x y A : Label} (hxy : IsStrictLeftOf x y) (hAx : AncOrSelf A x)
    (hAy : AncOrSelf A y) : A.length < y.length := by
  sorry

/-- **A refusal at `x` pays for its look-ahead**: moving the current subtree from `w` to `x` lowers the slack of each
record the look-ahead adds by at least one and of no record raises it. -/
theorem slack_refuse (κ : Label → ℕ) (cap : ℕ) {w x : Label} (hwx : IsStrictLeftOf w x) :
    ∀ (ys : List Label) (s : ℕ), (∀ y ∈ ys, IsStrictLeftOf x y) →
      (ys.map (joinSlack x)).sum + lookAdds κ cap (join w x) s ys ≤ (ys.map (joinSlack w)).sum := by
  sorry

/-- **An extension to `A = w ∧ x` pays for its look-ahead**: each record below `A` the look-ahead adds loses exactly
one unit of slack (it now lies below the current subtree), and no other record's slack changes. -/
theorem slack_extend (κ : Label → ℕ) (cap : ℕ) {w x : Label} (hwx : IsStrictLeftOf w x) :
    ∀ (ys : List Label) (s : ℕ), (∀ y ∈ ys, IsStrictLeftOf x y) →
      (ys.map (joinSlack (join w x))).sum + lookAdds κ cap (join w x) s ys ≤ (ys.map (joinSlack w)).sum := by
  sorry

/-- The potential starts at most `|rest| D`: a slack is at most the record's depth. -/
theorem sum_slack_le (w : Label) {D : ℕ} : ∀ (ys : List Label), (∀ y ∈ ys, y.length ≤ D) →
    (ys.map (joinSlack w)).sum ≤ ys.length * D := by
  sorry

/-- **The additions are paid by the potential**: from a state whose remaining records lie below or right of the
current subtree, in strictly left-right order, the streaming walk makes at most `Σ_y joinSlack t y` additions (any
counts). -/
theorem streamAdds_le_slack (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (∀ y ∈ rest, AncOrSelf w y ∨ IsStrictLeftOf w y) → rest.Pairwise IsStrictLeftOf →
        streamAdds δ cap κ e w n rest ≤ (rest.map (joinSlack w)).sum := by
  sorry

/-- **The additions, by depth** (Prop-OpCost (iv)): over `ν = |rest| + 1` atoms in strictly left-right order, each of
depth at most `D`, the streaming walk makes at most `(ν - 1) D` additions, whatever the counts. -/
theorem streamAdds_le_depth (δ cap D : ℕ) (κ : Label → ℕ) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ rest, y.length ≤ D) :
    streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * D := by
  sorry

/-- **The additions, by the count limit** (Prop-OpCost (iv)): with every count at least `1`, each look-ahead makes at
most `cap + 1` additions, so the walk makes at most `|rest| (cap + 1)`. -/
theorem streamAdds_le_cap (δ cap : ℕ) (κ : Label → ℕ) :
    ∀ (rest : List Label) (e : Option Label) (w : Label) (n : ℕ),
      (∀ y ∈ rest, 1 ≤ κ y) → streamAdds δ cap κ e w n rest ≤ rest.length * (cap + 1) := by
  sorry

/-- **Prop-OpCost (iv), the additions.** On `ν` atoms in strictly left-right order, of depth at most `D`, with counts
at least `1`, the streaming walk of Lem-Merge (iii) makes at most `(ν - 1) D` and at most `(ν - 1)(cap + 1)`
additions, hence at most `ν min(D, cap + 1)`. -/
theorem prop_opCost_iv (δ cap D : ℕ) {κ : Label → ℕ} (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hD : ∀ y ∈ x0 :: rest, y.length ≤ D)
    (hκ : ∀ y ∈ x0 :: rest, 1 ≤ κ y) :
    streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * D ∧
      streamAdds δ cap κ none x0 (κ x0) rest ≤ rest.length * (cap + 1) ∧
      streamAdds δ cap κ none x0 (κ x0) rest ≤ (x0 :: rest).length * min D (cap + 1) := by
  sorry

/-- **Lem-Merge (iii) and Prop-OpCost (iv) on a partition.** A partition's stored labels (its count map at depth `D`),
listed in left-right order, each record carrying its count: the streaming walk emits and raises exactly what `W(δ)`
emits and raises, never holds more than `cap + 1` records, and makes at most `ν min(D, cap + 1)` additions. -/
theorem lem_merge_iii_partition {D : ℕ} (δ cap : ℕ) {c : CountMap} (hc : AtDepth D c) (x0 : Label)
    (rest : List Label) (hsort : (x0 :: rest).Pairwise IsStrictLeftOf)
    (hlist : ∀ l, l ∈ c.support ↔ l ∈ x0 :: rest) :
    streamWalk δ cap c none x0 (c x0) rest = walkD δ cap c none x0 rest ∧
      streamOutput δ cap c x0 rest = (walkD δ cap c none x0 rest).map (raiseD δ (emittedD δ cap c x0 rest)) ∧
      streamBuf δ cap c none x0 (c x0) 0 rest ≤ cap + 1 ∧
      streamAdds δ cap c none x0 (c x0) rest ≤ (x0 :: rest).length * min D (cap + 1) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.Stream
