/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# The node labels of the infinite binary tree: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Labels. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib files as the proof module, less the
tactic files, so that each statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.Labels`. The declarations move from the namespace
`L1MDE.Labels` to `ProveDog.RegularPaving.Labels`; the statements are unchanged. `enc_pos` is not here: the body of
`encPNat` uses it, so it sits in the Defs layer. Two kinds of addition:
* the generic label lemmas of the v4.32 development module `L1MDE.MergeWalk`, moved into Labels with their statements
  unchanged, last, in their MergeWalk order; `ancOrSelf_iff_suffix` among them is the bridge of `AncOrSelf` to
  `List.IsSuffix`; after them, `truncate_of_common` (from the v4.32 development module `L1MDE.ThresholdPaving`) and
  `ancOrSelf_comparable` (whose proof uses it), with their statements unchanged;
* `bit_eq_toNat`, the bridge of `bit` to core's `Bool.toNat` (new).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Labels

/-- `bit b` is at most `1`, for every turn `b`. -/
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  sorry

/-- `bit` is core's `Bool.toNat` (`bit` is kept, with this bridge). -/
theorem bit_eq_toNat (b : Bool) : bit b = b.toNat := by
  sorry

/-! ### `enc` is the Scala encoding -/

/-- The left child is `lab << 1`. -/
theorem enc_left (p : Label) : enc (left p) = 2 * enc p := by
  sorry

/-- The right child is `(lab << 1).flipBit(0)` = `2 lab + 1`. -/
theorem enc_right (p : Label) : enc (right p) = 2 * enc p + 1 := by
  sorry

/-- The parent of a node below the root is `lab >> 1`. -/
theorem enc_parent (b : Bool) (p : Label) : enc (parent (b :: p)) = enc (b :: p) / 2 := by
  sorry

/-- `ancestor(k)` is `lab >> k`, for `k <= depth`. -/
theorem enc_ancestor : ∀ (k : ℕ) (p : Label), k ≤ p.length → enc (ancestor k p) = enc p / 2 ^ k := by
  sorry

/-- `2^depth <= lab < 2^(depth+1)`: a label of depth `n` has bit length `n + 1`. -/
theorem enc_bounds (p : Label) : 2 ^ p.length ≤ enc p ∧ enc p < 2 ^ (p.length + 1) := by
  sorry

/-- Scala `depth()` = `lab.bitLength - 1` = `log2 lab`. -/
theorem depth_eq_log (p : Label) : Nat.log 2 (enc p) = depth p := by
  sorry

/-- One label, one integer: the encoding is injective. -/
theorem enc_injective : Function.Injective enc := by
  sorry

/-! ### The decoder: `Label` is the positive integers -/

theorem dec_enc (p : Label) : dec (enc p) = p := by
  sorry

theorem enc_dec : ∀ n : ℕ, 1 ≤ n → enc (dec n) = n := by
  sorry

/-! ### `truncate` and the ancestor test -/

/-- A label of length at most `d` is unchanged by `truncate d`. -/
theorem truncate_of_le {d : ℕ} {p : Label} (h : p.length ≤ d) : truncate d p = p := by
  sorry

/-- `truncate d p` has length `min d p.length`. -/
theorem truncate_length (d : ℕ) (p : Label) : (truncate d p).length = min d p.length := by
  sorry

/-- Truncating below the node's own depth is the identity: only `min d (depth p)` matters. -/
theorem truncate_eq_truncate_min (d : ℕ) (p : Label) : truncate d p = truncate (min d p.length) p := by
  sorry

/-- Scala `truncate(toDepth)` on the integer: `lab` itself when not deeper, else `lab >> (depth - toDepth)`. -/
theorem enc_truncate (d : ℕ) (p : Label) :
    enc (truncate d p) = if p.length ≤ d then enc p else enc p / 2 ^ (p.length - d) := by
  sorry

/-- Truncating twice is truncating once, to the shallower depth. -/
theorem truncate_truncate (d e : ℕ) (p : Label) : truncate d (truncate e p) = truncate (min d e) p := by
  sorry

/-- For `k < l.length`, dropping the first `k` entries of `l` leaves some turn `b` followed by `l.drop (k + 1)`. -/
theorem drop_cons_of_lt : ∀ (l : Label) (k : ℕ), k < l.length → ∃ b, l.drop k = b :: l.drop (k + 1) := by
  sorry

/-- Below its own depth, the ancestor at depth `d + 1` is a child of the ancestor at depth `d`. -/
theorem truncate_succ_of_lt {d : ℕ} {l : Label} (h : d < l.length) :
    ∃ b, truncate (d + 1) l = b :: truncate d l := by
  sorry

/-- Equal-depth labels are never ancestor-related. -/
theorem antichain_of_same_depth {a b : Label} (h : a.length = b.length) : ¬ IsAncestorOf a b := by
  sorry

/-- **Faithfulness of the ancestor test.** Scala `isAncestorOf(a, b) = a.lab < b.lab && b.truncate(a.depth) == a`
holds exactly when `a` is a strict ancestor of `b`. -/
theorem scala_isAncestorOf_iff (a b : Label) :
    (enc a < enc b ∧ truncate a.length b = a) ↔ IsAncestorOf a b := by
  sorry

/-! ### `leftRightOrd` -/

/-- **`leftRightOrd` is not a lawful `Ordering`.** On a strict ancestor pair, `compare` returns `+1` in both
directions (a lawful ordering needs `compare(a, b) = -compare(b, a)`). -/
theorem leftRight_not_antisymmetric {a b : Label} (h : IsAncestorOf a b) :
    leftRightCompare a b = 1 ∧ leftRightCompare b a = 1 := by
  sorry

/-- **`leftRightOrd` is total on an antichain.** For two distinct labels neither of which is an ancestor of the
other, exactly one is strictly left of the other (this lemma: at least one; `leftRight_asymm`: not both). -/
theorem leftRight_total_on_antichain {a b : Label} (hab : a ≠ b) (h1 : ¬ IsAncestorOf a b)
    (h2 : ¬ IsAncestorOf b a) : IsStrictLeftOf a b ∨ IsStrictLeftOf b a := by
  sorry

/-- `leftRightOrd` is asymmetric: no two labels are each strictly left of the other. -/
theorem leftRight_asymm {a b : Label} (h : IsStrictLeftOf a b) : ¬ IsStrictLeftOf b a := by
  sorry

theorem leftRight_irrefl (a : Label) : ¬ IsStrictLeftOf a a := by
  sorry

/-- **The common case.** At one common depth, `isStrictLeftOf` is the integer order on `lab`. -/
theorem strictLeft_same_depth {a b : Label} (h : a.length = b.length) :
    IsStrictLeftOf a b ↔ enc a < enc b := by
  sorry

/-- `isStrictLeftOf` compares the two labels truncated to their common depth `min (depth a) (depth b)`. -/
theorem strictLeft_iff_trunc_min (a b : Label) :
    IsStrictLeftOf a b ↔
      enc (truncate (min a.length b.length) a) < enc (truncate (min a.length b.length) b) := by
  sorry

/-! ### Dyadic blocks: `isStrictLeftOf` is a strict order -/

/-- The dyadic block of `p` at depth `D` is nonempty: `lo D p < hi D p`. -/
theorem lo_lt_hi (D : ℕ) (p : Label) : lo D p < hi D p := by
  sorry

/-- Integer division as a block: `x / q = n` iff `x` lies in `[n q, (n + 1) q)`. -/
theorem div_eq_iff_bounds {x q n : ℕ} (hq : 0 < q) : x / q = n ↔ n * q ≤ x ∧ x < (n + 1) * q := by
  sorry

/-- Every integer of the block of `p` at depth `D`, divided down to a depth `m <= depth p`, is the encoding of
the ancestor of `p` at depth `m`. -/
theorem block_div {D m : ℕ} {p : Label} {x : ℕ} (hpD : p.length ≤ D) (hm : m ≤ p.length)
    (h1 : lo D p ≤ x) (h2 : x < hi D p) : x / 2 ^ (D - m) = enc (truncate m p) := by
  sorry

/-- **`isStrictLeftOf` is "block entirely to the left".** At any depth `D` at or below both labels, `a` is
strictly left of `b` exactly when the dyadic block of `a` ends where or before that of `b` begins. No antichain
hypothesis: on an ancestor pair the blocks are nested, so neither inequality holds, matching
`leftRight_not_antisymmetric`. -/
theorem strictLeft_iff_block {D : ℕ} {a b : Label} (ha : a.length ≤ D) (hb : b.length ≤ D) :
    IsStrictLeftOf a b ↔ hi D a ≤ lo D b := by
  sorry

/-- **`leftRightOrd` is transitive (M1), on ALL labels.** With `leftRight_irrefl` and `leftRight_asymm`,
`isStrictLeftOf` is a strict partial order; with `leftRight_total_on_antichain` it is a strict total order on
every antichain, which is what sorting and binary search over the leaves of a paving require. -/
theorem leftRight_trans {a b c : Label} (hab : IsStrictLeftOf a b) (hbc : IsStrictLeftOf b c) :
    IsStrictLeftOf a c := by
  sorry

/-! ### Ancestry as a list suffix, and `join` -/

/-- Dropping `t.length` entries from `t ++ a` leaves `a`. -/
theorem drop_length_append' : ∀ (t a : Label), (t ++ a).drop t.length = a := by
  sorry

/-- Ancestor-or-self is the list-suffix relation: `a <:+ b` iff `b` truncated to `a`'s depth is `a`. -/
theorem suffix_iff_truncate (a b : Label) : a <:+ b ↔ truncate a.length b = a := by
  sorry

/-- `lcp xs ys` is a prefix of `xs`. -/
theorem lcp_prefix_left : ∀ xs ys : List Bool, lcp xs ys <+: xs := by
  sorry

/-- `lcp xs ys` is a prefix of `ys`. -/
theorem lcp_prefix_right : ∀ xs ys : List Bool, lcp xs ys <+: ys := by
  sorry

/-- Every common prefix `zs` of `xs` and `ys` is a prefix of `lcp xs ys`. -/
theorem lcp_greatest : ∀ zs xs ys : List Bool, zs <+: xs → zs <+: ys → zs <+: lcp xs ys := by
  sorry

/-- `join a b` is a list suffix of `a`: `join a b <:+ a`. -/
theorem join_suffix_left (a b : Label) : join a b <:+ a := by
  sorry

/-- `join a b` is a list suffix of `b`: `join a b <:+ b`. -/
theorem join_suffix_right (a b : Label) : join a b <:+ b := by
  sorry

/-- `join` is the DEEPEST common ancestor-or-self: every common ancestor-or-self is an ancestor-or-self of it. -/
theorem suffix_join {a b c : Label} (ha : c <:+ a) (hb : c <:+ b) : c <:+ join a b := by
  sorry

/-! ### Ancestor-or-self, as block containment -/

/-- Every label is an ancestor-or-self of itself. -/
theorem ancOrSelf_refl (a : Label) : AncOrSelf a a := by
  sorry

/-- `AncOrSelf a x` holds exactly when `a = x` or `a` is a strict ancestor of `x` (`IsAncestorOf a x`). -/
theorem ancOrSelf_iff (a x : Label) : AncOrSelf a x ↔ a = x ∨ IsAncestorOf a x := by
  sorry

/-- An ancestor-or-self that is not shallower is the node itself. -/
theorem eq_of_ancOrSelf_of_length_le {a x : Label} (h : AncOrSelf a x) (hl : x.length ≤ a.length) : a = x := by
  sorry

/-- The end of the dyadic block of `p` at depth `D` is its start plus `2 ^ (D - p.length)`:
`hi D p = lo D p + 2 ^ (D - p.length)`. -/
theorem hi_eq (D : ℕ) (p : Label) : hi D p = lo D p + 2 ^ (D - p.length) := by
  sorry

/-- The block of a descendant lies inside the block of its ancestor. -/
theorem block_subset_of_ancOrSelf {D : ℕ} {a x : Label} (hxD : x.length ≤ D) (h : AncOrSelf a x) :
    lo D a ≤ lo D x ∧ hi D x ≤ hi D a := by
  sorry

/-- A block inside another block is the block of a descendant. -/
theorem ancOrSelf_of_block_subset {D : ℕ} {a x : Label} (haD : a.length ≤ D) (hxD : x.length ≤ D)
    (h1 : lo D a ≤ lo D x) (h2 : hi D x ≤ hi D a) : AncOrSelf a x := by
  sorry

/-- A label strictly between two descendants of `a` in the left-right order is itself a descendant of `a`. -/
theorem ancOrSelf_between {a x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z)
    (hx : AncOrSelf a x) (hz : AncOrSelf a z) : AncOrSelf a y := by
  sorry

/-- **S1: the subtree is one index interval.** In a list of labels sorted strictly by `isStrictLeftOf` (the
leaves of a Scala `Truncation`), the labels at or below any node `a` are contiguous. So `Truncation.subtree(at)`,
which binary-searches for the range `[lower, upper)` and replaces it by `at` (`LeafMap.mergeSubtreeWithIdx`),
finds exactly the leaves at or below `at`. -/
theorem subtree_contiguous {ls : List Label}
    (hs : ∀ (i j : ℕ) (hil : i < ls.length) (hjl : j < ls.length), i < j → IsStrictLeftOf ls[i] ls[j])
    {a : Label} {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < ls.length)
    (hai : AncOrSelf a (ls[i]'(by omega))) (hak : AncOrSelf a ls[k]) : AncOrSelf a (ls[j]'(by omega)) := by
  sorry

/-! ### Siblings: the family `rpUnion` emits is an antichain -/

/-- The sibling of a label has the same length as the label. -/
theorem length_sibling (p : Label) : (sibling p).length = p.length := by
  sorry

/-- The sibling of `n.drop j` has length `n.length - j`. -/
theorem length_sibling_drop (n : Label) (j : ℕ) : (sibling (n.drop j)).length = n.length - j := by
  sorry

/-- The sibling of an ancestor-or-self of `n` is not an ancestor-or-self of `n`. -/
theorem not_ancOrSelf_sibling_self {n : Label} {j : ℕ} (hj : j < n.length) :
    ¬ AncOrSelf (sibling (n.drop j)) n := by
  sorry

/-- Two siblings of ancestors-or-self of `n` are not nested. -/
theorem not_ancOrSelf_sibling_sibling {n : Label} {i j : ℕ} (hij : i < j) (hj : j < n.length) :
    ¬ AncOrSelf (sibling (n.drop j)) (sibling (n.drop i)) := by
  sorry

/-- **`rpUnion`'s emitted family is an antichain** (`TruncationFunctions.rpUnion`, `getDrop`, Truncation.scala
L437/L439 at c0a1837): `n` and the siblings of `n` and of its first `k` ancestors (`k < depth n`) are pairwise
non-nested, so sorting them by `leftRightOrd` is sorting an antichain. -/
theorem sibling_chain_antichain {n : Label} {k : ℕ} (hk : k < n.length) :
    (∀ j ≤ k, ¬ AncOrSelf (sibling (n.drop j)) n ∧ ¬ AncOrSelf n (sibling (n.drop j))) ∧
    (∀ i j, i < j → j ≤ k →
      ¬ AncOrSelf (sibling (n.drop j)) (sibling (n.drop i)) ∧
      ¬ AncOrSelf (sibling (n.drop i)) (sibling (n.drop j))) := by
  sorry

/-! ### The generic label lemmas, moved from `MergeWalk` -/

/-- Ancestor-or-self is transitive: `AncOrSelf a b` and `AncOrSelf b x` give `AncOrSelf a x`. -/
theorem ancOrSelf_trans {a b x : Label} (hab : AncOrSelf a b) (hbx : AncOrSelf b x) : AncOrSelf a x := by
  sorry

/-- If `l` truncated to the depth of `u` is `u`, then `u` is an ancestor-or-self of `l`. -/
theorem ancOrSelf_of_truncate_eq {u l : Label} (h : truncate u.length l = u) : AncOrSelf u l := by
  sorry

/-- For every `k`, `truncate k e` is an ancestor-or-self of `e`. -/
theorem ancOrSelf_truncate (k : ℕ) (e : Label) : AncOrSelf (truncate k e) e := by
  sorry

/-- Ancestor-or-self is the list-suffix relation `List.IsSuffix` (the bridge of `AncOrSelf`). -/
theorem ancOrSelf_iff_suffix (a b : Label) : AncOrSelf a b ↔ a <:+ b := by
  sorry

/-- `join w x` is an ancestor-or-self of `w`. -/
theorem join_ancOrSelf_left (w x : Label) : AncOrSelf (join w x) w := by
  sorry

/-- `join w x` is an ancestor-or-self of `x`. -/
theorem join_ancOrSelf_right (w x : Label) : AncOrSelf (join w x) x := by
  sorry

/-- `join` is the deepest common ancestor-or-self. -/
theorem join_greatest {u w x : Label} (hw : AncOrSelf u w) (hx : AncOrSelf u x) : AncOrSelf u (join w x) := by
  sorry

/-- If `w` is an ancestor-or-self of `x`, then `join w x = w`. -/
theorem join_eq_of_ancOrSelf {w x : Label} (h : AncOrSelf w x) : join w x = w := by
  sorry

/-- Strictly left-right ordered labels are not nested. -/
theorem strictLeft_not_nested {a b : Label} (h : IsStrictLeftOf a b) : ¬ AncOrSelf a b ∧ ¬ AncOrSelf b a := by
  sorry

/-- Non-nested labels are ordered one way or the other. -/
theorem not_nested_total {a b : Label} (hab : ¬ AncOrSelf a b) (hba : ¬ AncOrSelf b a) :
    IsStrictLeftOf a b ∨ IsStrictLeftOf b a := by
  sorry

/-- Extending to the right: if `A` contains `x`, `y` is right of `x`, and `y` is not below `A`, then `A` is
strictly left of `y`. -/
theorem strictLeft_of_ext_right {A x y : Label} (hAx : AncOrSelf A x) (hxy : IsStrictLeftOf x y)
    (hAy : ¬ AncOrSelf A y) : IsStrictLeftOf A y := by
  sorry

/-- Extending to the left of nothing: if `e0` is left of `w`, `A` contains `w` and not `e0`, then `e0` is
strictly left of `A`. -/
theorem strictLeft_of_ext_left {e0 w A : Label} (hew : IsStrictLeftOf e0 w) (hAw : AncOrSelf A w)
    (hAe : ¬ AncOrSelf A e0) : IsStrictLeftOf e0 A := by
  sorry

/-- In a pairwise-related list, two distinct members are related one way or the other. -/
theorem pairwise_or_of_mem {R : Label → Label → Prop} : ∀ (l : List Label), l.Pairwise R →
    ∀ (a b : Label), a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a := by
  sorry

/-! ### Two ancestors-or-self of one label, moved from `ThresholdPaving` and `MergeWalk` -/

/-- Two ancestors-or-self of one label: the shallower is an ancestor-or-self of the deeper. -/
theorem truncate_of_common {l u w : Label} (hu : truncate u.length l = u) (hw : truncate w.length l = w)
    (h : u.length ≤ w.length) : truncate u.length w = u := by
  sorry

/-- Two ancestors-or-self of one label are nested. -/
theorem ancOrSelf_comparable {w w' l : Label} (h : AncOrSelf w l) (h' : AncOrSelf w' l) :
    AncOrSelf w w' ∨ AncOrSelf w' w := by
  sorry

end ProveDog.RegularPaving.Labels
