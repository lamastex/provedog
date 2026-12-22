/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The chain-free path: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ChainFree. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. The module has no definition, so it has no Defs
layer of its own: this file imports only CertifiedSearch's Defs layer (`arc`) and Mathlib, never a proof module, and it
is never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. The proof module, in the internal
v4.32 tree, imports `IasCert.L1MDE.CertifiedSearch` and opens that namespace where this file opens
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)`; the statements are otherwise the same text. Its Mathlib imports
are this file's two, plus its tactic files.

Statement source: Dfn-ChainFree, Lem-ChainFree (ii) with its
proof and the paragraph after the lemma, Cor-Certified (e) and the (e) sentences of its proof's steps 1 and 2; the spec's sec 3, items 1-4.

The chain-free path `P_c = (θ_0, ..., θ_{H_c})` merges a branching cherry alone and a lone-child cherry with its whole
chain at once. Its states are indexed by `ℕ`, as in CertifiedSearch, whose Thm-Certified (`thm_certified`) is
path-abstract; only the step lengths, the size and the tail are new. Stated here:
* `chain_step` (Lem-ChainFree (ii), the chain): a chain step of `m` cells above a cell holding `c` points moves the
  histogram by `c (2 - 2^(1-m)) / n'` in `L1`, modelled as CertifiedSearch's `cherry_step` models a merge (constant
  heights on the cells that change, by volume); the branching merge is `cherry_step` itself;
* `chain_step_le` (Lem-ChainFree (ii)): `c (2 - 2^(1-m)) ≤ m c`, the bound by the counts of the merged nodes that
  CertifiedSearch's `total_arc_le` takes, so that `arc_c(0, H_c) ≤ D`;
* `thm_certified_chainfree` (Lem-ChainFree (ii), "Lem-Arc (ii)-(iv) hold along `P_c`", the paragraph after the lemma,
  and Cor-Certified (e), proof step 2): `thm_certified` along `P_c`, its steps given by their kinds and counts;
* `tail_chainfree` (Cor-Certified (e), proof step 1): `2 |P_c|^2 e^{-2 φ n Δbar_n^2} ≤ n^{-2}` for `|P_c| ≤ 3n` and
  `Δbar_n = sqrt(log(18 n^4) / (2 φ n))`.
The exponent `1 - m` is an integer (`zpow`, `(2 : ℝ) ^ ((1 : ℤ) - m)`), as the book writes it; on `ℕ`, `1 - m` would be
`0` for every `m ≥ 1`.

Later steps, not here: Lem-ChainFree (i), the count `|P_c| ≤ 3N - 1` (`2N - 1` for `s*_D` and `π*_D`), which gives
`|P_c| ≤ 3n' - 1 < 3n`; Lem-ChainFree (iii) and (iv); Cor-ArcPathChainFree. Not formalised: Dfn-ChainFree's order
(key, heap code) and the tree, for which the step kinds stand; that every arc length is a multiple of `2^{-D}/n'`; the
Yatracos class of `P_c` and Prop-OneDelta on it; the Borel-Cantelli step, `Δbar_n → 0` and the limit of
Cor-Certified (e).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ChainFree

open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)

/-! ### Lem-ChainFree (ii): the length of a chain step -/

/-- **Lem-ChainFree (ii), the chain step.** The `c` of the `n` training points in a cell `w_0` of volume `v` are spread
over the cell `w_m ⊇ w_0` of volume `2^m v`. Before, the height is `c/(n v)` on `w_0` and `0` on `w_m \ w_0`, of volume
`(2^m - 1) v`; after, it is `c/(n 2^m v)` on all of `w_m`; the histograms agree off `w_m`. The `L1` change is
`c (2 - 2^(1-m)) / n`. It holds for every `m` (at `m = 0` both sides are `0`), so the book's `m ≥ 1` is not assumed. -/
theorem chain_step (c n v : ℝ) (m : ℕ) (hn : 0 < n) (hv : 0 < v) (hc : 0 ≤ c) :
    v * |c / (n * v) - c / (n * (2 ^ m * v))|
      + (2 ^ m - 1) * v * |0 - c / (n * (2 ^ m * v))| = c * (2 - (2 : ℝ) ^ ((1 : ℤ) - m)) / n := by
  sorry

/-- **Lem-ChainFree (ii), the bound by the counts.** `c (2 - 2^(1-m)) ≤ m c`: `n'` times a chain step's length is at
most the sum of the counts of the `m` nodes `w_1, ..., w_m` it merges, each holding the same `c` points. Shared equally
among them, it gives each node the bound `hlen` of CertifiedSearch's `total_arc_le`, as `|a - b| ≤ a + b` does for a
branching merge, so that `arc_c(0, H_c) ≤ D`. It holds for every `m` (at `m = 0` both sides are `0`). -/
theorem chain_step_le (c : ℝ) (m : ℕ) (hc : 0 ≤ c) :
    c * (2 - (2 : ℝ) ^ ((1 : ℤ) - m)) ≤ (m : ℝ) * c := by
  sorry

/-! ### Thm-Certified along the chain-free path -/

/-- **Thm-Certified along `P_c`** (Lem-ChainFree (ii) and the paragraph after it; Cor-Certified (e), proof step 2).
The states of `P_c` are indexed `0, ..., L = H_c`. Step `i` is a chain step when `chain i`, of `m i` cells above a cell
of volume `v i` holding `c i` points, and a branching merge otherwise, of a cherry of volume `v i` whose halves hold
`a i` and `b i` points (`c i` is not read at a branching merge, nor `a i`, `b i` at a chain step).
- `hstep` is the `L1` triangle inequality `|err i - err (i+1)| ≤ ∫ |f_i - f_{i+1}|`, the integral written on the cells
  that change, as `chain_step` and CertifiedSearch's `cherry_step` model them.
- `d i` is the step's length as the search computes it from the counts (`1/n'` times the key of Dfn-ChainFree's
  least-difference rule): `c (2 - 2^(1-m)) / n'` or `|a - b| / n'`. So `arc d` is `arc_c`.
With every gap of `U` settled along `arc_c`, each score a lower bound on its state's error up to `Δbar` (`hscore`) and
the oracle inequality over `U` (`horacle`), as in `thm_certified`, the estimate's error `errHat` is at most
`3 (1 + ξ) err t + 3 ε0 + 4 Δbar` for every state `t` of `P_c`: at `t = 0`, the merged histogram `θ_0`, the bound that
step 2 of the proof of Cor-Certified (e) uses. -/
theorem thm_certified_chainfree (err score : ℕ → ℝ) (chain : ℕ → Bool) (a b c v : ℕ → ℝ) (m : ℕ → ℕ) (n : ℝ)
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hc : ∀ i, 0 ≤ c i)
    (hstep : ∀ i, |err i - err (i + 1)| ≤
      (if chain i then
        v i * |c i / (n * v i) - c i / (n * (2 ^ m i * v i))|
          + (2 ^ m i - 1) * v i * |0 - c i / (n * (2 ^ m i * v i))|
      else
        v i / 2 * |2 * a i / (n * v i) - (a i + b i) / (n * v i)|
          + v i / 2 * |2 * b i / (n * v i) - (a i + b i) / (n * v i)|))
    (d : ℕ → ℝ)
    (hd : ∀ i, d i = (if chain i then c i * (2 - (2 : ℝ) ^ ((1 : ℤ) - m i)) / n else |a i - b i| / n))
    (herr : ∀ t, 0 ≤ err t) (ξ ε0 Δbar errHat : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0)
    (L : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : L ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        arc d s s' / 2 ≤ max (ξ * (score s + score s' - 2 * Δbar - arc d s s' / 2)) ε0)
    (horacle : ∀ u ∈ U, errHat ≤ 3 * err u + 4 * Δbar) :
    ∀ t ≤ L, errHat ≤ 3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar := by
  sorry

/-! ### Cor-Certified (e): the tail -/

/-- **Cor-Certified (e), the tail** (proof step 1). With `|P_c| ≤ 3n` and `Δbar_n = sqrt(log(18 n^4) / (2 φ n))`, the
bound `2 |P_c|^2 e^{-2 φ n Δbar_n^2}` of Prop-OneDelta on `P_c` is at most `n^{-2}`, summable, so Borel-Cantelli
applies whatever the tails. `|P_c|` is the natural number `p`; `n` is a real `≥ 1`, as in CertifiedSearch's
`cor_certified_tail`. The book has `<`, from `|P_c| ≤ 3n' - 1 < 3n` (Lem-ChainFree (i), a later step); `≤` at
`|P_c| ≤ 3n` is the form that holds up to the bound itself, and it is all that Borel-Cantelli needs. -/
theorem tail_chainfree (n φ : ℝ) (p : ℕ) (hn : 1 ≤ n) (hφ : 0 < φ) (hp : (p : ℝ) ≤ 3 * n) :
    2 * (p : ℝ) ^ 2 * Real.exp (-(2 * φ * n) *
        (Real.sqrt (Real.log (18 * n ^ 4) / (2 * φ * n))) ^ 2) ≤ (n ^ 2)⁻¹ := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ChainFree
