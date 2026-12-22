# Vendored: Scott 1964 finite representation theorems (Lean 4)

Upstream: https://github.com/catskillsresearch/scott1964 at commit `2c35b7d2b7f5d60c20381a2f497bb0ab7d4d0a1f`
(Palomar registry entry PALOMAR-2026-09-25-000015, 'Formalization of Scott's Measurement Structures and
Linear Inequalities in Lean 4'). Authors: Lars Warren Ericson, Dana S. Scott, Vijay D'Silva, Brian Milnes.
Licence: Apache-2.0 (`LICENSE`, unchanged; upstream notice in `NOTICE.upstream`).

Why: `theorem_3_1` (additive pair representation <-> totality + pair-permutation cancellation, finite
nonempty factors) discharges the sufficiency direction of `ProveDog.ProveDog.IAS.AxiomZeroCaratheodory`.
Only the import closure of `theorem_3_1` is vendored (7 files); the probability / preference / infinite
developments, PDFs and transcriptions are not.

Home: `ProveDog.ProveDog.Vendor.Scott1964` (vendored third-party proofs keep their original namespaces).

Modifications (Apache-2.0 s.4(b)), each stated in the file's own header:
- imports rewritten from `Scott1964.MeasurementStructures.*` to
  `ProveDog.ProveDog.Vendor.Scott1964.MeasurementStructures.*`, and every import made `public import`;
- each file made a Lean module for the release's module system (Lean and Mathlib v4.36.0): a `module` line before
  the imports and an `@[expose] public section` before the namespace, so every declaration and every definition
  body stays visible to importers, as in the upstream non-module files;
- an attribution header prepended;
- `LinearInequalities/Rationalization.lean` only: two Mathlib imports added
  (`Mathlib.Algebra.Order.BigOperators.Ring.Finset`, `Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`),
  marked `-- PORT:` in place. As a module the file no longer saw `Finset.prod_pos` through its other imports (Lean v4.36,
  2026-12-14: "Unknown constant `Finset.prod_pos`" at l.216);
- `LinearInequalities/ScottTheorems.lean` only, in `scott_theorem_1_1`: the subset argument
  `fun _ hx ↦ hx.1` passed to `finite_strict_separation` is wrapped as `by exact fun _ hx ↦ hx.1`, marked
  `-- PORT:` in place. Lean v4.36 elaborated the lambda before `.mp hcancel` fixed the set (Lean v4.36, 2026-12-14:
  "Invalid projection" at l.172); the tactic block defers it, and the term it produces is the same;
- `Differences/Pair.lean` only, in `PairPermutation.transitive`: the bijectivity of `![1, 2, 0]` on `Fin 3` is
  decided by `decide +kernel` instead of `native_decide`, marked `-- PORT:` in place (Lean v4.36, 2026-12-14:
  "Invalid `meta` definition ... `Fintype.decidableBijectiveFintype` is not accessible here" at l.131). The lemma is
  outside `theorem_3_1`'s closure; the change removes `Lean.ofReduceBool` from its footprint and adds no axiom.
No declaration or statement is changed; the proofs change only by the two proof ports above (ScottTheorems, Pair);
the Rationalization imports change no proof. Namespaces are unchanged (`Scott1964.MeasurementStructures...`).
The upstream sha256 below are those of the unmodified upstream files.

| file | upstream sha256 |
|---|---|
| `MeasurementStructures/FinHead.lean` | `a4dbf044152ff1e88bfb1eeb40d63d88ee3cee8640513b6c4f78f155c42b0032` |
| `MeasurementStructures/LinearInequalities/Definitions.lean` | `5d0c0883feb7f590f985232341044e176384444fd7670f8a9d9e3adbce345080` |
| `MeasurementStructures/LinearInequalities/Separation.lean` | `907f70593a61710595027fe4c6123980776b5de3e46f30abb30da9b756fdc3fc` |
| `MeasurementStructures/LinearInequalities/Rationalization.lean` | `ca27b993a9df7d2360dfaa59e59fa25ef00f662aa3bbcd8eae6ffe3257742386` |
| `MeasurementStructures/LinearInequalities/Sequences.lean` | `3b979600da846fde89719be21e0202173d2c87e6f0464a43845f4a9f909bfdc5` |
| `MeasurementStructures/LinearInequalities/ScottTheorems.lean` | `0436445c25212cba80bca5c289f2a3174e2b0fe6458ee5f75c1538760d99bb06` |
| `MeasurementStructures/Differences/Pair.lean` | `4e5f9296d261b78d625ec6d5ae322d92b07d1e45e074623700c183844354d74a` |
