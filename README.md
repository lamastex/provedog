# ProveDog

ProveDog is a library of machine-checked mathematics in Lean 4, built on Mathlib. It proves the results that
statistical and distributed software relies on, so that code can be checked against theorems instead of only
against itself.

## What it is for

- **Trustworthy statistical computing.** The exact arithmetic of regular pavings (dyadic numbers, cell labels,
  counts, merges, threshold pavings) and the L1 minimum-distance estimator behind it are proved here. The library
  [SparkDensityTree](https://git.vake.works/lamastex/SparkDensityTree) depends on ProveDog for its proofs.
- **Code that agrees with its proofs.** ProveDog's executable Lean code writes shared test vectors; implementations
  in other languages (Scala on Apache Spark, Haskell) must reproduce them byte for byte, so a passing test means
  agreement with what is proved.
- **Reasoning about parallel cost.** Work, depth and time bounds for parallel schedules, including Brent's theorem,
  give proved cost models for distributed algorithms.
- **Learning and teaching.** Every theorem is stated apart from its proof, so a reader can see exactly what is
  claimed, and the open statements are ready-made exercises and contributions.

## Why machine-checked

A machine-checked proof leaves no gap a reviewer could miss: Lean checks every step down to its axioms. For software
that decides things from data, that turns "the method is correct" from a claim in a paper into a checked fact the code
is tested against. ProveDog keeps each statement apart from its proof (three layers, below), so the claims can be read
and audited without reading the proofs.

## The books

ProveDog is introduced and motivated in the book
**[ScaDaMaLe: Scalable Data Science and Distributed Machine Learning](https://vake.works/books/ScaDaMaLe/)**, the main
reference for this library: there, the costs of distributed algorithms are stated against proved cost models, and
the proofs live here.

ProveDog also holds the machine-checked results of:

- [ScaSCatBiT: Scalable Sparse Catalan Binary Trees for Reliable, Statistical and Distributed Computing](https://vake.works/books/ScaSCatBiT/):
  regular pavings, the L1 minimum-distance estimator and its distributed computation.
- [The IAS Book](https://vake.works/books/ias/): its certified core (`ProveDogDefsIAS`, `ProveDogStatementsIAS`,
  `ProveDogIAS`).

## Status and stability

ProveDog is released early and openly. Parts of it are works in progress and are expected to
change in later releases as they are refined: statements may be generalised or renamed, proofs
restructured, modules reorganised. The statements that are stated but not yet proved are listed
below ("open: stated, not yet proved"). If you depend on ProveDog, pin a tag (for example
`v0.1.0`) in your downstream project, and read the release notes before moving to a newer tag.
Contributions, including proofs for the open statements, are welcome.

## What it covers

- **Regular pavings** (`RegularPaving/`): dyadic numbers and addresses, labels and locate, count
  tables and count maps, cells, thresholds, sparse and threshold unions, cell integrals, and the
  neighbour-label geometry used to merge adjacent cells.
- **Parallel cost models** (`AMM/PRAM/`): asymptotic work/depth/time bounds for a bulk-synchronous
  PRAM schedule, Brent's theorem on levels, governed work-depth, tree reduction, and a greedy
  scheduler.
- **Decision theory** (`DecisionTheory/`): the L1-MDE (L1 minimum-distance estimation) merge and
  search machinery (schedules, rounds, path refinement, consistency, exactness), VC-type empirical
  process bounds (Glivenko-Cantelli, Hoeffding, histogram deviation and density bounds, Scheffe's
  theorem), and minimum-distance oracle density results.
- **A finite Markov chain result** (`Probability/FiniteMarkovChain/`): a stationary-distribution
  bound for a birth-death chain.
- **IAS formal modules** (`IAS/`): small formal models (an append-only decision/event journal and
  its sigma-discipline, agents and commons, a write-through operator, key rotation) used as worked
  examples of the proof style; they are not required to use the regular-paving or cost-model code.
- **Mathlib extensions** (`Mathlib/`): a handful of lemmas that extend Mathlib itself - strongly
  connected components and their condensation, a new connected-component file for quivers,
  doubly-stochastic matrices, a product-measure lemma, and a sub-Gaussian moment bound - stated and
  proved against the pinned Mathlib so they can be upstreamed independently of ProveDog.
- **Vendored measurement-structures library** (`Vendor/Scott1964/`): Scott's 1964 measurement
  structures and linear-inequality theorems, vendored and re-rooted as a release module (see
  `NOTICE` for its upstream licence and attribution).
- **Independent formalisations and their equivalence** (`ProveDogIndependent/`,
  `ProveDogEquiv/`): a second, independent formalisation of a subset of the statements (written
  from the prose only), and proofs that it is equivalent to ProveDog's own statements - a
  cross-check on the formalisation itself.
- **The vector writer** (`VectorWriter.lean`, the `vectorwriter` executable): a small compiled tool
  that renders the project's shared numeric test vectors to disk, checked byte-for-byte against
  the committed copies.

## The three layers

Every area above is organised in up to three parallel layers, named after their module-name
prefix:

- **Defs** - definitions only, trusted, imported by both of the other layers; it proves nothing.
- **Statements** - every theorem of the matching proof module, restated with the same name and
  signature and an unproved (`sorry`) body; this is the "challenge" side used to check that the
  proof module proves exactly what was claimed. It is not built by the default target.
- **ProveDog** (the proofs) - the actual proofs, checked by `lake build` / `lake check`. No `sorry`
  lands here.

## Open statements

The following statements are frozen in the Statements layer with no matching proof yet in the
proof layer - open: stated, not yet proved; contributions welcome. (84 statements, across 16
modules; see "Status and stability" above.)

- `RegularPaving.Numbers`: `mkDyadic_of_canonical`, `canonical_eq_iff`, `dyadicToRat_mulD`,
  `addD_canonical`, `negD_canonical`, `subD_canonical`, `mulD_canonical`, `le_iff_dyadicToRat`,
  `lt_iff_dyadicToRat`, `bitLengthNat_eq_size`, `rationalToDyadic_eq_some_iff`, `ulpExp_zero`,
  `ulpExp_error`, `ulpExp_spec`, `mkHeapCode_error`, `rootBoxR_shape`, `dfn_rootBoxR`,
  `about_rootBoxR_zeroWidth`, `lem_rootBoxR_i`, `lem_rootBoxR_ii`, `lem_rootBoxR_ii_box`,
  `dfn_rootBoxRPlus`, `rootBoxRPlus_spec`, `rootBoxRPlus_box`, `rootBoxR_hull_halfOpen`,
  `rootBoxRPlus_hull_halfOpen`, `rootCentred_spec`, `rootCentred_hull`, `cellBox_root`,
  `labelAt_mem`, `labelAt_ancestor` (31)
- `RegularPaving.NeighbourLabels`: `widths_eq_cellWidth`, `box_fst_eq_aspect`,
  `mem_cell_iff_aspect`, `prop_neighbourLabels_i`, `prop_neighbourLabels_ii_cell`,
  `prop_neighbourLabels_iii`, `prop_neighbourLabels_iv`, `prop_neighbourLabels_iv_radius` (8)
- `DecisionTheory.L1MDE.MergeRun`: `meet_enc`, `countW_enc`, `byLeftEnd_eq_of_perm`,
  `byLeftEnd_enc`, `isAntichainSorted_enc`, `inOrder_enc`, `walk_nil`, `walk_enc`,
  `walk_error_count`, `walk_error_depth`, `walk_error_order`, `walk_error_cases`,
  `walk_outputs_canonical`, `driver_error_antichain`, `driver_error_cases`, `driver_enc`,
  `localThenDriver_error_cases`, `thresholdLeaves_canonical`, `thresholdLeaves_enc`,
  `lem_merge_i`, `lem_merge_ii` (21)
- `DecisionTheory.L1MDE.CorCoarsenEvery`: `cor_coarsenEvery_threshold`, `cor_coarsenEvery_merge`,
  `cor_coarsenEvery_unitDepth_cube`, `cor_coarsenEvery_unitDepth_powTwo` (4)
- `DecisionTheory.VC.CoarsenEvery`: `thm_coarsenEvery` (1)
- `IAS.Act`: `mem_alphabet_iff`, `isActAssignment_abstain` (2)
- `IAS.Agent`: `kinds_law`, `exists_agent_nonempty_being` (2)
- `IAS.Commons`: `exists_commons_no_operator`, `eq_of_tuple_eq` (2)
- `IAS.CommonsContinuing`: `sat_union`, `sat_empty` (2)
- `IAS.KeyEventLog`: `keyEventLog_append`, `ident_stable_currentKey_moves` (2)
- `IAS.Reproduction`: `seed_eq_of_restricted_eq`, `exists_isReproduction_arity_one` (2)
- `IAS.RitualEnforce`: `not_onboardingPrefix_of_constructive_head` (1)
- `IAS.SigmaJournaling`: `sigmaJournaling_iff_recorded` (1)
- `IAS.SubsetPrivateMemory`: `permitted_atomic_iff` (1)
- `IAS.SubstrateStructure`: `pres_injective`, `clusterView_factors_through_byte` (2)
- `IAS.WriteThroughOperator`: `foldl_writeStep_eq_foldl_agentChain`, `holds_last_of_isWriteThrough` (2)

Every other statement frozen in the Statements layer has a matching proof in the proof layer.

## Toolchain

Lean `leanprover/lean4:v4.36.0` (see `lean-toolchain`), Mathlib pinned at commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lakefile.toml` / `lake-manifest.json`).

## Build

```sh
lake exe cache get
lake build
```

## Use the ready-built image

A container image on Docker Hub holds Lean v4.36.0, Mathlib at the pinned commit and this release with its libraries
already compiled, so nothing needs to be downloaded or built before you start:

```sh
docker pull lamastex/provedog:v0.1.0
docker run --rm -it lamastex/provedog:v0.1.0 lake build      # completes at once: everything is built
docker run --rm -it lamastex/provedog:v0.1.0 bash             # explore the sources in /work
```

To pin the exact image, pull it by its digest:
`docker pull lamastex/provedog@sha256:a02e2c231ef620ae33d6b8874b6fbc7f59350f206e7f3348004682c34e7dff69`.

Use it as the base of your own image and work in `/work`:

```dockerfile
FROM lamastex/provedog:v0.1.0
COPY MyProofs.lean /work/
```

The image is built from the `Dockerfile` in this repository, so it can be checked and rebuilt by anyone. It takes the
Lean toolchain and Mathlib's compiled packages from a public toolchain image pinned by digest, copies this
repository's files by name, and builds every library offline. To rebuild it from a checkout of the tag:

```sh
docker build --build-arg REVISION=$(git rev-parse HEAD) -t provedog:v0.1.0 .
```

The libraries `ProveDogIndependent` and `ProveDogEquiv` are not built in the image: v0.1.0 has no root file for
either, so neither builds by name. This will be fixed in a later release.

## Using ProveDog from another project

```toml
require provedog from git "https://git.vake.works/lamastex/provedog" @ "v0.1.0"
```

## Contributing

See `CONTRIBUTING.md`. Every commit must carry a Developer Certificate of Origin sign-off
(`git commit -s`).

## Licence

Apache License, Version 2.0. See `LICENSE`, `NOTICE` and `AUTHORS`.

## Citation

See `CITATION.cff`.
