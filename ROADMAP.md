# ProveDog roadmap

ProveDog is a Lean 4 library of machine-checked mathematics on Mathlib, built in three layers: definitions
(`ProveDogDefs`), statements (`ProveDogStatements`, every theorem stated with a `sorry` body) and proofs (`ProveDog`).
Downstream projects require it from Lake at a pinned tag and never copy its proofs; SparkDensityTree is the first.

## Where it stands (v0.1.0)

- Lean v4.36.0 and Mathlib, pinned in `lake-manifest.json`.
- 1,591 of 1,675 statements proved; the other 84 are listed in `README.md` as open.
- Areas: regular pavings and their exact arithmetic; count tables, merges and pavings; the L1 minimum-distance
  estimator; VC classes, Glivenko-Cantelli and histogram consistency; PRAM and abstract-machine cost models
  (Brent's scheduling bound); the certified core of the IAS Book; extensions to Mathlib under `ProveDog/Mathlib`.
- Parts are work in progress and may change between releases. Each release is a tag, with a matching Docker image
  in which the library is already built.

## Contributions welcome

1. **Prove an open statement.** Each one in `README.md` names its module; its statement is in the Statements layer.
   One statement and its proof per pull request.
2. **Document.** About 500 theorems have no docstring yet; Mathlib's `docBlame` linter lists them.
3. **Mathlib conventions.** Names, line lengths and long files to Mathlib's style, checked by Mathlib's own linters.
4. **Upstream to Mathlib.** The modules under `ProveDog/Mathlib` are candidates for Mathlib pull requests.
5. **Use it.** Require ProveDog from your own Lake project at a tag, and report what is missing.

## Next releases

- More of the results behind the L1 minimum-distance estimation paper and the SparkDensityTree code.
- The IAS Book's machine-checked core completed, released in stages.
- The proofs behind the ScaDaMaLe and ScaSCatBiT books.
- Mathlib's linters clean on every release.

See `CONTRIBUTING.md` for how to submit.
