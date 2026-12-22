# AGENTS.md

Guidance for coding agents (and people) working in this repository.

## Build

- Lean `v4.36.0` (`lean-toolchain`), Mathlib pinned in `lake-manifest.json`.
- `lake exe cache get`, then `lake build` (the proofs), `lake build ProveDogStatements` (the statements),
  `lake build ProveDogJRSSB`, `lake build ProveDogIAS`.
- `lake exe vectorwriter <out dir>` writes the shared test vectors that downstream code (SparkDensityTree) must
  reproduce byte for byte.

## Rules

- Three layers: definitions (`ProveDogDefs`), statements (`ProveDogStatements`: each theorem with a `sorry` body, by
  design) and proofs (`ProveDog`). A new result is stated in its Statements module and proved under the same name in
  its proof module; the statement and the proof agree exactly.
- No `sorry`, no new axiom and no `native_decide` in the proof libraries.
- Follow Mathlib's style and naming; every definition and theorem has a docstring; every file starts with the project
  header (`Copyright (c) 2026 The ProveDog Authors`) and a module docstring.
- Changing a definition that a downstream vector depends on changes the vectors: regenerate them and say so.
- An agent is a tool, never an author. The person you work for is the author: they review the work, sign off every
  commit (`git commit -s`, the DCO) and open the pull request. Never add a `Signed-off-by` line or any line crediting
  a tool or its provider (in commits, file headers or `AUTHORS`), and never commit, open pull requests, file issues or
  post comments on your own. See "Authorship and the use of tools" in `CONTRIBUTING.md`.

## Using ProveDog from another project

Require it from Lake at a tag, never copy its files:

```toml
[[require]]
name = "provedog"
git = "https://git.vake.works/lamastex/provedog"
rev = "v0.1.0"
```

See `ROADMAP.md` for open work and `CONTRIBUTING.md` for how to submit.
