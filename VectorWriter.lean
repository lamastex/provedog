/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.RegularPaving.NumbersVectorSpec
import ProveDog.ProveDog.Vectors.L1VectorSpec

/-!
# `vectorwriter`: the compiled Lean vector writer of the L1MDE spines

The `[[lean_exe]]` of the L1MDE spines' vector writer. `lake exe vectorwriter <out>` runs it
(`lake exe <name> /out`), writes every level of its table under `<out>/<level>/`, each level in
the mode its committed set gives: every
file required byte-equal to its committed one when all are committed (L0's seven, re-rendered from the Haskell-written
files), written as the level's first landing when none is, a half-committed level refused. It is run with the vectors
beside `provedog/release`, as `ias.lean.run` ships them; its files come back through the run's `out/`.

The table: L0 (NumbersVectorSpec); L1 (Vectors.L1VectorSpec, written in `first` mode until its files land); each
level from L1 up adds its own spec module's `LevelSpec` here.
-/

open ProveDog.Vectors.Harness in
/-- `vectorwriter <out>`: write every level under `<out>/<level>/`; exit 0 written, 1 a failure (named on stderr),
2 usage. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
      try
        writeLevels out [ProveDog.RegularPaving.Numbers.VectorSpec.l0Level, ProveDog.Vectors.L1VectorSpec.l1Level]
        pure 0
      catch e =>
        IO.eprintln s!"vectorwriter: {e}"
        pure 1
  | _ =>
      IO.eprintln ("usage: lake exe vectorwriter <out dir>: writes <out dir>/<level>/<name>.json for every level of "
        ++ "the table, each guarded against its committed files, or written as its first landing")
      pure 2
