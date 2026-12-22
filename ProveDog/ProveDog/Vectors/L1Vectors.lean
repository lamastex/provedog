/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.Vectors.L1VectorSpec

/-!
# L1 of the L1MDE spines: the shared vectors, checked by `#eval` against the computable layer C

Map home: ProveDog.ProveDog.Vectors.L1Vectors (L1's vectors' check, beside L1's table Vectors.L1VectorSpec). A CHECK,
not a proof: it holds no theorem, no root imports it (so `lake build`, `lake check` and the student package never build
it), and it is built only by name, `ias.lean.run [run, --sha, S, --target, ProveDog.ProveDog.Vectors.L1Vectors]`,
which ships the vectors beside `provedog/release`. `#eval`
is a compiled test, a Scala spec's trust level.

It reads ALL FIVE files of `spark/l1mde-reference/vectors/L1/` (count-tables, pavings, thresholds, merge, seb; written
by the Lean writer exe `vectorwriter` in its first mode, from L1's table: from L1 up Lean C is the reference) through L1's table (`L1VectorSpec.l1Level`), rebuilds each case's input, runs layer C
(RegularPaving's CountTables, Pavings, Thresholds; DecisionTheory.L1MDE's MergeRun, SEBQueue) on it, and compares ONLY
the exact fields the file names: an output, or a refusal's kind (`L1Refusal`'s constructor), never its detail. The first
mismatch throws, so the build, and the run, fail. Every input is read strictly (a decimal in its canonical form, a heap
code at least `1`, a case with exactly one of `output` and `refusal`), and every file's `format`, `level`, `exact` and
`close` must be the ones this check compares, and its case count the one the table pins, so a change of the vectors'
shape or size fails here rather than passing unread.
The check's teeth: every case is checked again with its outcome replaced by a refusal of a kind C never gives, and
every output case once for EACH of its exact fields, that field alone changed to another valid value; each mutation
must be caught AS A MISMATCH (a read error is never a catch), or the run fails ("NO TEETH").

The readers, the outcomes, the teeth and the file check are the harness's (ProveDog.ProveDog.Vectors.Harness), the
files' cases L1's table's; this module is the check's one `#eval`. That the committed files are byte-equal to the Lean
writer's is the exe's guard mode, not this check's.
-/

namespace ProveDog.Vectors.L1Vectors

open ProveDog.Vectors.Harness ProveDog.Vectors.L1VectorSpec

#eval checkLevel l1Level

end ProveDog.Vectors.L1Vectors
