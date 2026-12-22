/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.RegularPaving.NumbersVectorSpec

/-!
# L0 of the L1MDE spines: the shared vectors, checked by `#eval` against the computable twin

Map home: ProveDog.ProveDog.RegularPaving.Numbers (its vectors' check). A CHECK, not a proof: it holds no theorem, no
root imports it (so `lake build`, `lake check` and the student package never build it), and it is built only by name,
`ias.lean.run [run, --sha, S, --target, ProveDog.ProveDog.RegularPaving.NumbersVectors]`, which ships the vectors
beside `provedog/release`. `#eval` is a compiled test, a
Scala spec's trust level.

It reads ALL SEVEN files of `spark/l1mde-reference/vectors/L0/` (written by the Haskell reference, the format of
`vectors/README.md`) through L0's table (`NumbersVectorSpec.l0Level`), rebuilds each case's input, runs the twin of
layer C (`ProveDogDefs.ProveDog.RegularPaving.Numbers`) on it, and compares ONLY the exact fields the file names: an
output, or a refusal's kind (its constructor), never its detail. The first mismatch throws, so the build, and the run,
fail. Every input is read strictly: a dyadic in its canonical form (`Dyadic.Canonical`), a decimal in its canonical
form (no leading zero, no `-0`, vectors/README.md), a rational in lowest terms, an input box through `mkRootBox`, a case
with exactly one of `output` and `refusal`; and every file's `format`, `level`, `exact` and `close` must be the ones
this check compares, and its case count the one the committed set pins (vectors/README.md, as L0VectorsSpec pins it),
so a change of the vectors' shape or size fails here rather than passing unread.
The check's teeth: every case is checked again with its outcome replaced by a refusal of a kind the twin never gives,
and every output case once for EACH of its exact fields, that field alone changed to another valid value; each
mutation must be caught AS A MISMATCH (a read error is never a catch), or the run fails ("NO TEETH").

Since the split the readers, the
outcomes, the teeth and the file check are the harness's (ProveDog.ProveDog.Vectors.Harness) and the files' cases
L0's table's; this module is the check's one `#eval`, its line listing the files in the table's order (Spec.hs
`vectorFiles`').
-/

namespace ProveDog.RegularPaving.Numbers.Vectors

open ProveDog.Vectors.Harness ProveDog.RegularPaving.Numbers.VectorSpec

#eval checkLevel l0Level

end ProveDog.RegularPaving.Numbers.Vectors
