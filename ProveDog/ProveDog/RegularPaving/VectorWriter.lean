/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.ProveDog.RegularPaving.NumbersVectorSpec

/-!
# The Lean vector writer of the L1MDE spines, golden-checked on L0

Map home: ProveDog.ProveDog.RegularPaving.Numbers (its vectors' writer). From L1 up, Lean C is the reference that constructs the objects and writes the vectors. A CHECK, not a proof, as NumbersVectors is: it holds no theorem, no root imports it,
and it is built only by name, `ias.lean.run [run, --sha, S, --target, ProveDog.ProveDog.RegularPaving.VectorWriter]`,
which ships the vectors beside `provedog/release`.

THE GOLDEN: first the renderer's canaries (the escapes the L0 files never exercise: a
quote, a backslash, a control, DEL, a BMP character, an astral one; key sorting, a duplicate key, the integer bound);
then, for each of the seven files of `spark/l1mde-reference/vectors/L0/` (written by the Haskell reference), every
case's input is decoded into the twin's values (`ProveDogDefs.ProveDog.RegularPaving.Numbers`) and encoded again by the
writer, its outcome is computed by the twin (an output, or a refusal with its kind and its `renderNumRefusal` detail),
the file's header is the writer's own (Spec.hs `vectorFiles`), and the rendered file must equal the committed bytes. The
first difference throws, naming the file and the offset with both texts there, so the build, and the run, fail.

Since the split the writer
itself (the canonical JSON, the encoders, the golden, the guard and the modes) is the harness's
(ProveDog.ProveDog.Vectors.Harness), and L0's seven files are L0's table (NumbersVectorSpec). This module is the
golden's one `#eval`; the exe (`provedog/release/VectorWriter.lean`) imports the table, not this module, so building
the exe needs no committed file.
-/

namespace ProveDog.RegularPaving.Numbers.VectorWriter

open ProveDog.Vectors.Harness ProveDog.RegularPaving.Numbers.VectorSpec

#eval golden l0Level

end ProveDog.RegularPaving.Numbers.VectorWriter
