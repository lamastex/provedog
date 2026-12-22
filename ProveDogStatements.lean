/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
import ProveDogStatements.Mathlib.LinearAlgebra.Matrix.Stochastic
import ProveDogStatements.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
import ProveDogStatements.Mathlib.Order.Antisymmetrization
import ProveDogStatements.Mathlib.Combinatorics.Quiver.ConnectedComponent

/-!
# ProveDogStatements

The root of the ProveDogStatements layer (three layers): each theorem with a `sorry` body, the
comparator's challenge side. Not a default target and outside `lake check` (`sorryAx` is not a
standard axiom); built only by name, to show every frozen statement elaborates. Never imported
with the proof layer.
-/
