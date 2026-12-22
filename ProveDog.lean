/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDog.Mathlib.Order.Antisymmetrization
import ProveDog.Mathlib.Combinatorics.Quiver.ConnectedComponent
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BMLSPar
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.GovernedWorkDepth
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TreeReduce
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Greedy
import ProveDog.ProveDog.AMM.PRAM.AsymptoticEfficiency.Space.Live
import ProveDog.ProveDog.Probability.FiniteMarkovChain.BirthDeathStationary
import ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# ProveDog

The ProveDog root module: it imports the core release set, the order-theory and graph slice
(`Order.Antisymmetrization`, which merges condensation and controlled unichains;
`Combinatorics.Quiver.ConnectedComponent`; `LinearAlgebra.Matrix.Stochastic`) and the AMM/PRAM
cost-model rung (`Time.Schedule`, `Time.TreeReduce`, `Time.Greedy`, `Space.Live`, and the
levelled-schedule results).
-/
