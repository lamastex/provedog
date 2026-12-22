/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
-- Root of ProveDogStatementsJRSSB: one import per module, listed level by level.
import ProveDogStatements.ProveDog.DecisionTheory.L1MDERate
import ProveDogStatements.ProveDog.DecisionTheory.ScheffeFinite
import ProveDogStatements.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
import ProveDogStatements.ProveDog.DecisionTheory.VC.SignCube
import ProveDogStatements.ProveDog.DecisionTheory.VC.Trace
import ProveDogStatements.Mathlib.MeasureTheory.Constructions.Pi
import ProveDogStatements.Mathlib.MeasureTheory.Measure.Prod
import ProveDogStatements.Mathlib.Probability.Moments.SubGaussian
import ProveDogStatements.ProveDog.RegularPaving.Aspect
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.LemRounds
import ProveDogStatements.ProveDog.RegularPaving.Labels
import ProveDogStatements.ProveDog.DecisionTheory.MinDistance
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSC
import ProveDogStatements.ProveDog.RegularPaving.PropBlock
import ProveDogStatements.ProveDog.DecisionTheory.VC.Inequality
import ProveDogStatements.ProveDog.RegularPaving.CountMap
import ProveDogStatements.ProveDog.RegularPaving.Locate
import ProveDogStatements.ProveDog.RegularPaving.Numbers
import ProveDogStatements.ProveDog.RegularPaving.NeighbourLabels
import ProveDogStatements.ProveDog.RegularPaving.CountTables
import ProveDogStatements.ProveDog.RegularPaving.Pavings
import ProveDogStatements.ProveDog.RegularPaving.Thresholds
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeRun
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBQueue
import ProveDogStatements.ProveDog.DecisionTheory.MinDistance.Oracle
import ProveDogStatements.ProveDog.RegularPaving.CellIntegral
import ProveDogStatements.ProveDog.DecisionTheory.MinDistance.OracleDensity
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Scan
import ProveDogStatements.ProveDog.RegularPaving.ThresholdPaving
import ProveDogStatements.ProveDog.DecisionTheory.VC.LugosiNobel
import ProveDogStatements.ProveDog.DecisionTheory.VC.GlivenkoCantelli
import ProveDogStatements.ProveDog.RegularPaving.PavingCount
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDelta
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeWalk
import ProveDogStatements.ProveDog.DecisionTheory.VC.Summability
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
import ProveDogStatements.ProveDog.DecisionTheory.VC.EmpiricalSLLN
import ProveDogStatements.ProveDog.RegularPaving.SparseUnion
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Exact
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Raise
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoG
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.FindSubtree
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GapRounds
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Pipeline
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
import ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramDev
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Depth
import ProveDogStatements.ProveDog.RegularPaving.Union
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RangeSafe
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcPath
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Stream
import ProveDogStatements.ProveDog.RegularPaving.Canonical
import ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramOp
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GDepthBound
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Backtrack
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.StreamCounts
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PQThreshold
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ThmExact
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.PathRefine
import ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramApprox
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ChainFree
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.BottomUp
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RoundsLemma
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEB
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBFrame
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GDepthFinite
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCConditions
import ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramDensity
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
import ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramConsistency
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcLemma
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ExactTheorem
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSCIntegral
import ProveDogStatements.ProveDog.DecisionTheory.VC.Coarsen
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts
import ProveDogStatements.ProveDog.RegularPaving.Cube
import ProveDogStatements.ProveDog.DecisionTheory.VC.CorCoarsen
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CorMergeNoG
import ProveDogStatements.ProveDog.DecisionTheory.VC.CoarsenEvery
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Consistency
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBLemma
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.MergeLemma
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.SEBInfinite
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
import ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyCube

/-!
# ProveDogStatements.ProveDog.DecisionTheory / RegularPaving (JRSSB root)

The JRSSB layer of the Statements sub-library, gathered one import per module: each theorem of the
regular-paving and decision-theory/VC (L1 minimum-distance estimation) results stated with a `sorry`
body, the comparator's challenge side of the paper's closure.
-/
