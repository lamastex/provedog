/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
-- Root of ProveDogJRSSB, the proof layer of the L1-MDE paper's closure: one import per proved module, listed level by level.
import ProveDog.ProveDog.RegularPaving.Numbers
import ProveDog.ProveDog.RegularPaving.NeighbourLabels
import ProveDog.ProveDog.RegularPaving.Labels
import ProveDog.ProveDog.RegularPaving.CountMap
import ProveDog.ProveDog.RegularPaving.ThresholdPaving
import ProveDog.ProveDog.RegularPaving.CountTables
import ProveDog.ProveDog.RegularPaving.Thresholds
import ProveDog.ProveDog.RegularPaving.SparseUnion
import ProveDog.ProveDog.RegularPaving.Union
import ProveDog.ProveDog.RegularPaving.Pavings
import ProveDog.ProveDog.RegularPaving.PropBlock
import ProveDog.ProveDog.RegularPaving.Canonical
import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
import ProveDog.ProveDog.DecisionTheory.L1MDE.SEB
import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBFrame
import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBQueue
import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC
import ProveDog.ProveDog.DecisionTheory.L1MDE.BottomUp
import ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline
import ProveDog.ProveDog.DecisionTheory.L1MDE.FindSubtree
import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma
import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
import ProveDog.ProveDog.DecisionTheory.L1MDE.Raise
import ProveDog.ProveDog.DecisionTheory.L1MDE.Scan
import ProveDog.ProveDog.DecisionTheory.L1MDE.Stream
import ProveDog.ProveDog.DecisionTheory.L1MDE.PathRefine
import ProveDog.ProveDog.DecisionTheory.L1MDE.StreamCounts
import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCConditions
import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma
import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeLemma
import ProveDog.ProveDog.DecisionTheory.L1MDERate
import ProveDog.ProveDog.DecisionTheory.ScheffeFinite
import ProveDog.ProveDog.DecisionTheory.MinDistance
import ProveDog.ProveDog.DecisionTheory.MinDistance.Oracle
import ProveDog.ProveDog.DecisionTheory.L1MDE.Depth
import ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthBound
import ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthFinite
import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDelta
import ProveDog.ProveDog.DecisionTheory.L1MDE.ChainFree
import ProveDog.Mathlib.MeasureTheory.Constructions.Pi
import ProveDog.Mathlib.MeasureTheory.Measure.Prod
import ProveDog.ProveDog.DecisionTheory.VC.Trace
import ProveDog.ProveDog.DecisionTheory.VC.SignCube
import ProveDog.Mathlib.Probability.Moments.SubGaussian
import ProveDog.ProveDog.DecisionTheory.L1MDE.LemRounds
import ProveDog.ProveDog.RegularPaving.Aspect
import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
import ProveDog.ProveDog.RegularPaving.Cube
import ProveDog.ProveDog.RegularPaving.Locate
import ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack
import ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath
import ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity
import ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe
import ProveDog.ProveDog.RegularPaving.PavingCount
import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
import ProveDog.ProveDog.RegularPaving.CellIntegral
import ProveDog.ProveDog.DecisionTheory.L1MDE.GapRounds
import ProveDog.ProveDog.DecisionTheory.VC.Inequality
import ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact
import ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem
import ProveDog.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts
import ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel
import ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli
import ProveDog.ProveDog.DecisionTheory.VC.Summability
import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN
import ProveDog.ProveDog.DecisionTheory.VC.HistogramDev
import ProveDog.ProveDog.DecisionTheory.VC.HistogramOp
import ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox
import ProveDog.ProveDog.DecisionTheory.VC.HistogramDensity
import ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency
import ProveDog.ProveDog.DecisionTheory.VC.Coarsen
import ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen
import ProveDog.ProveDog.DecisionTheory.L1MDE.CorMergeNoG
import ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency
import ProveDog.ProveDog.DecisionTheory.L1MDE.SEBInfinite
import ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
import ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyCube
import ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma
import ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
import ProveDog.ProveDog.DecisionTheory.L1MDE.DSSCIntegral
import ProveDog.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
import ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma
import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedTheorem

/-!
# ProveDog.ProveDog (JRSSB root)

The proof layer of the L1-MDE paper's closure, gathered one import per proved module: the
regular-paving results (labels, count maps, thresholds, sparse unions) and the decision-theory/VC
results (Hoeffding, Glivenko-Cantelli, histogram deviations, the SEB queue, merge and consistency
theorems) behind the L1 minimum-distance estimation rate.
-/
