/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
-- Root of ProveDogDefsJRSSB: one import per module, listed level by level.
import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
import ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi
import ProveDogDefs.ProveDog.RegularPaving.Aspect
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.LemRounds
import ProveDogDefs.ProveDog.RegularPaving.Labels
import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
import ProveDogDefs.ProveDog.DecisionTheory.VC.Inequality
import ProveDogDefs.ProveDog.RegularPaving.CountMap
import ProveDogDefs.ProveDog.RegularPaving.Locate
import ProveDogDefs.ProveDog.RegularPaving.Numbers
import ProveDogDefs.ProveDog.RegularPaving.NeighbourLabels
import ProveDogDefs.ProveDog.RegularPaving.CountTables
import ProveDogDefs.ProveDog.RegularPaving.Pavings
import ProveDogDefs.ProveDog.RegularPaving.Thresholds
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeRun
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBQueue
import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.Oracle
import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
import ProveDogDefs.ProveDog.RegularPaving.PavingCount
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTail
import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Raise
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.FindSubtree
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GapRounds
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaMean
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
import ProveDogDefs.ProveDog.RegularPaving.Union
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Stream
import ProveDogDefs.ProveDog.RegularPaving.Canonical
import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDeltaTheorem
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.StreamCounts
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PathRefine
import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.BottomUp
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.GDepthFinite
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCConditions
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCTheorem
import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcLemma
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ExactTheorem
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSCIntegral
import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
import ProveDogDefs.ProveDog.RegularPaving.Cube
import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorMergeNoG
import ProveDogDefs.ProveDog.DecisionTheory.VC.CoarsenEvery
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CorCoarsenEvery
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBInfinite
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ConsistencyCube

/-!
# ProveDogDefs.ProveDog.DecisionTheory / RegularPaving (JRSSB root)

The JRSSB layer of the Defs sub-library, gathered one import per module: the regular-paving
definitions (labels, count maps, thresholds, sparse unions) and the decision-theory/VC definitions
(Hoeffding, VC classes, the L1 minimum-distance estimator) behind the paper's closure.
-/
