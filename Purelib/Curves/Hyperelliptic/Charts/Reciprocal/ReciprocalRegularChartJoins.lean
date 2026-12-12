module
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartJoinedFans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRegularChartEdges
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedChartTrace
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Path.JoinedTrace
import Purelib.Topology.Polygon.Stokes

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartJoinedFans

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedChartTrace

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRegularChartEdges

@[expose] public section

/-! Exact joining-area cancellation for the even reciprocal chart. The
actual common-cover owner joins identify physical endpoints, not root reads. -/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRegularChartJoins

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels (Data)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover (CommonCover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank (ChartRequest junctionLeft junctionRight)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank.ChartRequest (Evaluation)

variable {genus count otherCount depth floor index : Nat} {curve : HyperellipticCurve
  genus}
  {differential other : Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent}
  {otherPatch : PreparedPatch
    (recastCenteredEdge other parent)}
  {data : Data patch count} {otherData :
    Data otherPatch otherCount}
  {cover : Cover data} {otherCover :
    Cover otherData}
  {regular : RegularBounds.Data cap} {common :
    CommonCover cover otherCover}
  {target : Coordinate} {request :
    ChartRequest regular common depth target floor}
  (evaluated : Evaluation request
    index)

/-- Every actual original common-interval joining area vanishes in the unramified reciprocal chart.

The retained physical endpoint owner identification supplies the cancellation without identifying independently sampled
roots. -/
theorem regular_connector_zero (unramified : HyperellipticReciprocal.originOrder curve = 0)
    (i : Fin (common.intervals.length - 1)) :
    FanBankRequest.ConnectorArea
      (evaluated := evaluated) i = 0 := by
  let left := evaluated.entries.get (junctionLeft common i)
  let right := evaluated.entries.get (junctionRight common i)
  exact Evaluation.regular_join_area
    (left.evaluated.chart.retained.area.evaluated.readings.get
    (Fin.last (request.plans.get (junctionLeft common i)).geometry.tail.length))
    (right.evaluated.chart.retained.area.evaluated.readings.get 0) (request.junctions.get i).owners.first rfl rfl
      unramified

/-- The full joined trace retains each interval's complete uncentered area. No radial estimate or equality of
independently sampled roots is required. -/
theorem regular_chartTrace_area (unramified : HyperellipticReciprocal.originOrder curve = 0) :
    (Evaluation.chartTrace evaluated).area id = evaluated.chartArea := by
  rw [Evaluation.chartTrace_area evaluated,
    sumFin_congr
      (regular_connector_zero evaluated unramified),
    FiniteSum.Fin.sumFin_zero, add_zero]

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRegularChartJoins
