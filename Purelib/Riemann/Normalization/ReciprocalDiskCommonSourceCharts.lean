module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Nat.Order
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Topology.Polygon.Stokes
import Purelib.Riemann.Integration.PreparedEdgeRecasting
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Periods.DyadicBilinearBoundaryRibbon
import Purelib.Riemann.Readings.PrimitiveAreaBounds

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartSources
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPrimitiveRibbon
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Integration.Path.Dyadic.DyadicPairedPrimitivePaths
public import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Integration.Path.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartAreas
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedPullbackRibbon
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonOrigins
public import Purelib.Integration.Path.CenteredPathIncrements
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Riemann.Readings

open Purelib.Integration.Path.Dyadic

open Purelib.Integration.Path.CenteredPathIncrements

open Purelib.Approximation.Rational.Geometric

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Data.Rat.Fraction.Order

public section

/-! Original source primitives compare with the paired reciprocal chart on
the actual common interval. Both cell-origin corrections remain explicit;
the cached open ribbon endpoint term is paid by the geometric request. -/
namespace Purelib.Riemann.Normalization.ReciprocalDiskCommonSourceCharts

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Riemann.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Riemann.Periods.DyadicBilinearBoundaryRibbon (dyadicArea)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonOrigins.Bilinear (dyadicArea_sub_origin)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive)
open Purelib.Integration.Path.PairedIncrementArea (Summary)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedPullbackRibbon (PairedPullbackRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels (Data)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover (CommonInterval)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartPaths (ChartGeometry)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartSources (SourceChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartAreas (SourceAreaRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonFamily.CommonRibbonRequest (sourceValues)
variable {genus count otherCount depth : Nat} {curve : HyperellipticCurve genus}
  {differential other : Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent}
  {otherPatch : PreparedPatch (recastCenteredEdge other parent)}
  {data : Data patch count} {otherData :
    Data otherPatch otherCount}
  {cover : Cover data} {otherCover :
    Cover otherData}
  {interval : CommonInterval cover
    otherCover}
  {regular : RegularBounds.Data cap}
  {geometry : ChartGeometry (cap := cap) interval
    depth}
  {target : Coordinate} {floor : Nat}

/-- Allocate one sixty-fourth of the requested error to the source ribbon. -/
@[expose] def sourceRibbonTarget (requested : Coordinate) : Coordinate := ((requested / 4) / 4) / 4

set_option genInjectivity false in
/-- Cached endpoint-drift scale, search index and quarter-radius error for a source-chart comparison. -/
structure EndpointDriftData where
  /-- The cached sum of the two source sample scales. -/
  scale : Coordinate
  /-- The retained first permitted index paying the endpoint drift. -/
  index : Nat
  /-- The cached quarter-radius error at the drift index. -/
  error : Coordinate

open Purelib.Approximation in
set_option genInjectivity false in
/-- Exact scale, search-index and accuracy laws for cached endpoint drift. -/
structure EndpointDriftLaws (firstScale secondScale requested : Coordinate) (minFloor : Nat)
    (drift : EndpointDriftData) : Prop where
  /-- The drift scale is exactly the sum of the original sample scales. -/
  scale_eq : drift.scale = firstScale + secondScale
  /-- The drift index is the explicit quarter-radius search from the retained floor. -/
  index_eq : drift.index = Search.firstQuarterBelow drift.scale minFloor (sourceRibbonTarget requested)
  /-- The cached drift error is the quarter radius of the retained scale and index. -/
  error_eq : drift.error = quarterRadius drift.scale drift.index
  /-- The chosen drift error is strictly below the source ribbon target. -/
  accurate : drift.error < sourceRibbonTarget requested

open Purelib.Curves in
set_option genInjectivity false in
/-- Retain a common-stage comparison of two source primitives with one prepared chart.

The original sample owners, ribbon and chart requests are retained together. The chosen stage also pays the endpoint
drift needed to restore the source increment exactly. -/
structure SourceComparisonRequest (prepared : SourceChartRequest
  regular geometry target floor) (requested : Coordinate) where
  /-- The original first source sample data. -/
  first : ArcSamples.Data regular interval.first.cell
  /-- The original second source sample data. -/
  second : ArcSamples.Data regular interval.second.cell
  /-- The paired source-to-pullback ribbon request at the allocated ribbon target. -/
  ribbon : PairedPullbackRequest first second (sourceRibbonTarget requested) floor
  /-- The retained prepared chart request at one quarter of the requested target. -/
  chart : SourceAreaRequest prepared (requested / 4)
  /-- Cached endpoint-drift scale, search index and quarter-radius error. -/
  drift : EndpointDriftData
  /-- Exact scale, search-index and accuracy laws for the cached endpoint drift. -/
  driftLaws : EndpointDriftLaws first.scale second.scale requested floor drift
  /-- The common stage floor for ribbon, chart and endpoint drift. -/
  index : Nat
  /-- The stage floor is exactly the maximum of the three retained indices. -/
  index_eq : index = max (max ribbon.index chart.refined.index) drift.index

constructive_injectivity SourceComparisonRequest

namespace SourceComparisonRequest

section
variable {prepared : SourceChartRequest regular geometry target floor} {requested : Coordinate}

/-- The cached sum of the two source sample scales. -/
abbrev driftScale (request : SourceComparisonRequest prepared requested) : Coordinate :=
  request.drift.scale

/-- The drift scale is exactly the sum of the original sample scales. -/
theorem driftScale_eq (request : SourceComparisonRequest prepared requested) :
    request.driftScale = request.first.scale + request.second.scale :=
  request.driftLaws.scale_eq

/-- The retained first permitted index paying the endpoint drift. -/
abbrev driftIndex (request : SourceComparisonRequest prepared requested) : Nat :=
  request.drift.index

open Purelib.Approximation in
/-- The drift index is the explicit quarter-radius search from the retained floor. -/
theorem driftIndex_eq (request : SourceComparisonRequest prepared requested) :
    request.driftIndex = Search.firstQuarterBelow request.driftScale floor (sourceRibbonTarget requested) :=
  request.driftLaws.index_eq

/-- The cached quarter-radius error at the drift index. -/
abbrev driftError (request : SourceComparisonRequest prepared requested) : Coordinate :=
  request.drift.error

/-- The cached drift error is the quarter radius of the retained scale and index. -/
theorem driftError_eq (request : SourceComparisonRequest prepared requested) :
    request.driftError = quarterRadius request.driftScale request.driftIndex :=
  request.driftLaws.error_eq

/-- The chosen drift error is strictly below the source ribbon target. -/
theorem drift_accurate (request : SourceComparisonRequest prepared requested) :
    request.driftError < sourceRibbonTarget requested :=
  request.driftLaws.accurate

end

open Purelib.Curves in
open Purelib.Approximation in
open Purelib.Data in
/-- Prepare the source ribbon, chart comparison and endpoint drift at one stage.

For a positive target, the maximum of their retained indices pays all three requests while preserving the supplied
prepared chart and both original sample owners. -/
@[expose] def build (prepared : SourceChartRequest regular
  geometry target floor)
    (first : ArcSamples.Data regular interval.first.cell)
    (second : ArcSamples.Data regular interval.second.cell)
    (requested : Coordinate) (positive : 0 < requested) : SourceComparisonRequest prepared requested :=
  let ribbon := PairedPullbackRequest.build first second
    (sourceRibbonTarget requested)
    (Field.div_pos_direct (Field.div_pos_direct
      (Field.div_pos_direct positive (by decide)) (by decide)) (by decide)) floor
  let chart := SourceAreaRequest.build prepared (requested / 4)
    (Field.div_pos_direct positive (by decide))
  let driftScale := first.scale + second.scale
  let driftIndex := Search.firstQuarterBelow driftScale floor (sourceRibbonTarget requested)
  let driftError := quarterRadius driftScale driftIndex
  ⟨first, second, ribbon, chart, ⟨driftScale, driftIndex, driftError⟩,
    ⟨rfl, rfl, rfl,
      Search.firstQuarterBelow_accurate driftScale (add_nonneg first.scale_nonnegative second.scale_nonnegative)
        floor (sourceRibbonTarget requested)
        (Field.div_pos_direct (Field.div_pos_direct
          (Field.div_pos_direct positive (by decide)) (by decide)) (by decide))⟩,
    max (max ribbon.index chart.refined.index) driftIndex, rfl⟩

variable {prepared : SourceChartRequest regular
  geometry target floor} {requested : Coordinate}
  {index : Nat} {box otherBox : Geometry.Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}
  {otherSample : Cap.Primitives.Sample cap other index otherBox}
  (request : SourceComparisonRequest prepared requested)
  (source : SourcePrimitive data index)
    (otherSource : SourcePrimitive otherData
    index)
  (first : ArcSamples.Sample request.first sample)
  (second : ArcSamples.Sample request.second otherSample)

open Purelib.Curves in
/-- The retained paired ribbon evaluation on the actual common interval at a supplied trace depth. -/
@[expose] def RibbonAt (traceDepth : Nat) :=
  PairedPullbackRequest.Evaluation request.ribbon source
  otherSource first second
  interval.edge.left.parameter interval.edge.right.parameter traceDepth

/-- The retained paired ribbon evaluation at the geometry depth. -/
@[expose] def RibbonEvaluation := RibbonAt request source otherSource first second depth

open Purelib.Curves in
/-- The retained chart request evaluated at the supplied polynomial stage. -/
@[expose] def ChartEvaluation := SourceAreaRequest.Evaluation
  request.chart first second

/-- Pair the two source primitive values at their respective original cell origins. -/
@[expose] def sourceOrigin : PrimitivePoint :=
  ⟨source.primitive.value.eval (parent.edge.point interval.first.owner.left.parameter),
    otherSource.primitive.value.eval (parent.edge.point interval.second.owner.left.parameter)⟩

/-- Pair the two retained pullback primitive origin values. -/
@[expose] def capOrigin : PrimitivePoint := ⟨first.firstValue, second.firstValue⟩

section
open Purelib.Curves
/-- The paired area contribution of a source origin against the actual source endpoint increment. -/
@[expose] def SourceOriginTerm (origin : PrimitivePoint) : Gaussian :=
  edgeArea origin ((sourceValues source
    otherSource interval.edge.right.parameter).sub
    (sourceValues source otherSource
      interval.edge.left.parameter))

/-- The paired area contribution of a pullback origin against the actual polynomial endpoint increment. -/
@[expose] def CapOriginTerm (origin : PrimitivePoint) : Gaussian :=
  edgeArea origin ((CommonChartAreas.SourceChartRequest.pullbackPolynomialValues
    first second interval.edge.right.parameter).sub
    (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second
      interval.edge.left.parameter))

/-- Restore the unanchored dyadic source area by adding its exact origin contribution. -/
theorem source_unanchored {traceDepth : Nat} (ribbon : RibbonAt request source otherSource first second traceDepth) :
    ribbon.sourceArea + SourceOriginTerm (interval := interval) source otherSource
      (sourceOrigin (interval := interval) source otherSource) =
      dyadicArea (sourceValues source
        otherSource) traceDepth interval.edge.left.parameter interval.edge.right.parameter := by
  rw [ribbon.sourceArea_eq]
  change dyadicArea (fun parameter =>
    (sourceValues source otherSource
    parameter).sub
    (sourceOrigin (interval := interval) source otherSource)) traceDepth _ _ + _ = _
  rw [dyadicArea_sub_origin]
  dsimp only [SourceOriginTerm, -eq_self, -iff_self]
  ring1

/-- Restore the unanchored dyadic pullback area by adding its exact origin contribution. -/
theorem cap_unanchored {traceDepth : Nat} (ribbon : RibbonAt request source otherSource first second traceDepth) :
    ribbon.capArea + CapOriginTerm request first second (capOrigin request first second) =
      dyadicArea (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues
        first second)
        traceDepth interval.edge.left.parameter interval.edge.right.parameter := by
  rw [ribbon.capArea_eq]
  change dyadicArea (fun parameter =>
    (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second
    parameter).sub
    (capOrigin request first second)) traceDepth _ _ + _ = _
  rw [dyadicArea_sub_origin]
  dsimp only [CapOriginTerm, -eq_self, -iff_self]
  ring1

/-- The dyadic paired source area centered at the actual common interval's left endpoint. -/
@[expose] def SourceCenteredValue : Gaussian := dyadicArea
  (fun parameter => (sourceValues source
    otherSource parameter).sub (sourceValues
    source otherSource interval.edge.left.parameter))
  depth interval.edge.left.parameter interval.edge.right.parameter

/-- The dyadic paired pullback area centered at the actual common interval's left endpoint. -/
@[expose] def CapCenteredValue : Gaussian := dyadicArea
  (fun parameter => (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues
    first second parameter).sub
    (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second
      interval.edge.left.parameter))
  depth interval.edge.left.parameter interval.edge.right.parameter

end

section
open Purelib.Riemann
open Purelib.Curves
/-- Centering a dyadic paired path subtracts exactly its one-edge chord area. -/
private theorem centered_area (values : Coordinate → PrimitivePoint) (depth : Nat) (lower upper : Coordinate) :
    dyadicArea (fun parameter => (values parameter).sub (values lower)) depth lower upper =
      dyadicArea values depth lower upper - dyadicArea values 0 lower upper := by
  rw [dyadicArea_sub_origin,
    Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero]
  simp only [edgeArea, PrimitivePoint.sub, -eq_self, -iff_self]
  ring1

/-- Centering a dyadic paired path subtracts exactly its one-edge chord area. -/
theorem centered_area_for_evaluate (values : Coordinate → PrimitivePoint) (depth : Nat) (lower upper : Coordinate) :
    dyadicArea (fun parameter => (values parameter).sub (values lower)) depth lower upper =
      dyadicArea values depth lower upper - dyadicArea values 0 lower upper := by
  rw [dyadicArea_sub_origin,
    Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero]
  simp only [edgeArea, PrimitivePoint.sub, -eq_self, -iff_self]
  ring1

end

open Purelib.Data in
/-- Compare centered source and pullback areas with sixteen times the ribbon target.

Subtracting the one-edge chord from the fine path removes the starting-value contributions for each path without an
equality between their original anchors. -/
theorem centered_ribbon (ribbon : RibbonEvaluation request source otherSource first second) :
    normSq (SourceCenteredValue (interval := interval) (depth := depth) source otherSource
      -
      CapCenteredValue request first second) < 16 * sourceRibbonTarget requested := by
  let coarse := request.ribbon.evaluate source otherSource first second ribbon.later
    interval.edge.left.parameter interval.edge.right.parameter
    ribbon.leftLower ribbon.leftUpper ribbon.rightLower ribbon.rightUpper ribbon.ordered 0
  have sourceEq : SourceCenteredValue (interval := interval) (depth := depth) source otherSource =
      ribbon.sourceArea - coarse.sourceArea := by
    unfold SourceCenteredValue
    rw [centered_area, ← source_unanchored request source otherSource first second ribbon,
      ← source_unanchored request source otherSource first second coarse]
    ring1
  have capEq : CapCenteredValue request first second = ribbon.capArea - coarse.capArea := by
    unfold CapCenteredValue
    rw [centered_area, ← cap_unanchored request source otherSource first second ribbon,
      ← cap_unanchored request source otherSource first second coarse]
    ring1
  rw [sourceEq, capEq, show (ribbon.sourceArea - coarse.sourceArea) - (ribbon.capArea - coarse.capArea) =
    (ribbon.sourceArea - ribbon.capArea) - (coarse.sourceArea - coarse.capArea) by ring1]
  exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans_lt
    ((Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 2)
      (Arithmetic.add_lt_add_direct ribbon.full_accurate coarse.full_accurate)).trans_eq (by ring1))

section

open Purelib.Curves
open Purelib.Data

set_option genInjectivity false in
/-- Retained source and pullback anchors with their exact origin area contributions. -/
structure EvaluationOriginData where
  /-- The cached pair of original source anchors. -/
  sourceAnchor : PrimitivePoint
  /-- The cached pair of pullback anchors. -/
  capAnchor : PrimitivePoint
  /-- The cached source-origin area contribution. -/
  sourceOriginTerm : Gaussian
  /-- The cached pullback-origin area contribution. -/
  capOriginTerm : Gaussian

set_option genInjectivity false in
/-- Retained unanchored source area, origin correction and centered source area. -/
structure EvaluationAreaData where
  /-- The cached unanchored dyadic source area. -/
  sourceArea : Gaussian
  /-- The cached difference between source and pullback origin contributions. -/
  correction : Gaussian
  /-- The cached source area centered at the common interval's left endpoint. -/
  sourceCenteredArea : Gaussian

set_option genInjectivity false in
/-- Stage-floor and anchor-origin provenance laws for a source-chart evaluation. -/
structure EvaluationOriginLaws (origins : EvaluationOriginData) : Prop where
  /-- The supplied polynomial stage is no earlier than the retained common floor. -/
  later : request.index ≤ index
  /-- The cached source anchor equals the original source-origin pair. -/
  sourceAnchor_eq : origins.sourceAnchor = sourceOrigin (interval := interval) source otherSource
  /-- The cached pullback anchor equals the retained pullback-origin pair. -/
  capAnchor_eq : origins.capAnchor = capOrigin request first second
  /-- The cached source contribution uses its retained source anchor. -/
  sourceOriginTerm_eq : origins.sourceOriginTerm =
    SourceOriginTerm (interval := interval) source otherSource origins.sourceAnchor
  /-- The cached pullback contribution uses its retained pullback anchor. -/
  capOriginTerm_eq : origins.capOriginTerm = CapOriginTerm request first second origins.capAnchor

set_option genInjectivity false in
/-- Area readback, correction and comparison-bound laws for a source-chart evaluation. -/
structure EvaluationAreaLaws (chart : ChartEvaluation request first second) (origins : EvaluationOriginData)
    (areas : EvaluationAreaData) : Prop where
  /-- The cached source area is the actual dyadic reading on the common interval. -/
  sourceArea_eq : areas.sourceArea = dyadicArea (sourceValues source otherSource) depth
    interval.edge.left.parameter interval.edge.right.parameter
  /-- The correction is exactly the source contribution minus the pullback contribution. -/
  correction_eq : areas.correction = origins.sourceOriginTerm - origins.capOriginTerm
  /-- The origin-corrected source and original chart areas differ by less than the requested squared-error target. -/
  bounded : normSq (areas.sourceArea - chart.retained.area.evaluated.chart.originalArea - areas.correction) < requested
  /-- The cached centered area equals the actual centered source reading. -/
  sourceCenteredArea_eq : areas.sourceCenteredArea =
    SourceCenteredValue (interval := interval) (depth := depth) source otherSource
  /-- The centered source and chart areas differ by less than the requested squared-error target. -/
  centered_bounded : normSq (areas.sourceCenteredArea - chart.retained.area.evaluated.chart.centeredArea) < requested

set_option genInjectivity false in
/-- Cache the source and chart comparisons at the same permitted stage.

The original anchors, their area contributions and the unanchored and centered source areas are retained with exact
readbacks. Both chart comparisons satisfy the requested squared-error target. -/
structure Evaluation where
  /-- The actual retained ribbon evaluation at this stage. -/
  ribbon : RibbonEvaluation request source otherSource first second
  /-- The actual retained prepared-chart evaluation at this stage. -/
  chart : ChartEvaluation request first second
  /-- Retained source and pullback anchors with their origin area contributions. -/
  origins : EvaluationOriginData
  /-- Retained unanchored source area, origin correction and centered source area. -/
  areas : EvaluationAreaData
  /-- Stage-floor and anchor-origin provenance laws. -/
  originLaws : EvaluationOriginLaws request source otherSource first second origins
  /-- Area readback, correction and comparison-bound laws. -/
  areaLaws : EvaluationAreaLaws request source otherSource first second chart origins areas

constructive_injectivity Evaluation

namespace Evaluation

variable {request source otherSource first second}

/-- The cached pair of original source anchors. -/
abbrev sourceAnchor (evaluated : Evaluation request source otherSource first second) : PrimitivePoint :=
  evaluated.origins.sourceAnchor

/-- The cached pair of pullback anchors. -/
abbrev capAnchor (evaluated : Evaluation request source otherSource first second) : PrimitivePoint :=
  evaluated.origins.capAnchor

/-- The cached source-origin area contribution. -/
abbrev sourceOriginTerm (evaluated : Evaluation request source otherSource first second) : Gaussian :=
  evaluated.origins.sourceOriginTerm

/-- The cached pullback-origin area contribution. -/
abbrev capOriginTerm (evaluated : Evaluation request source otherSource first second) : Gaussian :=
  evaluated.origins.capOriginTerm

/-- The cached unanchored dyadic source area. -/
abbrev sourceArea (evaluated : Evaluation request source otherSource first second) : Gaussian :=
  evaluated.areas.sourceArea

/-- The cached difference between source and pullback origin contributions. -/
abbrev correction (evaluated : Evaluation request source otherSource first second) : Gaussian :=
  evaluated.areas.correction

/-- The cached source area centered at the common interval's left endpoint. -/
abbrev sourceCenteredArea (evaluated : Evaluation request source otherSource first second) : Gaussian :=
  evaluated.areas.sourceCenteredArea

/-- The supplied polynomial stage is no earlier than the retained common floor. -/
theorem later (evaluated : Evaluation request source otherSource first second) : request.index ≤ index :=
  evaluated.originLaws.later

/-- The cached source anchor equals the original source-origin pair. -/
theorem sourceAnchor_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.sourceAnchor = sourceOrigin (interval := interval) source otherSource :=
  evaluated.originLaws.sourceAnchor_eq

/-- The cached pullback anchor equals the retained pullback-origin pair. -/
theorem capAnchor_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.capAnchor = capOrigin request first second :=
  evaluated.originLaws.capAnchor_eq

/-- The cached source contribution uses its retained source anchor. -/
theorem sourceOriginTerm_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.sourceOriginTerm = SourceOriginTerm (interval := interval) source otherSource evaluated.sourceAnchor :=
  evaluated.originLaws.sourceOriginTerm_eq

/-- The cached pullback contribution uses its retained pullback anchor. -/
theorem capOriginTerm_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.capOriginTerm = CapOriginTerm request first second evaluated.capAnchor :=
  evaluated.originLaws.capOriginTerm_eq

/-- The cached source area is the actual dyadic reading on the common interval. -/
theorem sourceArea_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.sourceArea = dyadicArea (sourceValues source otherSource) depth
      interval.edge.left.parameter interval.edge.right.parameter :=
  evaluated.areaLaws.sourceArea_eq

/-- The correction is exactly the source contribution minus the pullback contribution. -/
theorem correction_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.correction = evaluated.sourceOriginTerm - evaluated.capOriginTerm :=
  evaluated.areaLaws.correction_eq

/-- The origin-corrected source and original chart areas differ by less than the requested squared-error target. -/
theorem bounded (evaluated : Evaluation request source otherSource first second) :
    normSq (evaluated.sourceArea - evaluated.chart.retained.area.evaluated.chart.originalArea - evaluated.correction) <
      requested :=
  evaluated.areaLaws.bounded

/-- The cached centered area equals the actual centered source reading. -/
theorem sourceCenteredArea_eq (evaluated : Evaluation request source otherSource first second) :
    evaluated.sourceCenteredArea = SourceCenteredValue (interval := interval) (depth := depth) source otherSource :=
  evaluated.areaLaws.sourceCenteredArea_eq

/-- The centered source and chart areas differ by less than the requested squared-error target. -/
theorem centered_bounded (evaluated : Evaluation request source otherSource first second) :
    normSq (evaluated.sourceCenteredArea - evaluated.chart.retained.area.evaluated.chart.centeredArea) < requested :=
  evaluated.areaLaws.centered_bounded

end Evaluation

end

open Purelib.Curves in
/-- The cached centered source area is its unanchored area minus the one-edge source area. -/
theorem Evaluation.source_centered_decomposition
    (evaluated : Evaluation request source otherSource first second) :
    evaluated.sourceCenteredArea = evaluated.sourceArea - dyadicArea
      (sourceValues source otherSource)
      0 interval.edge.left.parameter interval.edge.right.parameter := by
  rw [evaluated.sourceCenteredArea_eq, evaluated.sourceArea_eq]
  exact centered_area _ _ _ _

open Purelib.Riemann in
open Purelib.Curves in
open Purelib.Data in
/-- Acquire and retain both comparisons at the supplied common polynomial stage.

The request pays the two quarter-budgets and retains the exact origin correction and centered source area; the reading
floor and later-stage evidence are sufficient. -/
@[expose] def evaluate (later : request.index ≤ index) (readingFloor : Nat) : Evaluation request source otherSource
  first second := by
  have indices := (Data.Nat.Order.le_max_left _ _).trans (request.index_eq.symm.trans_le later)
  let ribbon := request.ribbon.evaluate source otherSource first second ((Data.Nat.Order.le_max_left _ _).trans indices)
    interval.edge.left.parameter interval.edge.right.parameter
    interval.first.lower interval.first.upper interval.second.lower interval.second.upper interval.ordered depth
  let chart := request.chart.evaluate first second ((Data.Nat.Order.le_max_right _ _).trans indices) readingFloor
  let sourceAnchor := sourceOrigin (interval := interval) source otherSource
  let capAnchor := capOrigin request first second
  let sourceOriginTerm := SourceOriginTerm (interval := interval) source otherSource sourceAnchor
  let capOriginTerm := CapOriginTerm request first second capAnchor
  let sourceArea := ribbon.sourceArea + sourceOriginTerm
  let correction := sourceOriginTerm - capOriginTerm
  have capEq : ribbon.capArea + capOriginTerm = chart.pullback.originalArea :=
    (cap_unanchored request source otherSource first second ribbon).trans
      (CommonChartAreas.SourceChartRequest.Evaluation.pullback_area_eq
        chart.retained chart.pullback).symm
  have identity : sourceArea - chart.retained.area.evaluated.chart.originalArea - correction =
      (ribbon.sourceArea - ribbon.capArea) + (chart.pullback.originalArea -
        chart.retained.area.evaluated.chart.originalArea) := by
    rw [← capEq]
    dsimp only [sourceArea, correction, -eq_self, -iff_self]
    ring1
  have ribbonPaid : 16 * sourceRibbonTarget requested = requested / 4 := by
    change 16 * (((requested / 4) / 4) / 4) = _
    rw [show 16 * (((requested / 4) / 4) / 4) = ((((requested / 4) / 4) / 4) * 4) * 4 by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ (by decide), Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
  have ribbonPositive : 0 < sourceRibbonTarget requested :=
    Field.div_pos_direct (Field.div_pos_direct request.chart.positive (by decide))
      (by decide)
  have sourceFull := ribbon.full_accurate.trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (4 : Coordinate) ≤ 16)
      ribbonPositive.le).trans_eq ribbonPaid)
  have close := (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 2)
      (Arithmetic.add_lt_add_direct sourceFull chart.bounded))
  have paid : 2 * (requested / 4 + requested / 4) = requested :=
    (by ring1 : 2 * (requested / 4 + requested / 4) = requested / 4 * 4).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  let sourceCenteredArea := sourceArea - edgeArea
    (sourceValues source otherSource
    interval.edge.left.parameter)
    (sourceValues source otherSource
      interval.edge.right.parameter)
  have sourceCenteredEq : sourceCenteredArea = SourceCenteredValue (interval := interval) (depth := depth) source
    otherSource := by
    dsimp only [sourceCenteredArea, sourceArea, SourceCenteredValue, -eq_self, -iff_self]
    rw [source_unanchored request source otherSource first second ribbon, centered_area_for_evaluate,
      Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero]
  have centeredSource : normSq (sourceCenteredArea - chart.pullback.centeredArea) <
    requested / 4 := by
    rw [sourceCenteredEq,
      CommonChartAreas.SourceChartRequest.Evaluation.pullback_centered_eq
      chart.retained chart.pullback]
    exact (centered_ribbon request source otherSource first second ribbon).trans_eq ribbonPaid
  have centeredClose := (Gaussian.Norm.Bounds.normSq_sub_le_via sourceCenteredArea chart.pullback.centeredArea
    chart.retained.area.evaluated.chart.centeredArea).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 2)
        (Arithmetic.add_lt_add_direct centeredSource chart.centered_bounded))
  exact
    { ribbon := ribbon
      chart := chart
      origins :=
        { sourceAnchor := sourceAnchor
          capAnchor := capAnchor
          sourceOriginTerm := sourceOriginTerm
          capOriginTerm := capOriginTerm }
      areas :=
        { sourceArea := sourceArea
          correction := correction
          sourceCenteredArea := sourceCenteredArea }
      originLaws :=
        { later := later
          sourceAnchor_eq := rfl
          capAnchor_eq := rfl
          sourceOriginTerm_eq := rfl
          capOriginTerm_eq := rfl }
      areaLaws :=
        { sourceArea_eq := source_unanchored request source otherSource first second ribbon
          correction_eq := rfl
          bounded := (congrArg normSq identity).trans_lt (close.trans_eq paid)
          sourceCenteredArea_eq := sourceCenteredEq
          centered_bounded := centeredClose.trans_eq paid } }

open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
set_option genInjectivity false in
/-- Retain the chart increment path with one edge restoring its pullback total.

The cached summary records the exact endpoint correction and its area contribution, together with a bound against the
centered source area. -/
structure Evaluation.RestoredChart (evaluated : Evaluation request source otherSource first second) where
  /-- The retained evaluated chart increments and their endpoint connector. -/ increments : evaluated.chart.Increments
  /-- The actual chart increment list with its endpoint-restoring edge. -/ path : List PrimitivePoint
  /-- The path is exactly the cached centered chart vector followed by its connector. -/ path_eq : path =
    (Sample.increments evaluated.chart.retained.area.evaluated.chart) ++
    [increments.connector]
  /-- The cached total and cumulative-area summary of this actual path. -/ summary : Summary
    path
  /-- The summary total is the retained pullback increment. -/ total_eq : summary.totalValue = increments.pullback
  /-- The summary area is the centered chart area plus the connector contribution. -/ area_eq : summary.areaValue =
    evaluated.chart.retained.area.evaluated.chart.centeredArea + increments.connectorArea
  /-- The retained squared-error bound against the centered source area. -/ bound : Coordinate
  /-- The bound is the explicit sum of requested area error and paid connector error, multiplied by two. -/ bound_eq :
    bound = 2 * (requested +
    4 * (8 * (CommonChartAreas.SourceChartRequest.magnitude request.chart.refined +
      1)) * (40 * (((requested / 4) / 4) / 2)))
  /-- The centered source area and retained summary area satisfy the cached bound. -/ bounded :
    normSq (evaluated.sourceCenteredArea - summary.areaValue) ≤ bound

constructive_injectivity Evaluation.RestoredChart

open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- Append the retained chart connector and reuse the cached area summary.

The resulting path has the exact pullback increment total and a paid source-area comparison, using the retained chart
vector without new root readings. -/
@[expose] def Evaluation.restoreChart (evaluated : Evaluation request source otherSource first second) :
  evaluated.RestoredChart := by
  let increments := evaluated.chart.increments
  let chart := evaluated.chart.retained.area.evaluated.chart
  have totalEq : increments.chart = Path.PairedIncrementArea.total (Sample.increments chart)
    := by
    rw [increments.chart_eq, Sample.increments_total chart, chart.centered_eq]
  let chartSummary : Summary (Sample.increments chart) :=
    ⟨increments.chart, totalEq, chart.centeredArea, (Sample.increments_area chart).symm⟩
  let connector := Summary.build [increments.connector]
  let summary := Path.PairedAreaBlocks.Summary.append chartSummary connector
  have connectorTotal : connector.totalValue = increments.connector := by
    apply congrArg₂ PrimitivePoint.mk <;> change _ + 0 = _ <;> exact add_zero _
  have connectorArea : connector.areaValue = 0 := by
    change edgeArea increments.connector PrimitivePoint.zero + 0 = 0
    simp only [edgeArea, PrimitivePoint.zero, mul_zero, zero_mul, sub_self, add_zero, -eq_self, -iff_self]
    rfl
  have total : summary.totalValue = increments.pullback := by
    change increments.chart.add connector.totalValue = _
    rw [connectorTotal]
    exact increments.restored
  have area : summary.areaValue = chart.centeredArea + increments.connectorArea := by
    change chart.centeredArea + connector.areaValue + edgeArea increments.chart connector.totalValue = _
    rw [connectorArea, connectorTotal, add_zero]
    unfold SourceAreaRequest.Evaluation.Increments.connectorArea
      SourceAreaRequest.Evaluation.Increments.connector
    simp only [edgeArea, PrimitivePoint.sub, -eq_self, -iff_self]
    ring1
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_two
    (evaluated.sourceCenteredArea - chart.centeredArea) increments.connectorArea).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
        evaluated.centered_bounded.le

          (SourceAreaRequest.Evaluation.Increments.connectorArea_prepared
          evaluated.chart increments)) (by decide))
  have bounded : normSq (evaluated.sourceCenteredArea - summary.areaValue) ≤
      2 * (requested + 4 * (8 * (CommonChartAreas.SourceChartRequest.magnitude
        request.chart.refined + 1)) * (40 * (((requested / 4) / 4) / 2))) := by
    rw [area, show evaluated.sourceCenteredArea - (chart.centeredArea + increments.connectorArea) =
      (evaluated.sourceCenteredArea - chart.centeredArea) - increments.connectorArea by ring1]
    exact estimate
  exact ⟨increments, (Sample.increments chart) ++ [increments.connector], rfl, summary,
    total, area,
    2 * (requested + 4 * (8 * (CommonChartAreas.SourceChartRequest.magnitude
      request.chart.refined + 1)) * (40 * (((requested / 4) / 4) / 2))), rfl, bounded⟩

open Purelib.Riemann in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- The actual dyadic source increment area satisfies the restored chart's retained comparison bound. -/
theorem Evaluation.RestoredChart.source_bounded
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.RestoredChart) :
    normSq (Path.PairedIncrementArea.area
      (DyadicPairedPrimitivePaths.increments
      (sourceValues source otherSource)
        depth interval.edge.left.parameter interval.edge.right.parameter) -
      restored.summary.areaValue) ≤ restored.bound := by
  rw [DyadicPairedPrimitivePaths.increments_area,
    ← Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero, ← evaluated.sourceArea_eq,
    ← evaluated.source_centered_decomposition]
  exact restored.bounded

open Purelib.Curves in
open Purelib.Integration in
/-- The restored chart total equals the actual dyadic pullback increment total. -/
theorem Evaluation.RestoredChart.pullback_total
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.RestoredChart) :
    restored.summary.totalValue = Path.PairedIncrementArea.total (DyadicPairedPrimitivePaths.increments
      (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second)
        depth
      interval.edge.left.parameter interval.edge.right.parameter) := by
  rw [restored.total_eq, DyadicPairedPrimitivePaths.increments_total]
  exact SourceAreaRequest.Evaluation.Increments.pullback_readback
    evaluated.chart restored.increments

open Purelib.Curves in
/-- Pair the two source endpoint differences on the actual common interval. -/
@[expose] def sourceIncrement : PrimitivePoint :=
  (sourceValues source otherSource
    interval.edge.right.parameter).sub
    (sourceValues source otherSource
      interval.edge.left.parameter)

open Purelib.Approximation in
/-- Bound endpoint drift by the sum of the two quarter radii times the actual interval width squared. -/
@[expose] def incrementError : Coordinate :=
  (quarterRadius request.first.scale index +
    quarterRadius request.second.scale index) *
      (interval.edge.right.parameter - interval.edge.left.parameter)^2

open Purelib.Approximation in
open Purelib.Data in
/-- Every permitted stage pays the endpoint drift strictly within the source ribbon target. -/
theorem incrementError_paid (later : request.index ≤ index) :
    incrementError (index := index) request < sourceRibbonTarget requested := by
  have nonnegative : 0 ≤ request.driftScale := by
    rw [request.driftScale_eq]
    exact add_nonneg request.first.scale_nonnegative request.second.scale_nonnegative
  have after : request.driftIndex ≤ index :=
    (Data.Nat.Order.le_max_right _ _).trans (request.index_eq.symm.trans_le later)
  have drift := (quarterRadius_antitone nonnegative after).trans_lt
    (request.driftError_eq.symm.trans_lt request.drift_accurate)
  have width : (interval.edge.right.parameter - interval.edge.left.parameter)^2 ≤ 1 := by
    have upper := Arithmetic.sub_le_sub_direct interval.edge.right.inside.2
      interval.edge.left.inside.1
    rw [(show ∀ x : Fraction.Rational, x - 0 = x by intro x; ring1)] at upper
    exact (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct
      interval.ordered) upper 2).trans_eq (by decide)
  have scaleEq : quarterRadius request.first.scale index +
      quarterRadius request.second.scale index = quarterRadius
        request.driftScale index := by
    rw [request.driftScale_eq]
    simp only [quarterRadius_eq_mul_pow, -eq_self, -iff_self]
    ring1
  unfold incrementError
  rw [scaleEq]
  exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct width
    (quarterRadius_nonneg nonnegative index)).trans_eq (mul_one _)).trans_lt drift

open Purelib.Riemann in
open Purelib.Curves in
open Purelib.Approximation in
open Purelib.Data in
/-- Bound each component of source-to-pullback endpoint drift.

The original primitive origins cancel in endpoint differences; the estimate retains the actual common interval width and
both sample scales. -/
theorem Evaluation.source_increment_error
    (evaluated : Evaluation request source otherSource first second) (increments : evaluated.chart.Increments) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (((sourceIncrement (interval := interval) source
      otherSource).sub increments.pullback))
      (incrementError (index := index) request) := by
  rw [SourceAreaRequest.Evaluation.Increments.pullback_readback
    evaluated.chart increments]
  have left := ArcArea.Sample.drift_bound source first
    ⟨interval.first.lower, interval.ordered.trans interval.first.upper⟩
    ⟨interval.first.lower.trans interval.ordered, interval.first.upper⟩
  have right := ArcArea.Sample.drift_bound otherSource second
    ⟨interval.second.lower, interval.ordered.trans interval.second.upper⟩
    ⟨interval.second.lower.trans interval.ordered, interval.second.upper⟩
  have firstNonnegative := quarterRadius_nonneg request.first.scale_nonnegative index
  have secondNonnegative := quarterRadius_nonneg request.second.scale_nonnegative index
  have leftPaid := left.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (le_add_of_nonneg_right secondNonnegative) (Arithmetic.sq_nonneg_direct _))
  have rightPaid := right.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (le_add_of_nonneg_left firstNonnegative) (Arithmetic.sq_nonneg_direct _))
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at leftPaid rightPaid
  constructor
  · have equal : ((sourceIncrement (interval := interval) source otherSource).sub
        ((CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second
          interval.edge.right.parameter).sub
          (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first
            second interval.edge.left.parameter))).left =
        (UniformReciprocalPrimitives.CellPrimitive.sourceValue source
          interval.first.owner interval.edge.right.parameter -
          ArcArea.Sample.capValue first interval.edge.right.parameter) -
          (UniformReciprocalPrimitives.CellPrimitive.sourceValue source
            interval.first.owner interval.edge.left.parameter -
            ArcArea.Sample.capValue first interval.edge.left.parameter) := by
      dsimp only [sourceIncrement,
        sourceValues,
        CommonChartAreas.SourceChartRequest.pullbackPolynomialValues,
        PrimitivePoint.sub,
        UniformReciprocalPrimitives.CellPrimitive.sourceValue,
          ArcArea.Sample.capValue, recastCenteredEdge,
        Integration.PreparedConstantModels.PreparedEdge.point,
          Integration.PreparedConstantModels.PreparedEdge.localSegment,
        Integration.PreparedEdgeRecasting.recastPreparedEdge, -eq_self, -iff_self]
      ring1
    rw [equal]
    exact leftPaid
  · have equal : ((sourceIncrement (interval := interval) source otherSource).sub
        ((CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first second
          interval.edge.right.parameter).sub
          (CommonChartAreas.SourceChartRequest.pullbackPolynomialValues first
            second interval.edge.left.parameter))).right =
        (UniformReciprocalPrimitives.CellPrimitive.sourceValue otherSource
          interval.second.owner interval.edge.right.parameter -
          ArcArea.Sample.capValue second interval.edge.right.parameter) -
          (UniformReciprocalPrimitives.CellPrimitive.sourceValue otherSource
            interval.second.owner interval.edge.left.parameter -
            ArcArea.Sample.capValue second interval.edge.left.parameter) := by
      dsimp only [sourceIncrement,
        sourceValues,
        CommonChartAreas.SourceChartRequest.pullbackPolynomialValues,
        PrimitivePoint.sub,
        UniformReciprocalPrimitives.CellPrimitive.sourceValue,
          ArcArea.Sample.capValue, recastCenteredEdge,
        Integration.PreparedConstantModels.PreparedEdge.point,
          Integration.PreparedConstantModels.PreparedEdge.localSegment,
        Integration.PreparedEdgeRecasting.recastPreparedEdge, -eq_self, -iff_self]
      ring1
    rw [equal]
    exact rightPaid

/-- A preparation-only bound on the pullback total from both source slopes and the ribbon target. -/
@[expose] def sourceTotalMagnitude : Coordinate :=
  2 * (data.sourceSlope + otherData.sourceSlope + 2 * sourceRibbonTarget requested)

section
open Purelib.Data
/-- The sum of the source increment's component squared norms is bounded by the two source slopes. -/
theorem sourceIncrement_magnitude :
    normSq (sourceIncrement (interval := interval) source otherSource).left +
      normSq (sourceIncrement (interval := interval) source otherSource).right ≤
        data.sourceSlope + otherData.sourceSlope := by
  have width : (interval.edge.right.parameter - interval.edge.left.parameter)^2 ≤ 1 := by
    have upper := Arithmetic.sub_le_sub_direct interval.edge.right.inside.2
      interval.edge.left.inside.1
    rw [(show ∀ x : Fraction.Rational, x - 0 = x by intro x; ring1)] at upper
    exact (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct
      interval.ordered) upper 2).trans_eq (by decide)
  have left := (source.increment_bound interval.edge.left.inside interval.edge.right.inside).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct width data.sourceSlope_nonnegative).trans_eq
      (mul_one _))
  have right := (otherSource.increment_bound interval.edge.left.inside interval.edge.right.inside).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct width otherData.sourceSlope_nonnegative).trans_eq
      (mul_one _))
  exact Arithmetic.add_le_add_direct left right

/-- The restored pullback total satisfies the preparation-only component magnitude bound. -/
theorem Evaluation.RestoredChart.total_magnitude
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.RestoredChart) :
    normSq restored.summary.totalValue.left + normSq
      restored.summary.totalValue.right ≤
      sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) := by
  have error := Evaluation.source_increment_error request source otherSource first second evaluated restored.increments
  rw [← restored.total_eq] at error
  have paid := incrementError_paid request evaluated.later
  have scalar (a b : Gaussian) : normSq b ≤ 2 * (normSq a +
    normSq (a - b)) := by
    have estimate := Gaussian.Norm.Bounds.normSq_sub_le_two a (a - b)
    rw [show a - (a - b) = b by ring1] at estimate
    exact estimate
  have firstError := error.1
  have secondError := error.2
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical] at firstError secondError
  have first := (scalar (sourceIncrement (interval := interval) source otherSource).left
    restored.summary.totalValue.left).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      le_rfl (firstError.trans paid.le)) (by decide))
  have second := (scalar (sourceIncrement (interval := interval) source otherSource).right
    restored.summary.totalValue.right).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      le_rfl (secondError.trans paid.le)) (by decide))
  have sum := Arithmetic.add_le_add_direct first second
  have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (sourceIncrement_magnitude (interval := interval) source
      otherSource) (le_refl (2 * sourceRibbonTarget requested)))
    (by decide : (0 : Coordinate) ≤ 2)
  exact sum.trans ((by ring1 :
    2 * (normSq (sourceIncrement (interval := interval) source otherSource).left +
      sourceRibbonTarget requested) +
      2 * (normSq (sourceIncrement (interval := interval) source otherSource).right +
        sourceRibbonTarget requested) =
    2 * (normSq (sourceIncrement (interval := interval) source otherSource).left +
      normSq (sourceIncrement (interval := interval) source otherSource).right + 2 *
        sourceRibbonTarget requested)).trans_le scale)

end

section

open Purelib.Riemann
open Purelib.Integration
open Purelib.Data

set_option genInjectivity false in
/-- Retained source-endpoint increment, restoring connector, drift bound and connector area. -/
structure Evaluation.SourceRestoredChartConnector where
  /-- The cached paired source endpoint increment. -/
  sourceTotal : PrimitivePoint
  /-- The retained edge correcting the pullback total to the source total. -/
  connector : PrimitivePoint
  /-- The cached endpoint drift bound. -/
  error : Coordinate
  /-- The cached area contribution of the source-restoring edge. -/
  connectorArea : Gaussian

set_option genInjectivity false in
/-- Endpoint-increment, connector and drift-payment laws for a twice-restored chart. -/
structure Evaluation.SourceRestoredChartConnectorLaws
    (evaluated : Evaluation request source otherSource first second) (retained : evaluated.RestoredChart)
    (connectorData : Evaluation.SourceRestoredChartConnector) : Prop where
  /-- The cached source total is the actual source endpoint increment. -/
  sourceTotal_eq : connectorData.sourceTotal = sourceIncrement (interval := interval) source otherSource
  /-- The connector is the source total minus the retained pullback total. -/
  connector_eq : connectorData.connector = connectorData.sourceTotal.sub retained.summary.totalValue
  /-- The drift bound equals the request's actual increment error. -/
  error_eq : connectorData.error = incrementError (index := index) request
  /-- The endpoint drift is strictly below the source ribbon target. -/
  error_paid : connectorData.error < sourceRibbonTarget requested
  /-- Each connector component has squared norm at most the cached drift error. -/
  connector_bounded : PrimitiveAreaBounds.PrimitivePoint.Bounded connectorData.connector connectorData.error

set_option genInjectivity false in
/-- Path, summary-total, connector-area and final area-comparison laws for a twice-restored chart. -/
structure Evaluation.SourceRestoredChartSummaryLaws
    (evaluated : Evaluation request source otherSource first second) (retained : evaluated.RestoredChart)
    (connectorData : Evaluation.SourceRestoredChartConnector) (path : List PrimitivePoint) (summary : Summary path)
    (bound : Coordinate) : Prop where
  /-- The path is the first restored path followed by the source connector. -/
  path_eq : path = retained.path ++ [connectorData.connector]
  /-- The summary total is exactly the cached source total. -/
  total_eq : summary.totalValue = connectorData.sourceTotal
  /-- The connector area is the edge area from the retained pullback total to the source total. -/
  connectorArea_eq : connectorData.connectorArea = edgeArea retained.summary.totalValue connectorData.sourceTotal
  /-- The new summary area is the retained chart area plus the cached connector area. -/
  area_eq : summary.areaValue = retained.summary.areaValue + connectorData.connectorArea
  /-- The bound is twice the retained chart bound plus the magnitude-weighted source-connector error. -/
  bound_eq : bound = 2 * (retained.bound + 4 *
    sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) * connectorData.error)
  /-- The centered source area and twice-restored summary area satisfy the retained bound. -/
  bounded : normSq (evaluated.sourceCenteredArea - summary.areaValue) ≤ bound

set_option genInjectivity false in
/-- Retain a second endpoint correction restoring the exact source increment total.

The first restored chart, drift payment, appended connector and cached summary remain linked by exact equations. The new
area comparison includes the connector's contribution. -/
structure Evaluation.SourceRestoredChart (evaluated : Evaluation request source otherSource first second) where
  /-- The first restored chart with exact pullback total. -/
  retained : evaluated.RestoredChart
  /-- Retained source-endpoint increment, restoring connector, drift bound and connector area. -/
  connectorData : Evaluation.SourceRestoredChartConnector
  /-- The actual twice-restored chart increment list. -/
  path : List PrimitivePoint
  /-- The cached total and cumulative-area summary of the twice-restored path. -/
  summary : Summary path
  /-- The retained complete source-area comparison bound. -/
  bound : Coordinate
  /-- Endpoint-increment, connector and drift-payment laws. -/
  connectorLaws : Evaluation.SourceRestoredChartConnectorLaws request source otherSource first second
    evaluated retained connectorData
  /-- Path, summary-total, connector-area and final area-comparison laws. -/
  summaryLaws : Evaluation.SourceRestoredChartSummaryLaws request source otherSource first second
    evaluated retained connectorData path summary bound

constructive_injectivity Evaluation.SourceRestoredChart

namespace Evaluation.SourceRestoredChart

variable {request source otherSource first second}
variable {evaluated : Evaluation request source otherSource first second}

/-- The cached paired source endpoint increment. -/
abbrev sourceTotal (restored : evaluated.SourceRestoredChart) : PrimitivePoint :=
  restored.connectorData.sourceTotal

/-- The retained edge correcting the pullback total to the source total. -/
abbrev connector (restored : evaluated.SourceRestoredChart) : PrimitivePoint :=
  restored.connectorData.connector

/-- The cached endpoint drift bound. -/
abbrev error (restored : evaluated.SourceRestoredChart) : Coordinate :=
  restored.connectorData.error

/-- The cached area contribution of the source-restoring edge. -/
abbrev connectorArea (restored : evaluated.SourceRestoredChart) : Gaussian :=
  restored.connectorData.connectorArea

/-- The cached source total is the actual source endpoint increment. -/
theorem sourceTotal_eq (restored : evaluated.SourceRestoredChart) :
    restored.sourceTotal = sourceIncrement (interval := interval) source otherSource :=
  restored.connectorLaws.sourceTotal_eq

/-- The connector is the source total minus the retained pullback total. -/
theorem connector_eq (restored : evaluated.SourceRestoredChart) :
    restored.connector = restored.sourceTotal.sub restored.retained.summary.totalValue :=
  restored.connectorLaws.connector_eq

/-- The drift bound equals the request's actual increment error. -/
theorem error_eq (restored : evaluated.SourceRestoredChart) :
    restored.error = incrementError (index := index) request :=
  restored.connectorLaws.error_eq

/-- The endpoint drift is strictly below the source ribbon target. -/
theorem error_paid (restored : evaluated.SourceRestoredChart) :
    restored.error < sourceRibbonTarget requested :=
  restored.connectorLaws.error_paid

/-- Each connector component has squared norm at most the cached drift error. -/
theorem connector_bounded (restored : evaluated.SourceRestoredChart) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded restored.connector restored.error :=
  restored.connectorLaws.connector_bounded

/-- The path is the first restored path followed by the source connector. -/
theorem path_eq (restored : evaluated.SourceRestoredChart) :
    restored.path = restored.retained.path ++ [restored.connector] :=
  restored.summaryLaws.path_eq

/-- The summary total is exactly the cached source total. -/
theorem total_eq (restored : evaluated.SourceRestoredChart) :
    restored.summary.totalValue = restored.sourceTotal :=
  restored.summaryLaws.total_eq

/-- The connector area is the edge area from the retained pullback total to the source total. -/
theorem connectorArea_eq (restored : evaluated.SourceRestoredChart) :
    restored.connectorArea = edgeArea restored.retained.summary.totalValue restored.sourceTotal :=
  restored.summaryLaws.connectorArea_eq

/-- The new summary area is the retained chart area plus the cached connector area. -/
theorem area_eq (restored : evaluated.SourceRestoredChart) :
    restored.summary.areaValue = restored.retained.summary.areaValue + restored.connectorArea :=
  restored.summaryLaws.area_eq

/-- The bound is twice the retained chart bound plus the magnitude-weighted source-connector error. -/
theorem bound_eq (restored : evaluated.SourceRestoredChart) :
    restored.bound = 2 * (restored.retained.bound + 4 *
      sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) * restored.error) :=
  restored.summaryLaws.bound_eq

/-- The centered source area and twice-restored summary area satisfy the retained bound. -/
theorem bounded (restored : evaluated.SourceRestoredChart) :
    normSq (evaluated.sourceCenteredArea - restored.summary.areaValue) ≤ restored.bound :=
  restored.summaryLaws.bounded

end Evaluation.SourceRestoredChart

end

open Purelib.Riemann in
open Purelib.Integration in
open Purelib.Data in
/-- Append a paid source-endpoint correction to the retained pullback chart.

The construction reuses its existing summary, computes the source drift once and retains the exact source total and the
enlarged area-error bound. -/
@[expose] def Evaluation.restoreSourceChart (evaluated : Evaluation request source otherSource first second) :
  evaluated.SourceRestoredChart := by
  let retained := evaluated.restoreChart
  let sourceTotal := sourceIncrement (interval := interval) source otherSource
  let connector := sourceTotal.sub retained.summary.totalValue
  let error := incrementError (index := index) request
  have connectorBound : PrimitiveAreaBounds.PrimitivePoint.Bounded (connector) error := by
    change PrimitiveAreaBounds.PrimitivePoint.Bounded (((sourceIncrement (interval := interval) source
      otherSource).sub retained.summary.totalValue)) _
    rw [retained.total_eq]
    exact Evaluation.source_increment_error request source otherSource first second evaluated retained.increments
  let connectorSummary := Summary.build [connector]
  let summary := Path.PairedAreaBlocks.Summary.append retained.summary connectorSummary
  have connectorTotal : connectorSummary.totalValue = connector := by
    apply congrArg₂ PrimitivePoint.mk <;> change _ + 0 = _ <;> exact add_zero _
  have connectorZero : connectorSummary.areaValue = 0 := by
    change edgeArea connector PrimitivePoint.zero + 0 = 0
    simp only [edgeArea, PrimitivePoint.zero, mul_zero, zero_mul, sub_self, add_zero, -eq_self, -iff_self]
    rfl
  have total : summary.totalValue = sourceTotal := by
    change retained.summary.totalValue.add connectorSummary.totalValue = _
    rw [connectorTotal]
    apply congrArg₂ PrimitivePoint.mk <;> dsimp only [connector, sourceTotal, sourceIncrement, PrimitivePoint.add,
      PrimitivePoint.sub, -eq_self, -iff_self] <;> ring1
  let connectorArea := edgeArea retained.summary.totalValue sourceTotal
  have connectorAreaEq : connectorArea = edgeArea retained.summary.totalValue connector := by
    dsimp only [connectorArea, connector, edgeArea, PrimitivePoint.sub, -eq_self, -iff_self]
    ring1
  have area : summary.areaValue = retained.summary.areaValue + connectorArea := by
    change retained.summary.areaValue + connectorSummary.areaValue +
      edgeArea retained.summary.totalValue connectorSummary.totalValue = _
    rw [connectorZero, connectorTotal, add_zero, ← connectorAreaEq]
  have magnitudeBound := Evaluation.RestoredChart.total_magnitude request source otherSource first second evaluated
    retained
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at magnitudeBound
  have magnitude : PrimitiveAreaBounds.PrimitivePoint.Bounded (retained.summary.totalValue)
      (sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested)) :=
    ⟨(le_add_of_nonneg_right (Gaussian.Basic.Canonical.normSq_nonneg _)).trans magnitudeBound,
      (le_add_of_nonneg_left (Gaussian.Basic.Canonical.normSq_nonneg _)).trans magnitudeBound⟩
  have connectorPaid := PrimitiveAreaBounds.PrimitivePoint.area_bound magnitude connectorBound
  rw [← connectorAreaEq, ← Gaussian.Norm.Basic.normSq_eq_canonical] at connectorPaid
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_two
    (evaluated.sourceCenteredArea - retained.summary.areaValue) connectorArea).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
        retained.bounded connectorPaid) (by decide))
  have bounded : normSq (evaluated.sourceCenteredArea - summary.areaValue) ≤
      2 * (retained.bound + 4 * sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) *
        error) := by
    rw [area, show evaluated.sourceCenteredArea - (retained.summary.areaValue + connectorArea) =
      (evaluated.sourceCenteredArea - retained.summary.areaValue) - connectorArea by ring1]
    exact estimate
  exact
    { retained := retained
      connectorData :=
        { sourceTotal := sourceTotal
          connector := connector
          error := error
          connectorArea := connectorArea }
      path := retained.path ++ [connector]
      summary := summary
      bound := 2 * (retained.bound + 4 *
        sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) * error)
      connectorLaws :=
        { sourceTotal_eq := rfl
          connector_eq := rfl
          error_eq := rfl
          error_paid := incrementError_paid request evaluated.later
          connector_bounded := connectorBound }
      summaryLaws :=
        { path_eq := rfl
          total_eq := total
          connectorArea_eq := rfl
          area_eq := area
          bound_eq := rfl
          bounded := bounded } }

open Purelib.Curves in
open Purelib.Integration in
/-- The twice-restored chart total equals the actual dyadic source increment total. -/
theorem Evaluation.SourceRestoredChart.source_total
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.SourceRestoredChart) :
    restored.summary.totalValue = Path.PairedIncrementArea.total (DyadicPairedPrimitivePaths.increments
      (sourceValues source otherSource)
        depth interval.edge.left.parameter interval.edge.right.parameter) := by
  rw [restored.total_eq, restored.sourceTotal_eq, DyadicPairedPrimitivePaths.increments_total]
  rfl

open Purelib.Data in
/-- Replacing the actual drift by the ribbon target bounds the retained restoration error. -/
theorem Evaluation.SourceRestoredChart.bound_prepared
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.SourceRestoredChart) :
    restored.bound ≤ 2 * (restored.retained.bound + 4 *
      sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) * sourceRibbonTarget
        requested) := by
  have driftPositive : 0 < sourceRibbonTarget requested :=
    Field.div_pos_direct (Field.div_pos_direct request.chart.positive (by decide))
      (by decide)
  have magnitudeNonnegative : 0 ≤ sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested)
    :=
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (add_nonneg data.sourceSlope_nonnegative
      otherData.sourceSlope_nonnegative)
      (Arithmetic.mul_nonneg_direct (by decide) driftPositive.le))
  rw [restored.bound_eq]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct le_rfl
      (Arithmetic.mul_le_mul_of_nonneg_left_direct restored.error_paid.le
      (Arithmetic.mul_nonneg_direct (by decide) magnitudeNonnegative))) (by decide)

open Purelib.Riemann in
open Purelib.Curves in
open Purelib.Integration in
open Purelib.Data in
/-- The actual source increment area satisfies the twice-restored chart's cached bound. -/
theorem Evaluation.SourceRestoredChart.source_bounded
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.SourceRestoredChart) :
    normSq (Path.PairedIncrementArea.area
      (DyadicPairedPrimitivePaths.increments
      (sourceValues source otherSource)
        depth interval.edge.left.parameter interval.edge.right.parameter) -
      restored.summary.areaValue) ≤ restored.bound := by
  rw [DyadicPairedPrimitivePaths.increments_area,
    ← Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero, ← evaluated.sourceArea_eq,
    ← evaluated.source_centered_decomposition]
  exact restored.bounded

open Purelib.Curves in
/-- The preparation-only coefficient paying both endpoint corrections linearly in the requested target. -/
@[expose] def restorationRate (prepared : SourceChartRequest
  regular geometry target floor) : Coordinate :=
  4 + 4 * (4 * (8 * ((CommonChartAreas.SourceChartRequest.magnitude prepared) + 1))
    * 40) +
    16 * (data.sourceSlope + otherData.sourceSlope + 2)

open Purelib.Curves in
open Purelib.Data in
/-- The prepared restoration coefficient is nonnegative. -/
theorem restorationRate_nonnegative (prepared :
  SourceChartRequest regular geometry target floor) :
    0 ≤ restorationRate prepared := by
  exact add_nonneg (add_nonneg (by decide) (Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (CommonChartAreas.SourceChartRequest.magnitude_nonnegative
        prepared) (by decide)))) (by decide +kernel))))
    (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (add_nonneg (add_nonneg data.sourceSlope_nonnegative otherData.sourceSlope_nonnegative) (by decide)))

open Purelib.Data in
/-- Dividing a nonnegative rational by a divisor at least one cannot increase it. -/
private theorem divide_le_self {value divisor : Coordinate} (nonnegative : 0 ≤ value) (oneLe : 1 ≤ divisor) :
    value / divisor ≤ value := by
  have bound := Field.div_le_div_of_nonneg_left_direct nonnegative (by decide : (0 : Coordinate) < 1)
    oneLe
  exact bound.trans_eq (by change value * 1 = value; exact mul_one _)

open Purelib.Curves in
open Purelib.Data in
/-- Pay the complete restoration error linearly in a target at most one.

For a positive target bounded by one, the retained chart bound is at most the preparation-only restoration coefficient
times that target. -/
theorem Evaluation.SourceRestoredChart.bound_linear
    (evaluated : Evaluation request source otherSource first second) (restored : evaluated.SourceRestoredChart)
    (positive : 0 < requested) (small : requested ≤ 1) :
    restored.bound ≤ restorationRate prepared * requested := by
  have quarterPositive := Field.div_pos_direct positive (by decide : (0 : Coordinate) < 4)
  have sixteenthPositive := Field.div_pos_direct quarterPositive (by decide : (0 : Coordinate) < 4)
  have firstLe := divide_le_self positive.le (by decide : (1 : Coordinate) ≤ 4)
  have secondLe := (divide_le_self quarterPositive.le (by decide : (1 : Coordinate) ≤ 4)).trans firstLe
  have sourceLe : sourceRibbonTarget requested ≤ requested :=
    (divide_le_self sixteenthPositive.le (by decide : (1 : Coordinate) ≤ 4)).trans secondLe
  have chartLe := (divide_le_self sixteenthPositive.le (by decide : (1 : Coordinate) ≤ 2)).trans secondLe
  have sourceNonnegative : 0 ≤ sourceRibbonTarget requested := (Field.div_pos_direct
    sixteenthPositive (by decide)).le
  have magnitudeEq : CommonChartAreas.SourceChartRequest.magnitude
    request.chart.refined = (CommonChartAreas.SourceChartRequest.magnitude
    prepared) := by
    rw [show request.chart.refined = CommonChartAreas.SourceChartRequest.withTarget
      prepared request.chart.budget.tolerance request.chart.budget.positive
      from request.chart.refined_eq]
    exact CommonChartAreas.SourceChartRequest.withTarget_magnitude prepared _ _
  have coefficientNonnegative : 0 ≤ 4 * (8 *
    ((CommonChartAreas.SourceChartRequest.magnitude prepared) + 1)) * 40 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (CommonChartAreas.SourceChartRequest.magnitude_nonnegative
        prepared) (by decide)))) (by decide +kernel)
  have retained : restored.retained.bound ≤
      2 * (requested + (4 * (8 * ((CommonChartAreas.SourceChartRequest.magnitude
        prepared) + 1)) * 40) * requested) := by
    rw [restored.retained.bound_eq, magnitudeEq,
      show 4 * (8 * ((CommonChartAreas.SourceChartRequest.magnitude prepared) + 1))
        * (40 * (((requested / 4) / 4) / 2)) =
        (4 * (8 * ((CommonChartAreas.SourceChartRequest.magnitude prepared) + 1)) *
          40) * (((requested / 4) / 4) / 2) by ring1]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct le_rfl
        (Arithmetic.mul_le_mul_of_nonneg_left_direct chartLe coefficientNonnegative)) (by decide)
  have magnitudeLe : sourceTotalMagnitude (data := data) (otherData := otherData) (requested := requested) ≤
      2 * (data.sourceSlope + otherData.sourceSlope + 2) := by
    unfold sourceTotalMagnitude
    have inner := Arithmetic.mul_le_mul_of_nonneg_left_direct (sourceLe.trans small) (by
        decide : (0 : Coordinate) ≤ 2)
    rw [mul_one] at inner
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct le_rfl inner) (by decide)
  have sourceCoefficient : 0 ≤ 4 * (2 * (data.sourceSlope + otherData.sourceSlope + 2)) :=
    Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.mul_nonneg_direct (by
      decide)
      (add_nonneg (add_nonneg data.sourceSlope_nonnegative otherData.sourceSlope_nonnegative) (by decide)))
  have sourceCost := (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct magnitudeLe (by decide : (0 : Coordinate) ≤ 4))
      sourceNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceLe sourceCoefficient)
  have bound := (Evaluation.SourceRestoredChart.bound_prepared request source otherSource first second evaluated
    restored).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      retained sourceCost) (by decide : (0 : Coordinate) ≤ 2))
  exact bound.trans_eq (by unfold restorationRate; ring1)

open Purelib.Integration in
open Purelib.Data in
set_option genInjectivity false in
/-- Retain a finite path replacement with the exact original increment total.

Both paths have cached summaries, and the retained bound compares their complete cumulative areas, including all
internal cross terms. -/
structure PathReplacement (original : List PrimitivePoint) where
  /-- The cached summary of the original increment list. -/ source : Summary original
  /-- The actual replacement increment list. -/ path : List PrimitivePoint
  /-- The cached summary of the replacement increment list. -/ chart : Summary path
  /-- The replacement and original cached summaries have exactly the same total. -/ total_eq : chart.totalValue =
    source.totalValue
  /-- The retained squared-error bound on complete cumulative areas. -/ bound : Coordinate
  /-- The two cached areas satisfy the retained squared-error bound. -/ bounded : normSq
    (source.areaValue - chart.areaValue) ≤ bound

constructive_injectivity PathReplacement

open Purelib.Integration in
open Purelib.Data in
/-- Concatenate two retained path replacements and their cached summaries.

Exact equality of the two increment totals cancels the cross-area discrepancy. The combined squared-error bound is twice
the sum of the component bounds. -/
@[expose] def PathReplacement.append {left right : List PrimitivePoint}
    (first : PathReplacement left) (second : PathReplacement right) : PathReplacement (left ++ right) := by
  let source := Path.PairedAreaBlocks.Summary.append first.source second.source
  let chart := Path.PairedAreaBlocks.Summary.append first.chart second.chart
  have total : chart.totalValue = source.totalValue :=
    congrArg₂ PrimitivePoint.add first.total_eq second.total_eq
  have area : source.areaValue - chart.areaValue =
      (first.source.areaValue - first.chart.areaValue) + (second.source.areaValue - second.chart.areaValue) := by
    change first.source.areaValue + second.source.areaValue + edgeArea first.source.totalValue second.source.totalValue
      -
      (first.chart.areaValue + second.chart.areaValue + edgeArea first.chart.totalValue second.chart.totalValue) = _
    rw [first.total_eq, second.total_eq]
    ring1
  have bounded := (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      first.bounded second.bounded) (by decide))
  exact ⟨source, first.path ++ second.path, chart, total, 2 * (first.bound + second.bound),
    (congrArg normSq area).trans_le bounded⟩

open Purelib.Integration in
/-- Transport the original path along an exact list equality while retaining the replacement and its summary. -/
@[expose] def PathReplacement.readback {left right : List PrimitivePoint} (equal : left = right)
    (replacement : PathReplacement left) : PathReplacement right :=
  ⟨⟨replacement.source.totalValue, replacement.source.total_eq.trans (congrArg Path.PairedIncrementArea.total equal),
      replacement.source.areaValue, replacement.source.area_eq.trans (congrArg Path.PairedIncrementArea.area equal)⟩,
    replacement.path, replacement.chart, replacement.total_eq, replacement.bound, replacement.bounded⟩

open Purelib.Integration in
open Purelib.Data in
/-- Join an ordered finite bank of replacements by cached concatenation.

The empty bank gives the empty path; each successor preserves occurrence order and uses the same two-summand area bound
as append. -/
@[expose] def PathReplacement.join : {n : Nat} → (paths : Fin n → List PrimitivePoint) →
    ((i : Fin n) → PathReplacement (paths i)) → PathReplacement (List.ofFn paths).flatten
  | 0, _, _ => ⟨Summary.build [], [], Summary.build [],
      rfl, 0, by change normSq (0 - 0) ≤ 0; decide⟩
  | n + 1, paths, entries => by
    exact PathReplacement.readback (by rw [List.OfFn.Basic.ofFn_succ, List.flatten_cons])
      ((entries 0).append (join (fun i : Fin n => paths i.succ) (fun i => entries i.succ)))

/-- The finite concatenation coefficient, zero for an empty bank and twice one plus the previous coefficient otherwise.
-/
@[expose] def PathReplacement.joinRate : Nat → Coordinate
  | 0 => 0
  | n + 1 => 2 * (1 + joinRate n)

section
open Purelib.Data
/-- The finite concatenation coefficient is nonnegative. -/
theorem PathReplacement.joinRate_nonnegative (n : Nat) : 0 ≤ joinRate n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (by decide) ih)

/-- A common allowance bounds the joined replacement error by the concatenation coefficient times that allowance. -/
theorem PathReplacement.join_bound {n : Nat} (paths : Fin n → List PrimitivePoint)
    (entries : (i : Fin n) → PathReplacement (paths i)) {allowance : Coordinate}
    (bounded : ∀ i, (entries i).bound ≤ allowance) :
    (join paths entries).bound ≤ joinRate n * allowance := by
  induction n with
  | zero => change 0 ≤ 0 * allowance; rw [zero_mul]
  | succ n ih =>
    change 2 * ((entries 0).bound + (join (fun i : Fin n => paths i.succ) (fun i => entries i.succ)).bound) ≤ _
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (bounded 0)
      (ih _ _ (fun i => bounded i.succ))) (by decide)).trans_eq (by
        change 2 * (allowance + joinRate n * allowance) = 2 * (1 + joinRate n) * allowance
        ring1)

end

open Purelib.Approximation in
set_option genInjectivity false in
/-- Retain a positive allowance paying both count and concatenation losses.

The allowance is the minimum of the per-term count payment and the weighted join payment, with strict certificates for
both products. -/
structure PathReplacement.JoinBudget (count : Nat) (target : Coordinate) where
  /-- The cached finite concatenation coefficient. -/ rate : Coordinate
  /-- The cached coefficient equals the recursive join rate for this count. -/ rate_eq : rate = joinRate count
  /-- The positive per-replacement allowance paying both finite losses. -/ allowance : Coordinate
  /-- The allowance is exactly the minimum of the count payment and weighted half-target payment. -/ allowance_eq :
    allowance = min (Rational.Budget.Aggregate.perTerm target count)
    (Rational.Budget.Weighted.allowance (target / 2) rate)
  /-- The retained allowance is strictly positive. -/ positive : 0 < allowance
  /-- The count squared times the allowance is strictly below the target. -/ count_paid : (count : Coordinate) * ((count
    : Coordinate) * allowance) < target
  /-- The concatenation coefficient times the allowance is strictly below the target. -/ join_paid : rate * allowance <
    target

constructive_injectivity PathReplacement.JoinBudget

open Purelib.Approximation in
open Purelib.Data in
/-- Compute a positive allowance paying both finite join losses.

The construction takes the minimum of explicit count and weighted allowances and also handles an empty bank. -/
@[expose] def PathReplacement.JoinBudget.build (count : Nat) (target : Coordinate) (positive : 0 < target) : JoinBudget
  count target := by
  let rate := joinRate count
  have nonnegative := joinRate_nonnegative count
  have halfPositive := Field.div_pos_direct positive (by decide : (0 : Coordinate) < 2)
  let allowance := min (Rational.Budget.Aggregate.perTerm target count) (Rational.Budget.Weighted.allowance (target / 2)
    rate)
  have countNonnegative : (0 : Coordinate) ≤ (count : Coordinate) := Fraction.Cast.Order.natCast_le_direct
    (Nat.zero_le count)
  have countPaid := (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left
      (Rational.Budget.Aggregate.perTerm target count)
      (Rational.Budget.Weighted.allowance (target / 2) rate)) countNonnegative) countNonnegative).trans_lt
      (Rational.Budget.Aggregate.count_mul_perTerm_lt positive count)
  have halfEq : target / 2 + target / 2 = target :=
    (by ring1 : target / 2 + target / 2 = target / 2 * 2).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (by
      decide))
  have halfLess := (Fraction.Field.zero_add _ ▸ Arithmetic.add_lt_add_right_direct halfPositive
    _).trans_eq halfEq
  exact ⟨rate, rfl, allowance, rfl,
    Basic.lt_min (Rational.Budget.Aggregate.perTerm_positive positive count)
      (Rational.Budget.Weighted.allowance_positive halfPositive nonnegative),
    countPaid, ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _)
      nonnegative).trans
      (Rational.Budget.Weighted.mul_allowance_le halfPositive.le nonnegative)).trans_lt halfLess⟩

open Purelib.Riemann in
open Purelib.Curves in
open Purelib.Integration in
/-- Retain the actual dyadic source path and its twice-restored chart replacement.

The cached centered source area and exact source total supply the original summary, and the restored chart is
constructed once and reused. -/
@[expose] def Evaluation.sourceReplacement (evaluated : Evaluation request source otherSource first second) :
    PathReplacement (DyadicPairedPrimitivePaths.increments
      (sourceValues source otherSource)
      depth interval.edge.left.parameter interval.edge.right.parameter) := by
  let restored := evaluated.restoreSourceChart
  let sourceSummary : Summary (DyadicPairedPrimitivePaths.increments
      (sourceValues source otherSource)
        depth interval.edge.left.parameter interval.edge.right.parameter) :=
    ⟨restored.sourceTotal, restored.total_eq.symm.trans
      (Evaluation.SourceRestoredChart.source_total request source otherSource first second evaluated restored),
      evaluated.sourceCenteredArea, by
        rw [DyadicPairedPrimitivePaths.increments_area, ←
          Periods.DyadicBilinearBoundaryRibbon.dyadicArea_zero,
          ← evaluated.sourceArea_eq, ← evaluated.source_centered_decomposition]⟩
  exact ⟨sourceSummary, restored.path, restored.summary, restored.total_eq, restored.bound, restored.bounded⟩

/-- For a positive target at most one, the source replacement bound is at most the prepared restoration rate times that
target. -/
theorem Evaluation.sourceReplacement_bound
    (evaluated : Evaluation request source otherSource first second) (positive : 0 < requested) (small : requested ≤ 1)
      :
    evaluated.sourceReplacement.bound ≤ restorationRate prepared * requested :=
  Evaluation.SourceRestoredChart.bound_linear request source otherSource first second evaluated
    evaluated.restoreSourceChart positive small

end SourceComparisonRequest
end Purelib.Riemann.Normalization.ReciprocalDiskCommonSourceCharts
