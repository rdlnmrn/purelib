module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodGreen
import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodGreen.Direct
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodPhysical
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodCalibration
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodWinding
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side.Angular
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Enclosure
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Gauss–Bonnet for the caller's original rational graph-strip metric -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Approximation.Rational.Request
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (Index)
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Prepared (UncutAngular)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}

namespace PeriodEulerReading

/-- The positive raw Green and winding tolerances selected by the original squared request. -/
@[expose] public def tolerance (request : Observation.Request) : Rational :=
  Square.pairTarget 4 1 request.targetSq

/-- The selected raw tolerance is positive. -/
public theorem tolerance_positive (request : Observation.Request) : 0 < tolerance request :=
  Square.pairTarget_pos (by decide +kernel) (by decide +kernel) request.positive

/-- Allocate the original raw winding tolerance to its four comparisons. -/
@[expose] public def windingTolerance (request : Observation.Request) : Rational := tolerance request / 8

/-- The angular word, its calibration, and both native component totals have positive requests. -/
public theorem windingTolerance_positive (request : Observation.Request) : 0 < windingTolerance request :=
  Field.div_pos_direct (tolerance_positive request) (by decide +kernel)

end PeriodEulerReading

open PeriodEulerReading (tolerance tolerance_positive windingTolerance windingTolerance_positive)

/-- Bound the velocity-dependent angular data of an original directed strip side. -/
public abbrev SideBounds (checked : Prepared strip cuts depth) (metric : Field) (side : Index) :=
  Boundary.Side.AngularBounds ((Boundary.ofSlab checked.uncut checked.uncutCell).get side) metric

/-- The determinant floor and ceiling used in both original density and winding estimates. -/
private def determinantDomain {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials}
    {curvature : Curvature.Expressions connection} {chart : RationalMap.Expressions strip.forward}
    {admission : MetricAdmission strip metric} (bounds : PeriodGreenBounds checked curvature chart admission) :
    Interval.Bounds :=
  ⟨bounds.lower, max 1 bounds.upper, bounds.unit.trans (Basic.le_max_left _ _)⟩

/-- Every original metric determinant is in the same interval as the Euclidean parameter. -/
private theorem determinantDomain_covers {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials} {curvature : Curvature.Expressions connection}
    {chart : RationalMap.Expressions strip.forward} {admission : MetricAdmission strip metric}
    (bounds : PeriodGreenBounds checked curvature chart admission) (point : Point Rational)
    (inside : strip.Contains point) : (determinantDomain bounds).Contains (metric.formAt point).determinant :=
  ⟨(bounds.determinantBounds point inside).1,
    (bounds.determinantBounds point inside).2.trans (Basic.le_max_right _ _)⟩

/-- The four bounds retain the original side rates and corner rates together with their exact owners. -/
private def angularScale (checked : Prepared strip cuts depth) (metric : Field)
    (domain : Interval.Bounds) (sides : ∀ side : Index, SideBounds checked metric side) (side : Index) :
    Rational :=
  max 0 (PeriodFrame.sideComparisonBudget domain (sides side).speed (sides side).angular) +
    max 0 (PeriodFrame.cornerComparisonScale checked metric domain side)

/-- The sum of the component rates bounds either four-term normalized component sum. -/
public def angularRate (checked : Prepared strip cuts depth) (metric : Field)
    (domain : Interval.Bounds) (sides : ∀ side : Index, SideBounds checked metric side) : Rational :=
  (List.ofFn (angularScale checked metric domain sides)).sum

/-- Select a period or spatial stage from its original rational rate. -/
private abbrev rateDepth := Plane.Metric.Turning.Period.Budget.halfDepth

/-- Any sufficiently late stage pays the original rate at the requested radius. -/
private abbrev rate_paid := Plane.Metric.Turning.Period.Budget.halfDepth_paid

namespace PeriodEulerPrepared

set_option genInjectivity false in
/-- Retained positive determinant domain covering every strip point and the Euclidean parameter. -/
public structure DeterminantDomain (strip : GraphStrip) (metric : Field) where
  /-- The displayed domain contains the original determinant and one. -/
  bounds : Interval.Bounds
  /-- The lower endpoint of the determinant domain is positive. -/
  positive : 0 < bounds.lower
  /-- The Euclidean parameter is in the same domain. -/
  containsOne : bounds.Contains 1
  /-- The determinant bounds refer to every point of the original strip. -/
  covered : ∀ point, strip.Contains point → bounds.Contains (metric.formAt point).determinant

set_option genInjectivity false in
/-- Depth and tolerance payment bounds for the selected auxiliary period grid. -/
public structure Budget {checked : Prepared strip cuts depth} {metric : Field}
    {admission : MetricAdmission strip metric} {grid : QuarterPeriod.Quadrature}
    {sources : PeriodEulerSources checked metric grid}
    (greenBounds : PeriodGreenBounds checked sources.curvature sources.chart admission)
    (domain : Interval.Bounds) (sides : ∀ side : Index, SideBounds checked metric side)
    (request : Observation.Request) : Prop where
  /-- The original auxiliary depth pays the Green defect. -/
  greenDepth : greenBounds.requestDepth (tolerance request) ≤ grid.depth
  /-- The original auxiliary depth pays the sum of the angular component rates. -/
  angularPaid : (1 / 2 : Rational) ^ grid.depth * angularRate checked metric domain sides ≤ windingTolerance request
  /-- The selected depth pays the original unit-turn comparison. -/
  calibrationDepth : UncutAngular.calibrationDepth (windingTolerance request) ≤ grid.depth

set_option genInjectivity false in
/-- Containment of the original strip graphs in the supplied physical ambient rectangle. -/
public structure Enclosure (strip : GraphStrip) (ambient : Box) : Prop where
  /-- The physical rectangle's horizontal interval is literally the original strip interval. -/
  across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper
  /-- The original graphs are contained in the physical rectangle. -/
  enclosed : ∀ x, strip.horizontal.Contains x → ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper

end PeriodEulerPrepared

set_option genInjectivity false in
/-- A complete geometry-specific preparation for one original metric and accuracy request.

It retains the selected auxiliary depth, the exact chart and connection
expressions, and the side bounds establishing the angular error budget.
The same admission certifies the directions of the original frame.
-/
public structure PeriodEulerPrepared (checked : Prepared strip cuts depth) (metric : Field)
    (ambient : Box) (request : Observation.Request) where
  /-- The original metric's checked denominator and positivity floors. -/
  admission : MetricAdmission strip metric
  /-- The auxiliary tags common to all original observations. -/
  grid : QuarterPeriod.Quadrature
  /-- The original selected curvature and boundary sources. -/
  sources : PeriodEulerSources checked metric grid
  /-- Green discrepancy rate from the same original metric and chart. -/
  greenBounds : PeriodGreenBounds checked sources.curvature sources.chart admission
  /-- Positive determinant interval covering the strip and the Euclidean parameter. -/
  determinant : PeriodEulerPrepared.DeterminantDomain strip metric
  /-- The four actual original smooth side bounds. -/
  sides : ∀ side : Index, SideBounds checked metric side
  /-- Depth and tolerance payment bounds for the selected period grid. -/
  budget : PeriodEulerPrepared.Budget greenBounds determinant.bounds sides request
  /-- Physical ambient rectangle enclosure of the original strip graphs. -/
  enclosure : PeriodEulerPrepared.Enclosure strip ambient

namespace PeriodEulerPrepared

/-- The displayed domain contains the original determinant and one. -/
public abbrev domain {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) : Interval.Bounds :=
  prepared.determinant.bounds

/-- The lower endpoint of the determinant domain is positive. -/
public theorem domainPositive {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) : 0 < prepared.domain.lower :=
  prepared.determinant.positive

/-- The Euclidean parameter is in the same domain. -/
public theorem containsOne {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) : prepared.domain.Contains 1 :=
  prepared.determinant.containsOne

/-- The determinant bounds refer to every point of the original strip. -/
public theorem covered {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) (point : Point Rational)
    (inside : strip.Contains point) : prepared.domain.Contains (metric.formAt point).determinant :=
  prepared.determinant.covered point inside

/-- The original auxiliary depth pays the Green defect. -/
public theorem greenDepth {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) :
    prepared.greenBounds.requestDepth (tolerance request) ≤ prepared.grid.depth :=
  prepared.budget.greenDepth

/-- The original auxiliary depth pays the sum of the angular component rates. -/
public theorem angularPaid {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) :
    (1 / 2 : Rational) ^ prepared.grid.depth * angularRate checked metric prepared.domain prepared.sides ≤
      windingTolerance request :=
  prepared.budget.angularPaid

/-- The selected depth pays the original unit-turn comparison. -/
public theorem calibrationDepth {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) :
    UncutAngular.calibrationDepth (windingTolerance request) ≤ prepared.grid.depth :=
  prepared.budget.calibrationDepth

/-- The physical rectangle's horizontal interval is literally the original strip interval. -/
public theorem across {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) :
    ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper :=
  prepared.enclosure.across

/-- The original graphs are contained in the physical rectangle. -/
public theorem enclosed {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) (x : Rational)
    (inside : strip.horizontal.Contains x) :
    ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper :=
  prepared.enclosure.enclosed x inside

/-- Select the period grid and original sources for any checked positive metric and positive observation request. -/
@[noinline] public def ofMetric (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x → ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (request : Observation.Request) : PeriodEulerPrepared checked metric ambient request := by
  let chart := RationalMap.Expressions.ofMap strip.forward
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  let within (point : Point Rational) (inside : strip.Contains point) : ambient.Contains ⟨point.x, point.y⟩ :=
    contains_in_rect across enclosed ⟨point.x, point.y⟩ inside
  let bounds := PeriodGreenBounds.ofMetric checked curvature chart admission ambient within
  let domain := determinantDomain bounds
  let sideBounds := DependentVector.ofFn fun side : Index => checked.uncutAngularBounds admission ambient within side
  let sides := sideBounds.get
  let green := bounds.requestDepth (tolerance request)
  let rate := angularRate checked metric domain sides
  let winding := rateDepth rate (windingTolerance request)
  let calibration := UncutAngular.calibrationDepth (windingTolerance request)
  let stage := max green (max winding calibration)
  let grid := QuarterPeriod.Quadrature.build stage
  let sources := PeriodEulerSources.ofExpressions checked admission grid ambient within chart curvature
  have gridDepth : grid.depth = stage := QuarterPeriod.Quadrature.build_depth _
  have greenPaid : green ≤ grid.depth := (Data.Nat.Order.le_max_left _ _).trans_eq gridDepth.symm
  have angles : winding ≤ grid.depth :=
    ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans_eq gridDepth.symm
  have calibrated : calibration ≤ grid.depth :=
    ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)).trans_eq gridDepth.symm
  have covered := determinantDomain_covers bounds
  exact ⟨admission, grid, sources, bounds,
    ⟨domain, bounds.positive, ⟨bounds.unit, Basic.le_max_left _ _⟩, covered⟩, sides,
    ⟨greenPaid, (Fraction.Field.mul_comm _ _).trans_le (rate_paid rate _ (windingTolerance_positive request) angles),
      calibrated⟩, ⟨across, enclosed⟩⟩

end PeriodEulerPrepared

set_option genInjectivity false in
/-- The signed original metric observations and their paid Green and winding residuals. -/
public structure PeriodEulerReading {ambient : Box} {request : Observation.Request}
    (prepared : PeriodEulerPrepared checked metric ambient request) where
  /-- The actual framed winding word and canonical period used to pay the result. -/
  angular : UncutAngular prepared.sources.frame.frame 1
  /-- The actual tags shared by the original smooth and corner samples. -/
  clock : QuarterPeriod.Quadrature
  /-- The selected stage of the original framed winding word. -/
  stage : Nat
  /-- The fineness bound satisfied by the actual native and physical selection. -/
  nativeTolerance : Rational
  /-- Original curvature observations and both separate directed boundary contributions. -/
  observations : PeriodEulerPhysicalSamples prepared.sources ambient nativeTolerance request.targetSq
  /-- The original boundary samples use exactly this clock. -/
  clock_eq : observations.signed.clock = clock.cells
  /-- The original curvature and connection terms pay the signed Green request. -/
  greenPaid : Fraction.abs (observations.signed.curvature.total + observations.signed.connection) ≤ tolerance request
  /-- The original moving and fixed metric turns pay the Euler winding request. -/
  windingPaid : Fraction.abs (observations.signed.angular + observations.signed.corner -
    (checked.slabs.triangulation.eulerCharacteristic : Rational) * prepared.grid.fullTurnDenominator) ≤
      tolerance request

namespace PeriodEulerReading

variable {ambient : Box} {request : Observation.Request}
variable {prepared : PeriodEulerPrepared checked metric ambient request}

/-- Gaussian curvature of the original metric, in full Euclidean turns. -/
@[expose] public def curvature (reading : PeriodEulerReading prepared) : Rational :=
  reading.observations.signed.curvatureTurns

/-- Geodesic curvature of the original metric on the directed smooth sides, in full turns. -/
@[expose] public def geodesic (reading : PeriodEulerReading prepared) : Rational :=
  reading.observations.signed.geodesicTurns

/-- Signed fixed-metric turning of the original four vertices, in full turns. -/
@[expose] public def corners (reading : PeriodEulerReading prepared) : Rational :=
  reading.observations.signed.cornerTurns

/-- The exact signed readings jointly pay the requested squared Euler accuracy. -/
public theorem paid (reading : PeriodEulerReading prepared) :
    (reading.curvature + reading.geodesic + reading.corners -
      (checked.slabs.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq :=
  reading.observations.signed.paid request reading.greenPaid reading.windingPaid

end PeriodEulerReading

/-- Compare the exact normalized original four-term fold with the same four framed directions. -/
private theorem componentFold_error_le (first last rate : Index → Rational) (quarter width : Rational)
    (paid : ∀ side, Fraction.abs (first side / quarter - last side) ≤ width * rate side) :
    Fraction.abs ((List.ofFn first).sum / quarter - (List.ofFn last).sum) ≤ width * (List.ofFn rate).sum := by
  let indices := List.ofFn (fun side : Index => side)
  have ofFn (term : Index → Rational) : (List.ofFn term).sum = (indices.map term).sum :=
    congrArg List.sum (map_ofFn (function := fun side : Index => side) (transform := term)).symm
  rw [ofFn first, ofFn last, ofFn rate, Fraction.Field.div_eq_mul_inv_direct, ← sum_mul_right]
  have folded := sum_sub_le (fun side => first side * quarter⁻¹) last (fun side => width * rate side)
    indices (fun side _ => by simpa only [Fraction.Field.div_eq_mul_inv_direct] using paid side)
  refine folded.trans_eq ?_
  calc
    _ = (indices.map fun side => rate side * width).sum :=
      sum_congr _ _ indices (fun _ _ => Fraction.Field.mul_comm _ _)
    _ = _ := (sum_mul_right rate width indices).trans (Fraction.Field.mul_comm _ _)

namespace PeriodEulerPrepared

variable {ambient : Box} {request : Observation.Request}

/-- Materialize the original weighted observations and pay the full request with the retained winding comparison. -/
@[noinline] public def readFromAngular (prepared : PeriodEulerPrepared checked metric ambient request)
    (angular : UncutAngular prepared.sources.frame.frame 1) : PeriodEulerReading prepared := by
  let sources := prepared.sources
  let radius := tolerance request / 2
  let small := windingTolerance request
  have radiusPositive : 0 < radius := Field.div_pos_direct (tolerance_positive request) (by decide +kernel)
  have smallPositive := windingTolerance_positive request
  let chartTolerance : Rational := 1
  let rate := PeriodGreen.directScale checked prepared.admission sources.chart sources.curvature prepared.grid
  let nativeDepth := rateDepth rate radius
  let minimumDepth := max nativeDepth (angular.angularClockDepth small)
  let selection := sources.selectPhysicalFrom prepared.admission ambient prepared.across prepared.enclosed
    minimumDepth chartTolerance request.targetSq (by decide +kernel) request.positive
  let clock := QuarterPeriod.Quadrature.build selection.val.depth
  let observations := PeriodEulerPhysicalSamples.observe selection.val clock.cells
  have clock_eq : observations.signed.clock = clock.cells := PeriodEulerPhysicalSamples.observe_clock selection.val _
  have mesh_eq : observations.signed.mesh = Mesh.uniform strip.box clock.depth :=
    (PeriodEulerPhysicalSamples.observe_mesh selection.val clock.cells).trans
      (congrArg (Mesh.uniform strip.box) (QuarterPeriod.Quadrature.build_depth selection.val.depth).symm)
  let windingStage := angular.windingStage prepared.grid small smallPositive prepared.calibrationDepth
  let stage := max (angular.angularStage small) windingStage.val
  have minimum : minimumDepth ≤ clock.depth :=
    selection.property.trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  have nativeFiner : nativeDepth ≤ clock.depth := (Data.Nat.Order.le_max_left _ _).trans minimum
  have taggedFiner : angular.angularClockDepth small ≤ clock.depth := (Data.Nat.Order.le_max_right _ _).trans minimum
  have taggedStage : angular.angularStage small ≤ stage := Data.Nat.Order.le_max_left _ _
  have calibrated : windingStage.val ≤ stage := Data.Nat.Order.le_max_right _ _
  have contained (cell : SideCell) (member : cell ∈ clock.cells) :
      0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 :=
    ⟨(clock.contained member).1.1, clock.ordered cell member, (clock.contained member).2.2⟩
  let sideTag (side : Index) := SideCell.taggedReading clock.cells
    (fun time => ((sources.frame.frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re)
  let cornerTag (side : Index) := SideCell.taggedReading clock.cells
    (fun time => ((sources.frame.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re)
  let sideRaw (side : Index) := sources.angularReading side clock.cells
  let cornerRaw (side : Index) := sources.cornerReading side clock.cells
  let componentRate := angularScale checked metric prepared.domain prepared.sides
  let increment := (1 / 2 : Rational) ^ prepared.grid.depth
  have nonnegative : 0 ≤ increment := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have sideError (side : Index) :
      Fraction.abs (sideRaw side / prepared.grid.read 1 - sideTag side) ≤ increment * componentRate side := by
    let bounds := prepared.sides side
    let budget := PeriodFrame.sideComparisonBudget prepared.domain bounds.speed bounds.angular
    have pointwise := bounds.paid sources.connection (sources.frame.frame.sides side)
    have obtained := sources.frame.side_tagged_raw_error_le sources.connection prepared.domain
      prepared.domainPositive prepared.containsOne prepared.covered side clock.chain
      contained bounds.speed bounds.angular pointwise
    change Fraction.abs (sideTag side - _ / prepared.grid.read 1) ≤ increment * budget at obtained
    rw [← sources.angularReading_eq side clock.cells, abs_sub_comm_direct] at obtained
    have boundRate : budget ≤ componentRate side :=
      (Basic.le_max_right _ _).trans
        (Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _ (Basic.le_max_left _ _))
    exact obtained.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct boundRate nonnegative)
  have cornerError (side : Index) :
      Fraction.abs (cornerRaw side / prepared.grid.read 1 - cornerTag side) ≤ increment * componentRate side := by
    let budget := PeriodFrame.cornerComparisonScale checked metric prepared.domain side
    have obtained := sources.cornerReading_error_le prepared.domain prepared.domainPositive prepared.containsOne
      prepared.covered side clock.chain contained
    rw [sources.frame.cornerComparisonBudget_eq] at obtained
    change Fraction.abs (cornerTag side - cornerRaw side / prepared.grid.read 1) ≤ increment * budget at obtained
    have boundRate : budget ≤ componentRate side :=
      (Basic.le_max_right _ _).trans
        (Fraction.Compatibility.coordinate_le_add_of_nonneg_left _ _ (Basic.le_max_left _ _))
    exact (abs_sub_comm_direct _ _).trans_le
      (obtained.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct boundRate nonnegative))
  have smooth :
      Fraction.abs (observations.signed.angular / prepared.grid.read 1 - (List.ofFn sideTag).sum) ≤ small := by
    rw [observations.signed.angular_eq, clock_eq]
    exact (componentFold_error_le sideRaw sideTag componentRate _ increment sideError).trans prepared.angularPaid
  have corner :
      Fraction.abs (observations.signed.corner / prepared.grid.read 1 - (List.ofFn cornerTag).sum) ≤ small := by
    rw [observations.signed.corner_eq, clock_eq]
    exact (componentFold_error_le cornerRaw cornerTag componentRate _ increment cornerError).trans prepared.angularPaid
  have clockClose := angular.wholeSample_sub_taggedReading_le small smallPositive clock stage taggedStage taggedFiner
  rw [abs_sub_comm_direct, angular.taggedReading_eq clock] at clockClose
  have winding := observations.signed.winding_error_le _ _ _ (tolerance request) smooth corner clockClose
    (windingStage.property stage calibrated)
  have greenError := observations.signed.uniform_direct_green_le prepared.admission prepared.greenBounds clock
    clock_eq mesh_eq
  have periodError := prepared.greenBounds.requestDepth_paid (tolerance_positive request) prepared.greenDepth
  have spatialError := rate_paid rate radius radiusPositive nativeFiner
  have green :
      Fraction.abs (observations.signed.curvature.total + observations.signed.connection) ≤ tolerance request :=
    greenError.trans ((Arithmetic.add_le_add_direct periodError spatialError).trans_eq (by
      unfold radius
      rw [show tolerance request / 2 + tolerance request / 2 =
          tolerance request * ((2 : Rational)⁻¹ + 2⁻¹) by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1]
      rw [show (2 : Rational)⁻¹ + 2⁻¹ = 1 by decide +kernel, Fraction.Field.mul_one_direct]))
  exact ⟨angular, clock, stage, chartTolerance, observations, clock_eq, green, winding⟩

/-- Read the selected metric using direction bounds derived from the original strip and metric admission. -/
@[noinline] public def read (prepared : PeriodEulerPrepared checked metric ambient request) :
    PeriodEulerReading prepared :=
  let frame := prepared.sources.frame
  let clearances := frame.directionClearances prepared.admission
  prepared.readFromAngular (frame.angularOfClearances clearances)

end PeriodEulerPrepared

/-- Prepare the caller's positive metric on the original strip and its derived physical enclosure. -/
@[noinline] public def Prepared.preparePeriodEuler (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (request : Observation.Request) :
    (ambient : Box) × PeriodEulerPrepared checked metric ambient request :=
  let enclosing := checked.enclosingBox
  ⟨enclosing.box, PeriodEulerPrepared.ofMetric checked metric admission enclosing.box enclosing.across
    enclosing.encloses request⟩

set_option genInjectivity false in
/-- A bounded metric preparation and, on success, a reading of the same original field. -/
public inductive PeriodEulerAttempt (checked : Prepared strip cuts depth) (metric : Field)
    (request : Observation.Request) (metricDepth : Nat) where
  /-- An original physical point proves which metric condition failed. -/
  | invalid (witness : MetricViolation strip metric)
  /-- The same original metric attempt retains every unresolved domain or positivity condition. -/
  | metricInconclusive (report : MetricAttempt strip metric metricDepth)
  /-- The original metric admission supplied the bounds used by the completed reading. -/
  | ready (ambient : Box) (prepared : PeriodEulerPrepared checked metric ambient request)
      (reading : PeriodEulerReading prepared)

/-- Try metric admission at the supplied depth and read the three signed terms of the admitted field. -/
@[noinline] public def Prepared.tryReadPeriodEuler (checked : Prepared strip cuts depth)
    (metric : Field) (request : Observation.Request) (metricDepth : Nat) :
    PeriodEulerAttempt checked metric request metricDepth :=
  match checked.prepareMetric metric metricDepth with
  | .invalid witness => .invalid witness
  | .inconclusive report => .metricInconclusive report
  | .certified admission =>
      let prepared := checked.preparePeriodEuler metric admission request
      .ready prepared.1 prepared.2 prepared.2.read

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
