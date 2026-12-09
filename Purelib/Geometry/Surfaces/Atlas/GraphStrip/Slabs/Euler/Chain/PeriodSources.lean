module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodBounds
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Geodesic
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Corner
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Field

/-! # Original graph-strip metric sources on a shared turning-period grid -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.List.Rat.Linear
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

set_option genInjectivity false in
/-- The original metric's Green and angular sources at the same auxiliary period grid.

The Green sources live on the original uncut region. The boundary frame
keeps the same original selected metric and the same period quadrature.
-/
public structure PeriodEulerSources (checked : Prepared strip cuts depth) (metric : Field)
    (grid : QuarterPeriod.Quadrature) where
  /-- The original region's chart and its computed coefficient expressions. -/
  chart : RationalMap.Expressions strip.forward
  /-- The original metric's exact directional partials. -/
  partials : Field.Expressions metric
  /-- The rational connection from those selected metric partials. -/
  connection : Connection.Expressions metric partials
  /-- The rational curvature expressions of the retained connection. -/
  curvature : Curvature.Expressions connection
  /-- Construction of the original reciprocal Green comparison when that presentation is needed. -/
  greenModel : Unit → PeriodGreen checked.uncutCell chart curvature grid
  /-- The original retained numerical Euclidean quarter reading. -/
  euclideanQuarter : Rational
  /-- Calibration uses the same original dyadic Euclidean period observation. -/
  euclideanQuarter_eq : euclideanQuarter = grid.read 1
  /-- The selected metric's frame with the original shared Euclidean calibration. -/
  frame : PeriodFrame checked metric grid (grid.read 1)

namespace PeriodEulerSources

/-- Materialize the original reciprocal Green bank for clients that use that presentation. -/
@[expose] public def green {checked : Prepared strip cuts depth} {metric : Field}
    {grid : QuarterPeriod.Quadrature} (sources : PeriodEulerSources checked metric grid) :
    PeriodGreen checked.uncutCell sources.chart sources.curvature grid :=
  sources.greenModel ()

/-- Convert the original raw period weights into full turns using the retained Euclidean quarter. -/
@[expose] public def fullTurnDenominator {checked : Prepared strip cuts depth} {metric : Field}
    {grid : QuarterPeriod.Quadrature} (sources : PeriodEulerSources checked metric grid) : Rational :=
  4 * sources.euclideanQuarter ^ 2

/-- The executable divisor uses the same original full-turn normalization. -/
public theorem fullTurnDenominator_eq {checked : Prepared strip cuts depth} {metric : Field}
    {grid : QuarterPeriod.Quadrature} (sources : PeriodEulerSources checked metric grid) :
    sources.fullTurnDenominator = grid.fullTurnDenominator :=
  congrArg (fun quarter : Rational => 4 * quarter ^ 2) sources.euclideanQuarter_eq

/-- Assemble the shared period and original Green bank from the same retained metric expressions. -/
@[expose, noinline] public def ofExpressions (checked : Prepared strip cuts depth) {metric : Field}
    (admitted : MetricAdmission strip metric) (grid : QuarterPeriod.Quadrature) (ambient : Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩)
    (chart : RationalMap.Expressions strip.forward) {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials} (curvature : Curvature.Expressions connection) :
    PeriodEulerSources checked metric grid :=
  let quarter := grid.read 1
  have positive : 0 < quarter := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  ⟨chart, partials, connection, curvature,
    (fun _ => PeriodGreen.ofMetric checked.uncut checked.uncutCell chart curvature grid admitted),
    quarter, rfl, PeriodFrame.ofMetricAtQuarter checked metric admitted grid quarter positive ambient enclosed⟩

/-- Derive the original signed sources from the caller's selected metric and its checked strip admission. -/
@[noinline] public def ofMetric (checked : Prepared strip cuts depth) (metric : Field)
    (admitted : MetricAdmission strip metric) (grid : QuarterPeriod.Quadrature) (ambient : Box)
    (enclosed : ∀ point, strip.Contains point → ambient.Contains ⟨point.x, point.y⟩) :
    PeriodEulerSources checked metric grid :=
  let chart := RationalMap.Expressions.ofMap strip.forward
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  ofExpressions checked admitted grid ambient enclosed chart curvature

variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}

/-- The exact selected determinant at a physical tag of the original strip. -/
@[expose] public def determinantAt (metric : Field) (tag : Canonical) : Rational :=
  metric.determinant.eval (environment (⟨tag.re, tag.im⟩ : Purelib.Geometry.Plane.Point Rational))

/-- The exact Gaussian curvature of the original metric at a physical tag. -/
@[expose] public def physicalCoefficient (saved : PeriodEulerSources checked metric grid)
    (tag : Canonical) : Rational :=
  saved.curvature.gaussian.eval (environment (⟨tag.re, tag.im⟩ : Purelib.Geometry.Plane.Point Rational))

/-- The chosen original Gaussian coefficient with the original chart's orientation. -/
@[expose] public def nativeCoefficient (saved : PeriodEulerSources checked metric grid) (tag : Canonical) : Rational :=
  densityPullback strip saved.chart saved.physicalCoefficient tag

/-- Read the original Gaussian curvature with the raw period density at a physical tag. -/
@[expose] public def physicalCurvature (saved : PeriodEulerSources checked metric grid) (tag : Canonical) : Rational :=
  periodDensity grid (determinantAt metric) saved.physicalCoefficient tag

/-- The curvature integrand using the same period density tags as the retained frame and Green sources. -/
@[expose] public def nativeCurvature (saved : PeriodEulerSources checked metric grid) (tag : Canonical) : Rational :=
  periodDensity grid (periodParameterPullback strip (determinantAt metric)) saved.nativeCoefficient tag

/-- The signed native curvature uses the actual chart pullback of the physical source. -/
public theorem physicalCurvature_pullback (saved : PeriodEulerSources checked metric grid) (tag : Canonical) :
    densityPullback strip saved.chart saved.physicalCurvature tag = saved.nativeCurvature tag :=
  densityPullback_periodDensity strip saved.chart grid (determinantAt metric) saved.physicalCoefficient tag

/-- Read the original intrinsic geodesic contribution of one side at the supplied tags. -/
public def geodesicReading (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) : Rational :=
  let original := (ofSlab checked.uncut checked.uncutCell).get side
  let acceleration := (saved.frame.frame.sides side).differential
  SideCell.taggedReading cells (original.geodesicCoefficient acceleration saved.connection grid.density)

/-- The intrinsic tagged reading uses the original uncut side and its retained acceleration. -/
public theorem geodesicReading_eq (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) :
    let original := (ofSlab checked.uncut checked.uncutCell).get side
    let acceleration := (saved.frame.frame.sides side).differential
    saved.geodesicReading side cells =
      SideCell.taggedReading cells (original.geodesicCoefficient acceleration saved.connection grid.density) := (rfl)

/-- Read the original connection contribution on the actual directed side at those same tags. -/
public def connectionReading (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) : Rational :=
  let original := (ofSlab checked.uncut checked.uncutCell).get side
  SideCell.taggedReading cells (original.connectionCoefficient saved.connection grid.density)

/-- The connection observation reads the original directed side at the supplied tags. -/
public theorem connectionReading_eq (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) :
    saved.connectionReading side cells = SideCell.taggedReading cells
      (((ofSlab checked.uncut checked.uncutCell).get side).connectionCoefficient saved.connection grid.density) := (rfl)

/-- Read the original moving-metric angular contribution on the actual directed side at those same tags. -/
public def angularReading (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) : Rational :=
  let original := (ofSlab checked.uncut checked.uncutCell).get side
  let acceleration := (saved.frame.frame.sides side).differential
  SideCell.taggedReading cells (original.angularCoefficient acceleration saved.connection grid.density)

/-- The angular observation reads the original moving-metric coefficient on its actual directed side. -/
public theorem angularReading_eq (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) :
    saved.angularReading side cells = SideCell.taggedReading cells
      (((ofSlab checked.uncut checked.uncutCell).get side).angularCoefficient
        (saved.frame.frame.sides side).differential saved.connection grid.density) := (rfl)

/-- Read the actual fixed-metric turn at the original vertex in the same unnormalized period units. -/
public def cornerReading (saved : PeriodEulerSources checked metric grid) (side : Index)
    (cells : List SideCell) : Rational :=
  SideCell.taggedReading cells (Frame.weightedCornerCoefficient metric (saved.frame.frame.corners side) grid.density)

/-- The selected period frame pays the signed comparison with this exact raw original corner reading. -/
public theorem cornerReading_error_le (saved : PeriodEulerSources checked metric grid)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, strip.Contains point → domain.Contains (metric.formAt point).determinant)
    (side : Index) {cells : List SideCell} (chain : SideCell.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    let framed := fun time => ((saved.frame.frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re
    Fraction.abs (SideCell.taggedReading cells framed - saved.cornerReading side cells / grid.read 1) ≤
      saved.frame.cornerComparisonBudget domain side :=
  saved.frame.corner_tagged_raw_error_le domain domainPositive containsOne covered side chain contained

/-- The three readings of the same original directed sides obey the exact geodesic split. -/
public theorem sum_geodesic_eq (saved : PeriodEulerSources checked metric grid) (cells : List SideCell) :
    ((List.ofFn fun side : Index => saved.geodesicReading side cells).sum) =
      (List.ofFn fun side : Index => saved.angularReading side cells).sum +
        (List.ofFn fun side : Index => saved.connectionReading side cells).sum := by
  have split (side : Index) :
      saved.geodesicReading side cells = saved.angularReading side cells + saved.connectionReading side cells := by
    let original := (ofSlab checked.uncut checked.uncutCell).get side
    exact original.taggedGeodesic_eq (saved.frame.frame.sides side).differential
      saved.connection grid.density cells
  let indices := List.ofFn (fun side : Index => side)
  let smooth (side : Index) := saved.geodesicReading side cells
  let angular (side : Index) := saved.angularReading side cells
  let contracted (side : Index) := saved.connectionReading side cells
  have geodesic := sum_congr smooth (fun side => angular side + contracted side) indices (fun side _ => split side)
  have separate := geodesic.trans (sum_add angular contracted indices)
  simp only [indices, smooth, angular, contracted, Purelib.Data.List.OfFn.Basic.map_ofFn] at separate
  exact separate

end PeriodEulerSources

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
