module

import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge.Geodesic
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge.Geodesic
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
import Purelib.Geometry.Plane.Metric.Field
meta import Purelib.Geometry.Plane.Metric.Field
meta import Purelib.Data.Rat.Bounds.Abs

/-! # Uniform bounds for the original directed diagonal with a varying metric -/

namespace TestPurelib.Geometry.AffineChartGeodesic

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original positively directed lower triangle of the unit square. -/
private def chart : Triangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- The original metric's determinant varies with the physical horizontal coordinate. -/
private def varying : Field :=
  ⟨.constant 1, .constant 0, .add (.constant 2) (.mul (.constant (1 / 16)) (.coordinate 0))⟩

/-- The checked original diagonal has a nonzero reading and shares one bound across two period grids. -/
private def checkDiagonal : Bool :=
  match chart.checkMetric varying 1 with
  | .certified saved =>
    let admitted := chart.metricAdmission saved
    let connection := Connection.Expressions.ofPartials (.ofMetric varying)
    let domain (point : Point Rational) := ∃ time : Rational,
      0 ≤ time ∧ time ≤ 1 ∧ chart.edge 1 time = point
    let inTriangle (point : Point Rational) (inside : domain point) : chart.Contains point := by
      obtain ⟨time, lo, hi, same⟩ := inside
      exact same ▸ chart.edge_contains 1 time lo hi
    let restrict {read : Point Rational → Rational} (floor : Field.FloorOn chart.Contains read) :
        Field.FloorOn domain read :=
      ⟨floor.val, floor.property.1, fun point inside => floor.property.2 point (inTriangle point inside)⟩
    let edgeAdmission : varying.Admission domain :=
      ⟨restrict admitted.xxDenominator, restrict admitted.xyDenominator, restrict admitted.yyDenominator,
        restrict admitted.first, restrict admitted.determinant⟩
    let bounds := chart.edgeGeodesicBoundsOn edgeAdmission connection 1 chart.enclosure
      (fun point inside => chart.enclosed point (inTriangle point inside))
      (fun time lo hi => ⟨time, lo, hi, rfl⟩)
    let first (depth : Nat) := chart.edgeGeodesicCoefficient connection (Quadrature.build depth) 1 0
    let last (depth : Nat) := chart.edgeGeodesicCoefficient connection (Quadrature.build depth) 1 (1 / 2)
    let original := chart.edge 1 0
    let coefficient := chart.edgeCovariantCoefficient connection 1 0
    decide (Fraction.abs coefficient ≤ bounds.coefficientUpper ∧
      (varying.formAt original).determinant ≤ bounds.determinantUpper) &&
    [0, 2].all fun depth => decide (
      first depth ≠ 0 ∧
      Fraction.abs (first depth) ≤ bounds.weighted.value ∧
      Fraction.abs (first depth - last depth) ≤ bounds.weighted.slope * (1 / 2 : Rational))
  | _ => false

#guard checkDiagonal

end TestPurelib.Geometry.AffineChartGeodesic
