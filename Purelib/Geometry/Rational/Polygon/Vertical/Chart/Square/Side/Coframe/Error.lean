module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Uniform rational period comparison on the original projective coframe -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedAngularCoefficient)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame (nativeAngularMagnitude)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (PeriodFrame)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}
variable {surface : triangles.Surface} {side : SquareSide triangles}

/-- Every original calibrated side tag pays the same dyadic comparison with its original weighted turn. -/
theorem calibrated_error_le (jets : side.Jets surface) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (admission : metric.Admission (surface.squareImage side.1))
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1)
    (covered : domain.Contains (metric.formAt ((side.positionMap surface).eval ⟨time, 0⟩)).determinant) :
    let bound := directionMagnitude surface side
    let speedUpper := 2 * ((9 * bound) * ceilings.determinantDerivative)
    let angularUpper := nativeAngularMagnitude ceilings.row ceilings.derivative ceilings.determinantDerivative
      (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower admission.determinantLower
      ceilings.trace
    let original := weightedAngularCoefficient jets.first jets.second connection
      (fun value => grid.density value / grid.read 1) time
    Fraction.abs (((jets.coframe metric grid).direction.turningCoefficient 1 time).re - original) ≤
      (1 / 2 : Rational) ^ grid.depth * PeriodFrame.sideComparisonBudget domain speedUpper angularUpper := by
  let bound := directionMagnitude surface side
  let speedUpper := 2 * ((9 * bound) * ceilings.determinantDerivative)
  let angularUpper := nativeAngularMagnitude ceilings.row ceilings.derivative ceilings.determinantDerivative
    (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower admission.determinantLower
    ceilings.trace
  let actual := ((jets.coframe metric grid).direction.turningCoefficient 1 time).re
  let point := (side.positionMap surface).eval ⟨time, 0⟩
  have paid := jets.angularBounds connection admission ceilings time low high
  exact PeriodFrame.calibratedCurve_error_le jets.first jets.second connection grid domain domainPositive containsOne
    time point (side.positionMap_eval surface jets time low high).symm (jets.admitted admission time low high)
    (jets.tangentNonzero time low high) speedUpper angularUpper actual
    (jets.coframeCoefficient connection admission grid time low high) covered paid.1 paid.2

/-- The actual summed tags of one original projective side satisfy the same dyadic angular budget. -/
theorem calibrated_tagged_error_le (jets : side.Jets surface) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (admission : metric.Admission (surface.squareImage side.1))
    (ceilings : admission.AngularCeilings) (grid clock : Quadrature)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : ∀ point, surface.squareImage side.1 point → domain.Contains (metric.formAt point).determinant) :
    let bound := directionMagnitude surface side
    let speedUpper := 2 * ((9 * bound) * ceilings.determinantDerivative)
    let angularUpper := nativeAngularMagnitude ceilings.row ceilings.derivative ceilings.determinantDerivative
      (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower admission.determinantLower
      ceilings.trace
    let actual (time : Rational) := ((jets.coframe metric grid).direction.turningCoefficient 1 time).re
    let original := weightedAngularCoefficient jets.first jets.second connection
      (fun value => grid.density value / grid.read 1)
    Fraction.abs (Cell.taggedReading clock.cells actual - Cell.taggedReading clock.cells original) ≤
      (1 / 2 : Rational) ^ grid.depth * PeriodFrame.sideComparisonBudget domain speedUpper angularUpper := by
  let bound := directionMagnitude surface side
  let speedUpper := 2 * ((9 * bound) * ceilings.determinantDerivative)
  let angularUpper := nativeAngularMagnitude ceilings.row ceilings.derivative ceilings.determinantDerivative
    (9 * bound) (108 * bound) (side.tangentFloor surface) admission.firstLower admission.determinantLower
    ceilings.trace
  let error := (1 / 2 : Rational) ^ grid.depth * PeriodFrame.sideComparisonBudget domain speedUpper angularUpper
  let actual (time : Rational) := ((jets.coframe metric grid).direction.turningCoefficient 1 time).re
  let original := weightedAngularCoefficient jets.first jets.second connection
    (fun value => grid.density value / grid.read 1)
  have paid := clock.chain.weightedReading_sub_le clock.ordered (fun cell => actual cell.start)
    (fun cell => original cell.start) (fun cell member => by
      have bounds := (clock.contained member).1
      exact jets.calibrated_error_le connection admission ceilings grid domain domainPositive containsOne
        cell.start bounds.1 bounds.2 (covered _ (jets.position_mem cell.start bounds.1 bounds.2)))
  change Fraction.abs (Cell.taggedReading clock.cells actual - Cell.taggedReading clock.cells original) ≤
    (1 - 0) * error at paid
  exact paid.trans_eq (by ring1)

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide.Jets

end
