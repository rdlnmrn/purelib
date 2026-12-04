module

public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Observed exterior identity for the original metric period density -/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density

open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} (original : Expressions connection)
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {pointConnection : Connection data}
variable {differential : Connection.Differential connection data retained pointConnection}

/-- The same weighted tags read the signed exterior discrepancy as a scaled primitive derivative.

The two original connection and curvature expressions retain their common
auxiliary time. The scale is independent of the auxiliary time and uses
the original point's determinant derivatives and connection. -/
theorem periodExterior_taggedReading (curvature : Curvature differential) (cells : List Cell) :
    Cell.taggedReading cells (fun time =>
      (periodExterior original time).eval (Point.environment point) +
        (periodGaussian original time).eval (Point.environment point)) =
      Cell.taggedReading cells (QuarterPeriod.primitiveDerivative data.form.determinant) *
        periodExteriorDefectScale differential := by
  unfold Cell.taggedReading
  rw [← sum_mul_right]
  apply sum_congr
  intro cell _
  change cell.signedLength * ((periodExterior original cell.start).eval (Point.environment point) +
    (periodGaussian original cell.start).eval (Point.environment point)) = _
  rw [periodExterior_eq original differential cell.start curvature]
  ring1

/-- The finite quarter-period quadrature pays the original signed exterior identity.

The error is the observed derivative's zero-endpoint error scaled by the
original metric coefficient. A common positive determinant floor pays all
auxiliary cells while the original connection and Gaussian caches retain
the same point. -/
theorem periodExterior_error (curvature : Curvature differential) (saved : QuarterPeriod.Quadrature)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1) (floor : lower ≤ data.form.determinant) :
    Fraction.abs (Cell.taggedReading saved.cells (fun time =>
      (periodExterior original time).eval (Point.environment point) +
        (periodGaussian original time).eval (Point.environment point))) ≤
      ((1 / 2 : Rational) ^ saved.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * data.form.determinant))) *
        Fraction.abs (periodExteriorDefectScale differential) := by
  rw [periodExterior_taggedReading original curvature, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (saved.primitive_derivative_error positive unit floor)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
