module

public import Purelib.Geometry.Plane.Metric.Field.Denominator
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Observation
public import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Physical rational-period connection and exterior-defect bounds -/

namespace Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {domain : Point Rational → Prop} {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials}

/-- The actual period connection denominator is bounded by the original metric and period floors.

The auxiliary norm has a positive floor on the entire canonical segment.
The remaining factors are the literal determinant denominator, first
metric numerator, and original connection coefficient denominator. -/
private def connectionFloor (saved : Field.Admission metric domain)
    (original : Curvature.Expressions connection)
    (determinant : Field.DenominatorFloor domain metric.determinant)
    (first : Field.FloorOn domain (fun point => metric.xx.numerator.eval (environment point) ^ 2))
    (connections : ∀ direction, Field.DenominatorFloor domain (original.forms.get direction).c)
    (time : Rational) (direction : Fin 2) :
    Field.DenominatorFloor domain ((Density.periodConnection original time).get direction) := by
  let axisFloor := min 1 saved.determinantLower
  have axisPositive : 0 < axisFloor := Basic.lt_min (by decide) saved.determinant.property.1
  have halfPositive : 0 < axisFloor / 2 := Fraction.Order.Field.div_pos_direct axisPositive (by decide)
  let densityFloor := determinant.val ^ 2 * (axisFloor / 2) ^ 2
  have densityPositive : 0 < densityFloor := Arithmetic.mul_pos_direct
    (Arithmetic.exact_rational_sq_pos determinant.property.1.ne')
    (Arithmetic.exact_rational_sq_pos halfPositive.ne')
  let other := connections direction
  have bothPositive := Arithmetic.mul_pos_direct densityPositive first.property.1
  refine ⟨densityFloor * first.val * other.val, Arithmetic.mul_pos_direct bothPositive other.property.1, ?_⟩
  intro point inside
  have admitted := saved.admitted point inside
  have parameterBound : axisFloor ≤ connection.determinant.eval (environment point) := by
    rw [connection.determinant_eval point admitted.1]
    exact (Basic.min_le_right _ _).trans (saved.determinant.property.2 point inside)
  have normFloor := QuarterPeriod.floor_le_norm axisPositive.le (Basic.min_le_left _ _) parameterBound time
  have detFloor : determinant.val ≤ connection.determinant.denominator.eval (environment point) ^ 2 := by
    rw [connection.determinant_eq]
    exact determinant.property.2 point inside
  have normBound := Arithmetic.pow_le_pow_direct halfPositive.le normFloor 2
  have determinantBound := Arithmetic.pow_le_pow_direct determinant.property.1.le detFloor 2
  have densityBound := Arithmetic.mul_le_mul_direct determinantBound normBound
    (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)
  have firstBound := Arithmetic.mul_le_mul_direct densityBound (first.property.2 point inside) first.property.1.le
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have whole := Arithmetic.mul_le_mul_direct firstBound (other.property.2 point inside) other.property.1.le
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.sq_nonneg_direct _))
  change _ ≤ ((Density.periodConnection original time).get direction).denominator.eval (environment point) ^ 2
  rw [Density.periodConnection_denominator_eval original time point admitted direction]
  exact whole.trans_eq (by ring1)

/-- Bound the original physical denominators of the period connection at every auxiliary tag.

The determinant denominator, first numerator and connection coefficients
share the original admitted domain. Their floors are retained once and
reused across auxiliary times.
-/
@[noinline] public def connectionFloors (original : Curvature.Expressions connection)
    (saved : Field.Admission metric domain) :
    ∀ time direction, Field.DenominatorFloor domain ((Density.periodConnection original time).get direction) :=
  let determinant := saved.determinantDenominator
  let first := saved.firstNumerator
  let connections := vectorOfFn fun direction => (saved.connectionDenominator original direction).val
  let bound (direction : Fin 2) : Field.DenominatorFloor domain (original.forms.get direction).c :=
    ⟨connections.get direction, by
      dsimp only [connections]
      rw [vectorOfFn_apply]
      exact (saved.connectionDenominator original direction).property⟩
  fun time direction => connectionFloor saved original determinant first bound time direction

/-- Bound the original metric's auxiliary exterior-defect coefficient over its exact admitted domain.

The two actual determinant derivatives and normalized connection
coefficients use their literal original denominator floors. The
enclosure pays the polynomial value ceilings at the original domain
points. -/
public def defectCeiling (original : Curvature.Expressions connection) (saved : Field.Admission metric domain)
    (ambient : Box) (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {upper : Rational // 0 ≤ upper ∧ ∀ (point : Point Rational) (inside : domain point),
      Fraction.abs (Density.periodExteriorDefectScale
        (Curvature.Values.ofExpressions connection point (saved.admitted point inside)).differential) ≤ upper} := by
  let determinant := saved.determinantDenominator
  let first := Field.DenominatorFloor.magnitudeCeiling (determinant.derivative 0) ambient enclosed
  let last := Field.DenominatorFloor.magnitudeCeiling (determinant.derivative 1) ambient enclosed
  let horizontal := Field.DenominatorFloor.magnitudeCeiling
    (saved.normalizedConnectionDenominator original 0) ambient enclosed
  let vertical := Field.DenominatorFloor.magnitudeCeiling
    (saved.normalizedConnectionDenominator original 1) ambient enclosed
  let half := (2 : Rational)⁻¹
  have halfPositive : 0 < half := Fraction.Order.Field.inv_pos_direct (by decide)
  have boundNonnegative : 0 ≤ half * first.val * vertical.val + half * last.val * horizontal.val := by
    have sum := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct halfPositive.le first.property.1.le)
        vertical.property.1.le)
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct halfPositive.le last.property.1.le)
        horizontal.property.1.le)
    rw [show (0 : Rational) + 0 = 0 by decide] at sum
    exact sum
  refine ⟨half * first.val * vertical.val + half * last.val * horizontal.val, boundNonnegative, ?_⟩
  intro point inside
  let admitted := saved.admitted point inside
  let values := Curvature.Values.ofExpressions connection point admitted
  let coordinate := environment point
  let read (index : Fin 2) := ((original.forms.get index).c.div metric.xx).eval coordinate
  let derivative (index : Fin 2) := (metric.determinant.derivative index).eval coordinate
  have firstCoefficient : metric.xx.eval coordinate = values.data.form.matrix.a :=
    congrArg (fun form : Gram Rational => form.matrix.a) values.data.form_eq.symm
  have normalized (index : Fin 2) : read index =
        (values.differential.forms.get index).c / values.data.form.matrix.a := by
    have coefficient := congrArg Matrix.c (original.forms_eval values.differential index)
    change (original.forms.get index).c.eval coordinate = (values.differential.forms.get index).c at coefficient
    unfold read
    rw [RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne', coefficient, firstCoefficient]
  have identity : Density.periodExteriorDefectScale values.differential =
      half * derivative 0 * read 1 - half * derivative 1 * read 0 := by
    rw [normalized 0, normalized 1]
    rw [Density.periodExteriorDefectScale_eq]
    unfold derivative
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    unfold half
    ring1
  change Fraction.abs (Density.periodExteriorDefectScale values.differential) ≤ _
  rw [identity]
  have firstPaid := first.property.2 point inside
  have lastPaid := last.property.2 point inside
  have horizontalPaid := horizontal.property.2 point inside
  have verticalPaid := vertical.property.2 point inside
  have split :
      half * derivative 0 * read 1 - half * derivative 1 * read 0 =
        half * derivative 0 * read 1 + -(half * derivative 1 * read 0) := by ring1
  rw [split]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_neg_direct, abs_mul_direct, abs_mul_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative halfPositive.le]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct firstPaid halfPositive.le)
      verticalPaid (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct halfPositive.le first.property.1.le))
    (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct lastPaid halfPositive.le)
      horizontalPaid (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct halfPositive.le last.property.1.le))

end Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period
