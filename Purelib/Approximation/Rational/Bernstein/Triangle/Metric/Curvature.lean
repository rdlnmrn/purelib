module

public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric.Connection
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
import Purelib.Geometry.Plane.Metric.Curvature.Lowered
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# The Gauss equation for the retained quadratic triangle metric

Lower the intrinsic curvature of the actual induced Gram field. Its two
alternating metric derivatives and original first-kind coefficients give
the normal second form using the same spatial polynomial partials and
the same period-weighted area reader as the atlas.
-/

namespace Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct div_mul_cancel_of_ne inv_mul_cancel
  mul_right_cancel_of_ne pow_ne_zero_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field Gram)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period (areaAt areaAt_eq)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The Gram adjugate contraction of the original tangent pairings. -/
private def tangentNumerator (first last x y : Vector3 Rational) : Rational :=
  last.quadrance * first.dot x * first.dot y -
    first.dot last * (first.dot x * last.dot y + last.dot x * first.dot y) +
    first.quadrance * last.dot x * last.dot y

/-- The normal pairings are the complement of this Gram adjugate contraction. -/
private theorem normal_pairing (first last x y : Vector3 Rational) :
    (Face.Chart.gram first last).determinant * x.dot y - tangentNumerator first last x y =
      (first.cross last).dot x * (first.cross last).dot y := by
  rw [Face.Chart.gram_determinant]
  dsimp only [tangentNumerator, Vector3.quadrance, Vector3.cross, Vector3.dot]
  ring1

/-- The unnormalized normal second form of the actual quadratic immersion. -/
public def normalSecondForm (controls : Quadratic) (point : Point Rational) : Matrix2 Rational :=
  let normal := (controls.tangent 0 point).cross (controls.tangent 1 point)
  let mixed := normal.dot (controls.secondPartial 0 1 point)
  ⟨normal.dot (controls.secondPartial 0 0 point), mixed, mixed,
    normal.dot (controls.secondPartial 1 1 point)⟩

/-- The retained connection's intrinsic Gaussian curvature is the normal second-form quotient.

The original metric comes from the same quadratic position map. The
normal cross product is unnormalized, so the denominator is the square
of the original Gram determinant. All quantities are rational.
-/
public theorem gaussian_eq_normalSecondForm (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} {partials : Field.Expressions controls.metric}
    {expressions : Connection.Expressions controls.metric partials}
    {data : Field.Differential controls.metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    {differential : Connection.Differential expressions data retained connection}
    (curvature : Curvature differential) :
    curvature.gaussian = (controls.normalSecondForm point).determinant / data.form.determinant ^ 2 := by
  let first := controls.tangent 0 point
  let last := controls.tangent 1 point
  let xx := controls.secondPartial 0 0 point
  let xy := controls.secondPartial 0 1 point
  let yy := controls.secondPartial 1 1 point
  let area := data.form.determinant
  have form : data.form = Face.Chart.gram first last := data.form_eq.trans (controls.metric_formAt point)
  have originalArea : area = (Face.Chart.gram first last).determinant := congrArg Gram.determinant form
  have originalFirst : data.form.matrix.a = first.quadrance := by
    rw [form, Face.Chart.gram, Gram.ofCoefficients_matrix]
  have originalLast : data.form.matrix.d = last.quadrance := by
    rw [form, Face.Chart.gram, Gram.ofCoefficients_matrix]
  have originalMixed : data.form.matrix.b = first.dot last := by
    rw [form, Face.Chart.gram, Gram.ofCoefficients_matrix]
  obtain ⟨lowerFirst, lowerLast⟩ := controls.firstKind_eq data
  have identity := curvature.gaussian_mul_determinant_lowered
  dsimp only at identity
  rw [controls.firstKindVariation_eq data, connection.coefficients_eq 0, connection.coefficients_eq 1,
    connection.lowered_eq 0, connection.lowered_eq 1, lowerFirst, lowerLast] at identity
  have projected : curvature.gaussian * area = xx.dot yy - xy.quadrance +
      (tangentNumerator first last xy xy - tangentNumerator first last xx yy) * area⁻¹ := by
    rw [identity]
    dsimp only [Connection.raise]
    rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide +kernel),
      connection.lowered_eq 0, connection.lowered_eq 1, lowerFirst, lowerLast,
      data.inverse_eq, Gram.inverse, data.form.symmetric, originalFirst, originalLast, originalMixed]
    simp only [Matrix2.add, Matrix2.scalarScale, div_eq_mul_inv_direct, tangentNumerator]
    ring1
  have inverse := inv_mul_cancel area data.determinant_ne_zero
  have square := pow_ne_zero_direct area data.determinant_ne_zero 2
  apply mul_right_cancel_of_ne square
  calc
    _ = (curvature.gaussian * area) * area := by ring1
    _ = area * (xx.dot yy - xy.quadrance) +
        (tangentNumerator first last xy xy - tangentNumerator first last xx yy) * (area⁻¹ * area) := by
      rw [projected]
      ring1
    _ = (area * xx.dot yy - tangentNumerator first last xx yy) -
        (area * xy.dot xy - tangentNumerator first last xy xy) := by
      rw [inverse]
      unfold Vector3.quadrance
      ring1
    _ = (controls.normalSecondForm point).determinant := by
      rw [originalArea, normal_pairing, normal_pairing]
      rfl
    _ = _ := (div_mul_cancel_of_ne _ _ square).symm

/-- The actual symbolic curvature of the same induced field has the normal second-form readback. -/
public theorem gaussianExpression_eq (controls : Quadratic) {partials : Field.Expressions controls.metric}
    {connection : Connection.Expressions controls.metric partials} (curvature : Curvature.Expressions connection)
    (point : Point Rational) (admitted : controls.metric.Admitted point) :
    curvature.gaussian.eval (environment point) =
      (controls.normalSecondForm point).determinant / (controls.metric.formAt point).determinant ^ 2 := by
  let values := Curvature.Values.ofExpressions connection point admitted
  rw [curvature.gaussian_eval values.curvature, controls.gaussian_eq_normalSecondForm values.curvature,
    values.data.form_eq]

/-- The original signed Green area integrand of this chart reads its normal second form.

This uses the atlas's actual determinant period at the original point.
The minus sign is the atlas's connection exterior orientation.
-/
public theorem areaAt_eq_normalSecondForm (controls : Quadratic) {partials : Field.Expressions controls.metric}
    {connection : Connection.Expressions controls.metric partials} (curvature : Curvature.Expressions connection)
    (grid : Quadrature) (point : Point Rational) (admitted : controls.metric.Admitted point) :
    areaAt curvature grid point =
      -((controls.normalSecondForm point).determinant / (controls.metric.formAt point).determinant ^ 2) *
        grid.density (controls.metric.formAt point).determinant := by
  rw [areaAt_eq, controls.gaussianExpression_eq curvature point admitted,
    connection.determinant_eval point admitted.1]

end Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic
