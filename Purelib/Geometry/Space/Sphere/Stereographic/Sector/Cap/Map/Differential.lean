module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual partials of the retained chord-cap rational map

The shared original denominator and actual homogeneous numerator tables
are differentiated by their sparse product and quotient rules. The same
supplied arc differential identifies their original geometric partials.
The retained map-expression Jacobian therefore reads the original ordered
cap Jacobian, with its genuine interior orientation and boundary collapse.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {boundaries : Boundaries} {index : Quadrant}

/-- The exact homogeneous quotient derivative separates its affine scale and original arc quotient. -/
private theorem homogeneous_quotient (axis scale scaleDerivative numerator numeratorDerivative denominator
    denominatorDerivative : Rational) (nonzero : denominator ≠ 0) :
    (((axis * (-scaleDerivative * denominator + (1 - scale) * denominatorDerivative) +
        (scaleDerivative * numerator + scale * numeratorDerivative)) * denominator -
        (axis * ((1 - scale) * denominator) + scale * numerator) * denominatorDerivative) /
      (denominator * denominator)) =
      scaleDerivative * (numerator / denominator - axis) +
        scale * ((numeratorDerivative * denominator - numerator * denominatorDerivative) /
          (denominator * denominator)) := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square]
  calc
    _ = scaleDerivative * ((numerator / denominator) * denominator - axis * denominator) * denominator +
        scale * (((numeratorDerivative * denominator - numerator * denominatorDerivative) /
          (denominator * denominator)) * (denominator * denominator)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ square]
      ring1
    _ = _ := by ring1

/-- Differentiating the actual homogeneous sparse tables preserves their original shared denominator. -/
private theorem homogeneous_partial (axis : Rational) (numerator denominator : Sparse Rational 2)
    (environment : Fin 2 → Rational) (direction : Fin 2) (nonzero : denominator.eval environment ≠ 0) :
    RationalFunction.eval environment (RationalFunction.derivative direction
      (⟨Sparse.add
          (Sparse.mul (Sparse.constant axis)
            (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)) denominator))
          (Sparse.mul (Sparse.atom 0) numerator), denominator⟩ : RationalFunction 2)) =
      (Sparse.derivative direction (Sparse.atom 0)).eval environment *
          ((⟨numerator, denominator⟩ : RationalFunction 2).eval environment - axis) +
        environment 0 * ((⟨numerator, denominator⟩ : RationalFunction 2).derivative direction).eval environment := by
  rewrite [RationalFunction.eval_derivative, RationalFunction.eval_derivative]
  change ((Sparse.derivative direction (Sparse.add
      (Sparse.mul (Sparse.constant axis)
        (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)) denominator))
      (Sparse.mul (Sparse.atom 0) numerator))).eval environment * denominator.eval environment -
    (Sparse.add
      (Sparse.mul (Sparse.constant axis)
        (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)) denominator))
      (Sparse.mul (Sparse.atom 0) numerator)).eval environment *
        (Sparse.derivative direction denominator).eval environment) / _ = _
  simp only [-eq_self, -iff_self, Sparse.eval_partial_add, Sparse.eval_partial_mul,
    Sparse.eval_partial_sub, Sparse.eval_partial_constant, Sparse.eval_add, Sparse.eval_mul,
    Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
  change _ = _ * (numerator.eval environment / denominator.eval environment - axis) + _
  have zero : (0 : Rational) * ((1 - environment 0) * denominator.eval environment) = 0 :=
    Fraction.Field.zero_mul_direct _
  rewrite [zero, Fraction.Field.zero_add]
  have negative : 0 - (Sparse.derivative direction (Sparse.atom 0)).eval environment =
      -(Sparse.derivative direction (Sparse.atom 0)).eval environment := by ring1
  rewrite [negative]
  exact homogeneous_quotient _ _ _ _ _ _ _ nonzero

/-- The original scale-coordinate sparse atom has its genuine coordinate partial. -/
private theorem scale_atom_partial (environment : Fin 2 → Rational) (direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom 0)).eval environment = if (0 : Fin 2) = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom 0)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment 0 direction)

/-- The first actual rational-map partial is the original displacement from the fixed axis to the same supplied arc. -/
theorem scale_partial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational) :
    (⟨((ofPrepared prepared).x.derivative 0).eval (Point.environment point),
      ((ofPrepared prepared).y.derivative 0).eval (Point.environment point)⟩ : Point Rational) =
      Differential.scalePartial prepared point.y := by
  have domain := prepared.rationalMap_defined 1 point (boundaries.defined index 1 point.y)
  have reading := prepared.rationalMap_eval 1 point (boundaries.defined index 1 point.y)
  have first := congrArg Point.x reading
  have second := congrArg Point.y reading
  apply Point.ext
  · dsimp only [ofPrepared]
    rewrite [homogeneous_partial _ _ _ _ _ domain.1, scale_atom_partial, ite_eq_left rfl,
      prepared.rationalMap_partial_x 1 0 point (boundaries.defined index 1 point.y),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Fraction.Field.one_mul,
      Fraction.Field.mul_zero_direct, _root_.add_zero]
    change ((prepared.rationalMap 1).eval point).x - (Quadrant.axis index).x = _
    rewrite [first]
    rfl
  · dsimp only [ofPrepared]
    rewrite [homogeneous_partial _ _ _ _ _ domain.1, scale_atom_partial, ite_eq_left rfl]
    change 1 * ((prepared.rationalMap 1).y.eval (Point.environment point) - (Quadrant.axis index).y) +
      point.x * ((prepared.rationalMap 1).y.derivative 0).eval (Point.environment point) = _
    rewrite [prepared.rationalMap_partial_y 1 0 point (boundaries.defined index 1 point.y),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Fraction.Field.one_mul,
      Fraction.Field.mul_zero_direct, _root_.add_zero]
    change ((prepared.rationalMap 1).eval point).y - (Quadrant.axis index).y = _
    rewrite [second]
    rfl

/-- The second actual rational-map partial is scale times the same supplied original quotient-rule arc tangent. -/
theorem time_partial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (point : Point Rational) :
    (⟨((ofPrepared prepared).x.derivative 1).eval (Point.environment point),
      ((ofPrepared prepared).y.derivative 1).eval (Point.environment point)⟩ : Point Rational) =
      Differential.timePartial prepared point.x point.y := by
  have domain := prepared.rationalMap_defined 1 point (boundaries.defined index 1 point.y)
  apply Point.ext
  · dsimp only [ofPrepared]
    rewrite [homogeneous_partial _ _ _ _ _ domain.1, scale_atom_partial,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      prepared.rationalMap_partial_x 1 1 point (boundaries.defined index 1 point.y), ite_eq_left rfl,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
    rfl
  · dsimp only [ofPrepared]
    rewrite [homogeneous_partial _ _ _ _ _ domain.1, scale_atom_partial,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    change 0 * ((prepared.rationalMap 1).y.eval (Point.environment point) - (Quadrant.axis index).y) +
      point.x * ((prepared.rationalMap 1).y.derivative 1).eval (Point.environment point) = _
    rewrite [prepared.rationalMap_partial_y 1 1 point (boundaries.defined index 1 point.y), ite_eq_left rfl,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
    rfl

/-- The same supplied actual partial-expression bank reads the original ordered geometric cap Jacobian. -/
theorem jacobian_eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      Differential.jacobian prepared point.x point.y := by
  have scale := scale_partial prepared point
  have time := time_partial prepared point
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment point) =
      (Differential.scalePartial prepared point.y).x
    rewrite [expressions.first_eq, Point.environment_zero]
    exact congrArg Point.x scale
  · change ((expressions.first.get 1).get 0).eval (Point.environment point) =
      (Differential.timePartial prepared point.x point.y).x
    rewrite [expressions.first_eq, Point.environment_zero]
    exact congrArg Point.x time
  · change ((expressions.first.get 0).get 1).eval (Point.environment point) =
      (Differential.scalePartial prepared point.y).y
    rewrite [expressions.first_eq, Point.environment_one]
    exact congrArg Point.y scale
  · change ((expressions.first.get 1).get 1).eval (Point.environment point) =
      (Differential.timePartial prepared point.x point.y).y
    rewrite [expressions.first_eq, Point.environment_one]
    exact congrArg Point.y time

/-- The retained original determinant expression reads the genuine cap Jacobian determinant. -/
theorem determinant_eval (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (point : Point Rational) :
    expressions.determinant.eval (Point.environment point) =
      (Differential.jacobian prepared point.x point.y).determinant := by
  rewrite [expressions.determinant_eval point (defined prepared point), jacobian_eval prepared expressions point]
  rfl

/-- The actual retained cap determinant is positive in the original noncollapsed ordered parameter directions. -/
theorem determinant_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (point : Point Rational)
    (scalePositive : 0 < point.x) (timePositive : 0 < point.y) :
    0 < expressions.determinant.eval (Point.environment point) := by
  rewrite [determinant_eval prepared expressions point]
  exact Differential.jacobian_positive prepared point.x point.y scalePositive timePositive

/-- The same original supplied cap-map expression bank is admitted at its actual noncollapsed source point. -/
theorem admitted (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (point : Point Rational)
    (scalePositive : 0 < point.x) (timePositive : 0 < point.y) : expressions.Admitted point :=
  ⟨defined prepared point, (determinant_positive prepared expressions point scalePositive timePositive).ne'⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
