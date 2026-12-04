module

public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Polynomial.Ascending.Rational.Coefficientwise
public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Gaussian.Basic

/-!
# Shared polynomial coordinate seams of original mapped boxes

The two original coordinate restrictions agree coefficient by coefficient.
Their actual derivatives therefore agree, before either side is integrated.
The original boxes, maps and derivative banks remain distinct owners.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational

/-- The first right side and second upper side share original coordinate traces on the same interval.

The actual numerator restrictions are compared coefficientwise, retaining
both maps without a replacement trace owner. Endpoint agreement matches
their original increasing side coordinates; positive box orientation later
traverses the upper side in the opposite direction.
-/
@[expose] def RightTopSeam (first : RationalMap) (firstBox : Box)
    (second : RationalMap) (secondBox : Box) : Prop :=
  firstBox.yLower = secondBox.xLower ∧ firstBox.yUpper = secondBox.xUpper ∧
    ∀ component : Fin 2, Coefficientwise.CoefficientwiseEqual
      (Sparse.vertical firstBox.xUpper (Point.environment first component).numerator)
      (Sparse.horizontal secondBox.yUpper (Point.environment second component).numerator)

namespace RightTopSeam

variable {first second : RationalMap} {firstBox secondBox : Box}

/-- Equal original coordinate tables identify the two actual image points at every shared coordinate. -/
theorem coordinate (seam : RightTopSeam first firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (parameter : Rational) (component : Fin 2) :
    Point.environment (first.eval ⟨firstBox.xUpper, parameter⟩) component =
      Point.environment (second.eval ⟨parameter, secondBox.yUpper⟩) component := by
  have same := GaussianEvaluation.eval_eq_of_coefficientwise (seam.2.2 component) ⟨parameter, 0⟩
  rewrite [Sparse.vertical_eval, Sparse.horizontal_eval] at same
  have scalar := congrArg Gaussian.Basic.Canonical.re same
  change (Point.environment first component).numerator.eval
      (Point.environment ⟨firstBox.xUpper, parameter⟩) =
    (Point.environment second component).numerator.eval
      (Point.environment ⟨parameter, secondBox.yUpper⟩) at scalar
  rewrite [firstUnit.coordinate_eval, secondUnit.coordinate_eval] at scalar
  exact scalar

/-- The same original coordinate seam identifies actual points without changing either supplied map. -/
theorem points (seam : RightTopSeam first firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators) (parameter : Rational) :
    first.eval ⟨firstBox.xUpper, parameter⟩ = second.eval ⟨parameter, secondBox.yUpper⟩ := by
  apply Point.ext
  · exact seam.coordinate firstUnit secondUnit parameter 0
  · exact seam.coordinate firstUnit secondUnit parameter 1

/-- Differentiating the same coordinate tables identifies the supplied original first-bank readings along the seam. -/
theorem partials (seam : RightTopSeam first firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : Expressions first) (secondExpressions : Expressions second)
    (parameter : Rational) (component : Fin 2) :
    ((firstExpressions.first.get 1).get component).eval (Point.environment ⟨firstBox.xUpper, parameter⟩) =
      ((secondExpressions.first.get 0).get component).eval (Point.environment ⟨parameter, secondBox.yUpper⟩) := by
  have same := GaussianEvaluation.eval_eq_of_coefficientwise
    (Derivative.coefficientwise_derivative (seam.2.2 component)) ⟨parameter, 0⟩
  rewrite [Sparse.vertical_derivative_eval, Sparse.horizontal_derivative_eval] at same
  have scalar := congrArg Gaussian.Basic.Canonical.re same
  change (Sparse.derivative 1 (Point.environment first component).numerator).eval
      (Point.environment ⟨firstBox.xUpper, parameter⟩) =
    (Sparse.derivative 0 (Point.environment second component).numerator).eval
      (Point.environment ⟨parameter, secondBox.yUpper⟩) at scalar
  rewrite [firstUnit.coordinate_partial firstExpressions, secondUnit.coordinate_partial secondExpressions,
    firstUnit.first_eval firstExpressions, secondUnit.first_eval secondExpressions] at scalar
  exact scalar

end RightTopSeam

end Purelib.Geometry.Plane.Point.RationalMap
