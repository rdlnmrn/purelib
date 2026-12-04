module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive.Pullback
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original circle restoring cells and polynomial primitive comparison

The retained fractional restoring map stays in the original quarter
parameter interval. Its genuine quotient-rule tangent and quantitative
remainder supply finite change-of-variable control against an original
polynomial source cell. Every coefficient error remains a whole-cell
obligation about those same original owners.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Every original guarded unit source point restores into the same original quarter parameter box. -/
theorem restore_unit_inside (change : RationalPolynomial) {anchor stop parameter : Rational}
    (same : change = restore anchor) (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Primitive.unitBox.Contains (change.eval (Cast.Path.ofCoordinate (stop * parameter))) := by
  cases same
  have floor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper
  have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
  have stopPositive := restore_denominator_pos anchorLower anchorUpper stopUpper
  have timeLower := Arithmetic.mul_nonneg_direct stopLower lower
  have timeUpper : stop * parameter ≤ stop := by
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct upper stopLower).trans_eq (by ring1)
  rewrite [restore_eval _ _ positive.ne']
  refine ⟨?_, ?_, Fraction.Order.Basic.le_refl 0, Fraction.Order.Basic.le_refl 0⟩
  · exact Field.div_nonneg_direct (by
      have sum := Arithmetic.add_le_add_direct anchorLower timeLower
      exact (show (0 : Rational) = 0 + 0 by ring1).trans_le sum) positive.le
  · exact (restore_mono timeUpper positive stopPositive).trans endpoint

/-- Compare the actual restored polynomial primitive increment against the same retained original source-cell sample.

The coefficient is evaluated at the original rational restoring expression
and multiplied by that expression's actual derivative and original source
span. Its whole-cell error pays the final comparison. The concrete
denominator, displacement and quadratic-remainder laws are derived from
the original restoring owner, rather than assumed change of variables.
-/
theorem restore_unit_integral_error_le (change : RationalPolynomial) {anchor stop : Rational}
    (same : change = restore anchor) (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    (cell : Basic.CellModel) {coefficient : CoefficientPolynomial}
    (primitive : DensePrimitive coefficient Primitive.unitBox) (bound : Rational)
    (uniform : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      Norm.Basic.normSq
        (coefficient.eval (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
          (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
          cell.displacement *
            Ascending.Gaussian.Evaluation.eval cell.polynomial (⟨parameter, 0⟩ : Canonical)) ≤ bound) :
    Norm.Basic.normSq
      (primitive.value.eval (change.eval (Cast.Path.ofCoordinate stop)) -
        primitive.value.eval (change.eval (Cast.Path.ofCoordinate 0)) - cell.integralSample) ≤ 2 * bound := by
  have estimate := Primitive.pullback_integral_error_le cell primitive
    (fun parameter => change.eval (Cast.Path.ofCoordinate (stop * parameter)))
    (fun parameter => change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical))
    (fun parameter inside => restore_unit_inside change same anchorLower anchorUpper stopLower stopUpper
      endpoint inside.1 inside.2) 64 256 bound
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (Nat.zero_le 256))
    (fun firstInside secondInside => restore_unit_displacement change same anchorLower anchorUpper stopLower stopUpper
      firstInside.1 firstInside.2 secondInside.1 secondInside.2)
    (fun firstInside secondInside => restore_unit_remainder change same anchorLower anchorUpper stopLower stopUpper
      firstInside.1 firstInside.2 secondInside.1 secondInside.2) (by
        intro parameter inside
        rewrite [Primitive.displacedPolynomial, Ascending.Gaussian.Dense.Evaluation.toDense_eval,
          Ascending.Gaussian.Evaluation.eval_scale]
        exact uniform parameter inside.1 inside.2)
  rewrite [Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct] at estimate
  exact estimate

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
