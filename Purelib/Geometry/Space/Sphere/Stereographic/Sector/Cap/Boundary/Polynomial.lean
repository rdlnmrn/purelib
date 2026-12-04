module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Polynomial
public import Purelib.Geometry.Rational.Box.Polynomial.Green
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Polynomial.Multivariate.Rational.Geometric.Bounds
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Pure angular coefficient and integral tests on the original cap boundary

The same finite angular factor approximates the original canonical circle
kernel. Original boundary restriction caches and exact coefficient FTC pay
independent polynomial integral tests, without programme, source-output,
period or assigned integral-value premises.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Curve.Canonical

/-- The original angular parameter's unchanged complement reciprocal reads the actual circle kernel. -/
theorem angular_reciprocal (time : Rational) :
    1 / (1 - Polynomial.angularParameter.eval (Point.environment (⟨1, time⟩ : Point Rational))) =
      2 / (1 + time ^ 2) := by
  have complement := Polynomial.angular_complement (⟨1, time⟩ : Point Rational)
  have scalar : (time ^ 2 + 1 : Rational) / 2 = (1 + time ^ 2) / 2 :=
    congrArg (fun value : Rational => value / 2) (by ring1)
  rewrite [scalar] at complement
  rewrite [complement]
  have denominator := Circle.kernel_scalar_denominator_nonzero time
  have halfCancel := Fraction.Field.div_mul_cancel_of_ne (1 + time ^ 2) 2 (by decide)
  have halfNonzero : (1 + time ^ 2) / 2 ≠ 0 := by
    intro zero
    rewrite [zero, Fraction.Field.zero_mul_direct] at halfCancel
    exact denominator halfCancel.symm
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  calc
    _ = (1 / ((1 + time ^ 2) / 2)) * (((1 + time ^ 2) / 2) * 2) := by
      rewrite [halfCancel]
      rfl
    _ = ((1 / ((1 + time ^ 2) / 2)) * ((1 + time ^ 2) / 2)) * 2 := by ring1
    _ = 2 := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ halfNonzero]; ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ denominator).symm

/-- The actual original finite angular factor pays its coefficient error against the same canonical circle kernel.

The original half-complement and actual kernel denominator determine this
finite geometric remainder. It holds throughout the actual unit interval,
with no period value or proposed primitive increment as an input.
-/
theorem angular_error_le (depth : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((Sparse.Geometric.sum Polynomial.angularParameter depth).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) -
      (Circle.kernel.eval (Cast.Path.ofCoordinate time)).re) ^ 2 ≤ quarterRadius 1 depth := by
  have bounds := Polynomial.angular_bounds (⟨1, time⟩ : Point Rational) lower upper
  have original := Sparse.Geometric.reciprocal_error_le Polynomial.angularParameter
    (Point.environment (⟨1, time⟩ : Point Rational)) depth bounds.1 bounds.2
  rewrite [angular_reciprocal] at original
  rewrite [Circle.kernel_eval]
  exact (show ((Sparse.Geometric.sum Polynomial.angularParameter depth).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) - 2 / (1 + time ^ 2)) ^ 2 =
      (2 / (1 + time ^ 2) - (Sparse.Geometric.sum Polynomial.angularParameter depth).eval
        (Point.environment (⟨1, time⟩ : Point Rational))) ^ 2 by ring1).trans_le original

/-- A genuine circle-kernel coefficient residual pays the original retained outer-boundary polynomial integral test.

The original cap model's same four-side restriction cache supplies the
outward polynomial. The other original polynomial remains an independent
operand. Existing coefficient FTC derives the comparison of both actual
integrals, including the finite angular-model remainder.
-/
theorem right_integral_error_le (depth : Nat)
    (boundary : PolynomialBoundary Box.unit
      (Polynomial.coefficients depth 0) (Polynomial.coefficients depth 1))
    (target : CoefficientPolynomial) (error : Rational)
    (uniform : ∀ time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
        Evaluation.scalarEval time target) ^ 2 ≤ error) :
    ((Integral.definiteIntegral boundary.right ⟨0, 0⟩ ⟨1, 0⟩).re -
      (Integral.definiteIntegral target ⟨0, 0⟩ ⟨1, 0⟩).re) ^ 2 ≤
        4 * (quarterRadius 1 depth + error) := by
  have estimate := Integral.difference_definiteIntegral_sq_le boundary.right target 0 1 (by decide)
    (2 * (quarterRadius 1 depth + error)) (by
      intro time lower upper
      have cache := congrArg Canonical.re (boundary.right_eval time)
      change (GaussianEvaluation.eval boundary.right (RationalEmbedding.ComplexLog.scalar time)).re = _ at cache
      rewrite [GaussianEvaluation.eval_scalar] at cache
      change Evaluation.scalarEval time boundary.right =
        (Polynomial.coefficients depth 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) at cache
      rewrite [Polynomial.time_outer] at cache
      have model := angular_error_le depth time lower upper
      have pair := Bounds.Square.add_sq_le_two
        (Evaluation.scalarEval time boundary.right - (Circle.kernel.eval (Cast.Path.ofCoordinate time)).re)
        ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re - Evaluation.scalarEval time target)
      have modelBound : (Evaluation.scalarEval time boundary.right -
          (Circle.kernel.eval (Cast.Path.ofCoordinate time)).re) ^ 2 ≤
            quarterRadius 1 depth := by
        rewrite [cache]
        exact model
      have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct modelBound (uniform time lower upper))
        (by decide : (0 : Rational) ≤ 2)
      exact (show (Evaluation.scalarEval time boundary.right - Evaluation.scalarEval time target) ^ 2 =
        ((Evaluation.scalarEval time boundary.right - (Circle.kernel.eval (Cast.Path.ofCoordinate time)).re) +
          ((Circle.kernel.eval (Cast.Path.ofCoordinate time)).re -
            Evaluation.scalarEval time target)) ^ 2 by ring1).trans_le
        (pair.trans paid))
  exact estimate.trans_eq (by ring1)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary

end
