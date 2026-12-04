module

public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Projective.Homography.Cayley.Bounds
import Purelib.Data.Gaussian.Division
import Purelib.Tactic.Ring

/-!
# Actual polynomial Cayley curves and their logarithmic differential

The numerator and denominator retain the supplied reduced polynomial.
Point, domain and quotient-rule tangent laws concern this same original
rational curve and any supplied original differential cache.
-/

public section

namespace Purelib.RationalFunctions.Curve.Cayley

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Geometry.Projective.Homography.Cayley

/-- Construct the original rational curve with retained numerator `1+q` and denominator `1-q`. -/
@[expose] def curve (reduced : DensePolynomial Canonical) : RationalCurve :=
  ⟨DensePolynomial.constant 1 + reduced, DensePolynomial.constant 1 - reduced⟩

/-- Read the original Cayley numerator from its same supplied reduced polynomial. -/
theorem numerator (reduced : DensePolynomial Canonical) (time : Rational) :
    (curve reduced).numeratorAt time = 1 + reduced.eval (Cast.Path.ofCoordinate time) := by
  change (DensePolynomial.constant 1 + reduced).eval _ = _
  rw [DensePolynomial.eval_add, DensePolynomial.eval_constant]

/-- Read the original Cayley denominator from its same supplied reduced polynomial. -/
theorem denominator (reduced : DensePolynomial Canonical) (time : Rational) :
    (curve reduced).denominatorAt time = 1 - reduced.eval (Cast.Path.ofCoordinate time) := by
  change (DensePolynomial.constant 1 - reduced).eval _ = _
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant]

/-- The same rational curve evaluates to its actual inverse Cayley fraction. -/
theorem point (reduced : DensePolynomial Canonical) (time : Rational) :
    (curve reduced).point time =
      (1 + reduced.eval (Cast.Path.ofCoordinate time)) / (1 - reduced.eval (Cast.Path.ofCoordinate time)) := by
  dsimp only [RationalCurve.point]
  rw [numerator, denominator]
  rfl

/-- The actual Cayley denominator excludes zero on the guarded reduced disk. -/
theorem defined (reduced : DensePolynomial Canonical) (time : Rational)
    (guard : Norm.Basic.normSq (reduced.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9) :
    (curve reduced).denominatorAt time ≠ 0 := by
  rw [denominator]
  exact Bounds.one_sub_ne_zero guard

/-- The actual Cayley curve excludes zero throughout the same guarded reduced disk. -/
theorem nonzero (reduced : DensePolynomial Canonical) (time : Rational)
    (guard : Norm.Basic.normSq (reduced.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9) :
    (curve reduced).point time ≠ 0 := by
  have negativeGuard : Norm.Basic.normSq (-reduced.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9 := by
    rw [Norm.Basic.normSq_neg]
    exact guard
  have numeratorNonzero : 1 + reduced.eval (Cast.Path.ofCoordinate time) ≠ 0 := by
    have identity : 1 - -reduced.eval (Cast.Path.ofCoordinate time) =
        1 + reduced.eval (Cast.Path.ofCoordinate time) := by ring1
    rw [← identity]
    exact Bounds.one_sub_ne_zero negativeGuard
  intro zero
  have cleared := (curve reduced).numeratorAt_eq_point_mul_denominatorAt time (defined reduced time guard)
  rw [zero, Basic.zero_mul, numerator] at cleared
  exact numeratorNonzero cleared

/-- Clear the actual supplied quotient-rule tangent using the retained reduced derivative cache. -/
theorem tangent_cleared (reduced reducedDerivative : DensePolynomial Canonical)
    (derivative_eq : reducedDerivative = Derivative.derivative reduced)
    (differential : Differential (curve reduced)) (time : Rational)
    (guard : Norm.Basic.normSq (reduced.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9) :
    differential.tangent time * (1 - reduced.eval (Cast.Path.ofCoordinate time)) ^ 2 =
      2 * reducedDerivative.eval (Cast.Path.ofCoordinate time) := by
  rw [differential.tangent_readback]
  have constant : (Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval
      (Cast.Path.ofCoordinate time) = 0 := by
    rw [Derivative.eval_derivative]
    change 0 * _ + 0 = 0
    rw [Basic.zero_mul, Basic.add_zero]
  change (((Derivative.derivative (DensePolynomial.constant 1 + reduced)).eval _ * _ -
    _ * (Derivative.derivative (DensePolynomial.constant 1 - reduced)).eval _) / _) * _ = _
  rw [Derivative.eval_derivative_add, Derivative.eval_derivative_sub, constant,
    numerator, denominator, Basic.zero_add, Basic.zero_sub, ← derivative_eq]
  have squared : (1 - reduced.eval (Cast.Path.ofCoordinate time)) ^ 2 =
      (1 - reduced.eval (Cast.Path.ofCoordinate time)) *
        (1 - reduced.eval (Cast.Path.ofCoordinate time)) := by ring1
  rw [squared, Division.gaussian_div_mul_cancel _ _
    (Field.mul_ne_zero_direct (Bounds.one_sub_ne_zero guard) (Bounds.one_sub_ne_zero guard))]
  ring1

/-- The genuine Cayley quotient tangent divided by its actual point is the reduced kernel times its true derivative.

Both cancellations use the original curve's zero exclusion and denominator.
The derivative cache remains supplied, and the reduced kernel is derived
algebraically from the same numerator and tangent, independently of integrals.
-/
theorem logarithmic_derivative (reduced reducedDerivative : DensePolynomial Canonical)
    (derivative_eq : reducedDerivative = Derivative.derivative reduced)
    (differential : Differential (curve reduced)) (time : Rational)
    (guard : Norm.Basic.normSq (reduced.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9) :
    differential.tangent time / (curve reduced).point time =
      (2 / (1 - (reduced.eval (Cast.Path.ofCoordinate time)) ^ 2)) *
        reducedDerivative.eval (Cast.Path.ofCoordinate time) := by
  let q := reduced.eval (Cast.Path.ofCoordinate time)
  let slope := reducedDerivative.eval (Cast.Path.ofCoordinate time)
  let z := (curve reduced).point time
  have reconstructed : z * (1 - q) = 1 + q := by
    have identity := ((curve reduced).numeratorAt_eq_point_mul_denominatorAt time
      (defined reduced time guard)).symm.trans (numerator reduced time)
    rw [denominator] at identity
    exact identity
  have cleared : differential.tangent time * (1 - q ^ 2) = 2 * slope * z := by
    apply Field.mul_right_cancel_of_ne (Bounds.one_sub_ne_zero guard)
    calc
      _ = (differential.tangent time * (1 - q) ^ 2) * (1 + q) := by ring1
      _ = (2 * slope) * (1 + q) := by
        rw [tangent_cleared reduced reducedDerivative derivative_eq differential time guard]
      _ = _ := by rw [← reconstructed]; ring1
  have plusNonzero : 1 + q ≠ 0 := by
    intro zero
    have identity := reconstructed
    rw [zero] at identity
    have productNonzero := Field.mul_ne_zero_direct (nonzero reduced time guard) (Bounds.one_sub_ne_zero guard)
    exact productNonzero identity
  have kernelNonzero : 1 - q ^ 2 ≠ 0 := by
    have factor : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring1
    rw [factor]
    exact Field.mul_ne_zero_direct (Bounds.one_sub_ne_zero guard) plusNonzero
  apply Field.mul_right_cancel_of_ne (nonzero reduced time guard)
  apply Field.mul_right_cancel_of_ne kernelNonzero
  calc
    _ = differential.tangent time * (1 - q ^ 2) := by
      rw [Division.gaussian_div_mul_cancel _ _ (nonzero reduced time guard)]
    _ = 2 * slope * z := cleared
    _ = ((2 / (1 - q ^ 2)) * (1 - q ^ 2)) * slope * z := by
      rw [Division.gaussian_div_mul_cancel _ _ kernelNonzero]
    _ = _ := by ring1

end Purelib.RationalFunctions.Curve.Cayley

end
