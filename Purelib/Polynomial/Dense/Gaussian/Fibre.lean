module

public import Purelib.Polynomial.Dense.Gaussian.GCD
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Leading
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Constant-value fibres of a Gaussian polynomial

Subtracting a retained target value preserves the original positive degree
and derivative evaluations. A small target quadrance transports the original
local derivative-separation certificate with a quarter residual threshold.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Fibre

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Geometry.Rational

/-- The normalized polynomial whose zeros have the displayed target value under the original polynomial. -/
@[expose] def polynomial (source : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (target : Data.Gaussian.Basic.Canonical) : Basic.CanonicalCoefficients.CoefficientPolynomial :=
  source.normalize - (Basic.DensePolynomial.constant target).normalize

/-- The fibre polynomial evaluates to the original value minus the same retained target. -/
theorem eval (source : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (target point : Data.Gaussian.Basic.Canonical) :
    (polynomial source target).eval point = source.eval point - target := by
  rw [polynomial, Basic.DensePolynomial.eval_sub,
    Basic.DensePolynomial.eval_normalize, Basic.DensePolynomial.eval_normalize,
    Basic.DensePolynomial.eval_constant]

/-- A constant-value fibre retains the original nonzero polynomial's positive degree. -/
theorem degree {source : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (nonzero : source.isZero = false) (positive : 0 < source.natDegree)
    (target : Data.Gaussian.Basic.Canonical) : (polynomial source target).natDegree = source.natDegree := by
  let constant := Basic.DensePolynomial.constant target
  have below : Leading.DegreeBelow constant.normalize source.natDegree :=
    { normalized := Basic.DensePolynomial.normalize_normalize constant
      count_le := by
        rw [Basic.DensePolynomial.degreeCount_normalize]
        exact (Basic.DensePolynomial.degreeCount_constant_le_one target).trans positive }
  exact ((Leading.LeadingTerm.normalizeSelf nonzero).subBelow below).degree_eq

/-- The actual automatic derivative of a constant-value fibre agrees pointwise with the original derivative. -/
theorem derivative_eval (source : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (target point : Data.Gaussian.Basic.Canonical) :
    (GCD.derivative (polynomial source target)).eval point = (GCD.derivative source).eval point := by
  change (Derivative.derivative (polynomial source target)).eval point =
    (Derivative.derivative source).eval point
  rw [polynomial, Derivative.eval_derivative_sub, Derivative.derivative_normalize,
    Derivative.derivative_normalize]
  have constantZero :
      (Derivative.derivative (Basic.DensePolynomial.constant target)).eval point = 0 := by
    rw [Derivative.eval_derivative]
    simp only [Basic.DensePolynomial.constant_coeffs, Derivative.evalDerivativeCoeffs,
      List.foldl_cons, List.foldl_nil, Derivative.evalDerivativeStep,
      MulZeroClass.zero_mul, _root_.zero_add, _root_.add_zero, -eq_self, -iff_self]
    rfl
  rw [constantZero]
  ring0

/-- A small constant target transports a derivative-separation certificate on the same original box.

The target quadrance and new residual are each bounded by one quarter of
the retained source threshold. Their doubled sum pays that original
threshold, while the derivative margin and original box remain unchanged.
-/
@[expose] def separation
    {source : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (certificate : Derivative.Separation.Basic.Certificate source ambient)
    (target : Data.Gaussian.Basic.Canonical)
    (small : Data.Gaussian.Norm.Basic.normSq target ≤ certificate.threshold / 4) :
    Derivative.Separation.Basic.Certificate (polynomial source target) ambient where
  threshold := certificate.threshold / 4
  threshold_pos := Fraction.Order.Field.div_pos_direct certificate.threshold_pos (by decide)
  margin := certificate.margin
  margin_pos := certificate.margin_pos
  lower := by
    intro point inside residual
    rw [derivative_eval]
    apply certificate.lower inside
    have identity : source.eval point = (polynomial source target).eval point + target := by
      rw [eval]
      ring1
    have triangle := Data.Gaussian.Norm.Bounds.normSq_add_le_two
      ((polynomial source target).eval point) target
    rewrite [identity]
    apply triangle.trans
    calc
      2 * (Data.Gaussian.Norm.Basic.normSq ((polynomial source target).eval point) +
          Data.Gaussian.Norm.Basic.normSq target) ≤
          2 * (certificate.threshold / 4 + certificate.threshold / 4) :=
        Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Fraction.Order.Arithmetic.add_le_add_direct residual small) (by decide)
      _ = (certificate.threshold / 4) * 4 := by ring1
      _ = certificate.threshold :=
        Fraction.Field.div_mul_cancel_of_ne _ _ (show (4 : Fraction.Rational) ≠ 0 by decide)

end Purelib.Polynomial.Dense.Gaussian.Fibre
