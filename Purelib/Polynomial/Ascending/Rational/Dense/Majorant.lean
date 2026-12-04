module

import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
public import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Extensionality
public import Purelib.Polynomial.Ascending.Rational.Majorant

namespace Purelib.Polynomial.Ascending.Rational.Dense

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Reversal transfers a coefficient comparison to the opposite degree order. -/
private theorem reverse_majorant {actual upper : List Rational}
    (paid : CoefficientMajorant actual upper) :
    CoefficientMajorant actual.reverse upper.reverse := by
  induction paid with
  | nil => exact .nil
  | cons head rest inductionHypothesis =>
      rewrite [Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Reverse.reverse_cons]
      exact Purelib.Data.List.Append.forall₂_append inductionHypothesis (.cons head .nil)

/-- Original dense conversions preserve the same displayed coefficient majorant. -/
public theorem toDense_majorant {actual upper : Basic.CoefficientPolynomial}
    (paid : CoefficientMajorant actual.coefficients upper.coefficients) :
    CoefficientMajorant (toDense actual).coeffs (toDense upper).coeffs := by
  rewrite [toDense_coeffs, toDense_coeffs]
  exact reverse_majorant paid

/-- The actual descending derivative is the normalization of the same finite weighted line table.

The original derivative readings agree at each rational parameter. Their
finite normalized coefficient words therefore agree by finite root counting.
-/
public theorem toDense_derivative_normalize (source : Basic.CoefficientPolynomial) :
    Dense.Derivative.derivative (toDense source) = (toDense (Derivative.derivative source)).normalize := by
  have outputNormalized :
      (Dense.Derivative.derivative (toDense source)).normalize =
        Dense.Derivative.derivative (toDense source) := by
    have normalizedStep (coefficients : List Rational)
        (state : DensePolynomial Rational × DensePolynomial Rational)
        (initial : state.2.normalize = state.2) :
        (coefficients.foldl Dense.Derivative.derivativeStep state).2.normalize =
          (coefficients.foldl Dense.Derivative.derivativeStep state).2 := by
      induction coefficients generalizing state with
      | nil => exact initial
      | cons head rest inductionHypothesis =>
          exact inductionHypothesis _ (DensePolynomial.normalize_add _ _)
    exact normalizedStep (toDense source).coeffs (0, 0) DensePolynomial.normalize_zero
  apply Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
    outputNormalized (DensePolynomial.normalize_normalize _)
  intro time
  rewrite [DensePolynomial.eval_normalize, eval]
  exact derivative_eval source time

end Purelib.Polynomial.Ascending.Rational.Dense
