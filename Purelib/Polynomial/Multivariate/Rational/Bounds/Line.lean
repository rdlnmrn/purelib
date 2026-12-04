module

import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Polynomial.Ascending.Rational.Majorant
public import Purelib.Polynomial.Multivariate.Rational.Integral

/-!
# Coefficient majorants of plane polynomial restrictions

One fixed coordinate radius bounds the actual coefficient tables for every
horizontal or vertical line of a given sparse polynomial.
-/

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- Taking the absolute value of a finite natural power raises the original magnitude to that power. -/
private theorem abs_power (value : Rational) : ∀ exponent : Nat,
    Fraction.abs (value ^ exponent) = Fraction.abs value ^ exponent
  | 0 => by
      change Fraction.abs 1 = 1
      exact Bounds.Abs.abs_of_nonnegative (by decide)
  | exponent + 1 => by
      change Fraction.abs (value ^ exponent * value) = Fraction.abs value ^ exponent * Fraction.abs value
      rewrite [Bounds.Abs.abs_mul_direct, abs_power value exponent]
      rfl

/-- The actual restricted scalar fits the same original term's majorant. -/
private theorem term_majorant (degree exponent : Nat) (coefficient fixed radius : Rational)
    (fixedBound : Fraction.abs fixed ≤ radius) :
    CoefficientMajorant (Monomial.monomial degree (coefficient * fixed ^ exponent)).coefficients
      (Monomial.monomial degree (Fraction.abs coefficient * radius ^ exponent)).coefficients := by
  apply monomial_majorant
  rewrite [Bounds.Abs.abs_mul_direct, abs_power]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct fixed) fixedBound exponent)
    (Arithmetic.abs_nonneg_direct coefficient)

/-- Bound the retained line terms along the given free coordinate.

Each term uses its original free exponent and the original absolute
coefficient times the common radius raised to the fixed exponent.
-/
private def lineMajorantTerms (free fixed : Fin 2) (radius : Rational) :
    List (Term Rational 2) → CoefficientPolynomial
  | [] => Basic.zero
  | first :: remaining =>
      Basic.add (Monomial.monomial (first.monomial.exponent free)
        (Fraction.abs first.coefficient * radius ^ first.monomial.exponent fixed))
        (lineMajorantTerms free fixed radius remaining)

/-- The majorant of the original horizontal coefficient tables at one whole-region radius. -/
public def horizontalMajorant (polynomial : Sparse Rational 2) (radius : Rational) : CoefficientPolynomial :=
  lineMajorantTerms 0 1 radius polynomial.terms

/-- The majorant of the original vertical coefficient tables at one whole-region radius. -/
public def verticalMajorant (polynomial : Sparse Rational 2) (radius : Rational) : CoefficientPolynomial :=
  lineMajorantTerms 1 0 radius polynomial.terms

/-- Every original horizontal table on the retained radius has the same bounded coefficient spine. -/
public theorem horizontal_coefficients_le (polynomial : Sparse Rational 2) {fixed radius : Rational}
    (fixedBound : Fraction.abs fixed ≤ radius) :
    CoefficientMajorant (polynomial.horizontal fixed).coefficients
      (polynomial.horizontalMajorant radius).coefficients := by
  change CoefficientMajorant (Terms.horizontal fixed polynomial.terms).coefficients
    (lineMajorantTerms 0 1 radius polynomial.terms).coefficients
  induction polynomial.terms with
  | nil => exact .nil
  | cons term remaining inductionHypothesis =>
      exact add_majorant (term_majorant (term.monomial.exponent 0) (term.monomial.exponent 1)
        term.coefficient fixed radius fixedBound) inductionHypothesis

/-- Every original vertical table on the retained radius has the same bounded coefficient spine. -/
public theorem vertical_coefficients_le (polynomial : Sparse Rational 2) {fixed radius : Rational}
    (fixedBound : Fraction.abs fixed ≤ radius) :
    CoefficientMajorant (polynomial.vertical fixed).coefficients
      (polynomial.verticalMajorant radius).coefficients := by
  change CoefficientMajorant (Terms.vertical fixed polynomial.terms).coefficients
    (lineMajorantTerms 1 0 radius polynomial.terms).coefficients
  induction polynomial.terms with
  | nil => exact .nil
  | cons term remaining inductionHypothesis =>
      exact add_majorant (term_majorant (term.monomial.exponent 1) (term.monomial.exponent 0)
        term.coefficient fixed radius fixedBound) inductionHypothesis

end Purelib.Polynomial.Multivariate.Sparse
