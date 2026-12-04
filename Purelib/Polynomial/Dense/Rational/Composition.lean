module

public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Multiplication.Basic
public import Purelib.Data.Rat.Fraction.Field

/-!
# Finite composition of dense rational polynomials

The original outer coefficient table is folded in its retained order using
the supplied inner polynomial. Evaluation gives the corresponding scalar
composition on every displayed rational point.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Compose the retained dense coefficient tables by their finite Horner fold. -/
@[expose] def compose (outer inner : CoordinatePolynomial) : CoordinatePolynomial :=
  outer.coeffs.foldl (fun accumulator coefficient => accumulator * inner + DensePolynomial.constant coefficient) 0

/-- Evaluate the original finite substitution fold at one rational point. -/
private theorem fold_eval (inner : CoordinatePolynomial) (point : Rational) :
    ∀ (coefficients : List Rational) (accumulator : CoordinatePolynomial),
      (coefficients.foldl (fun current coefficient => current * inner + DensePolynomial.constant coefficient)
        accumulator).eval point =
      coefficients.foldl (fun current coefficient => current * inner.eval point + coefficient)
        (accumulator.eval point)
  | [], _ => rfl
  | coefficient :: remaining, accumulator => by
      change (remaining.foldl (fun current coefficient => current * inner + DensePolynomial.constant coefficient)
        (accumulator * inner + DensePolynomial.constant coefficient)).eval point = _
      rewrite [fold_eval inner point remaining, DensePolynomial.eval_add, DensePolynomial.eval_mul,
        DensePolynomial.eval_constant]
      rfl

/-- The composed table evaluates to the outer polynomial at the original inner value. -/
theorem eval_compose (outer inner : CoordinatePolynomial) (point : Rational) :
    (compose outer inner).eval point = outer.eval (inner.eval point) := by
  change (outer.coeffs.foldl
    (fun accumulator coefficient => accumulator * inner + DensePolynomial.constant coefficient) 0).eval point = _
  rewrite [fold_eval, DensePolynomial.eval_zero]
  rfl

end Purelib.Polynomial.Dense.Rational.Composition

end
