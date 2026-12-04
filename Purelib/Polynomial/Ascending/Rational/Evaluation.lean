module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Rational.Monomial

import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

open Purelib.Data.Rat

open Purelib.Polynomial

section
@[expose] public section

/-!
# Low-to-high finite polynomials for transcendental identities

This is a deliberately small, executable polynomial kernel.  A polynomial is
only a displayed finite list of rational coefficients, stored from constant
term upward.  It exists to prove finite Taylor identities without importing a
sparse-polynomial or formal-power-series API.
-/

namespace Purelib.Polynomial.Ascending.Rational.Evaluation

/-- Evaluate an ascending rational coefficient list by finite Horner recursion. -/
def scalarEvalCoefficients (radius : Fraction.Rational) :
    List Fraction.Rational → Fraction.Rational
  | [] => 0
  | coefficient :: remaining =>
      coefficient + radius * scalarEvalCoefficients radius remaining

/-- Evaluate a retained rational polynomial at a rational argument. -/
def scalarEval (radius : Fraction.Rational) (polynomial :
  CoefficientPolynomial) : Fraction.Rational :=
  scalarEvalCoefficients radius polynomial.coefficients

/-- Scalar Horner evaluation preserves padded coefficient-list addition. -/
theorem scalarEvalCoefficients_add (radius : Fraction.Rational)
  : ∀ left right,
    scalarEvalCoefficients radius (Basic.addCoefficients left right) =
      scalarEvalCoefficients radius left +
        scalarEvalCoefficients radius right
  | [], right => by
      rw [Basic.addCoefficients, scalarEvalCoefficients,
        Fraction.Field.zero_add]
  | left, [] => by
      rw [Basic.addCoefficients_nil_right, scalarEvalCoefficients]
      ring1
  | left :: leftTail, right :: rightTail => by
      rw [Basic.addCoefficients, scalarEvalCoefficients,
        scalarEvalCoefficients, scalarEvalCoefficients,
        scalarEvalCoefficients_add radius leftTail rightTail]
      ring1

/-- Scalar evaluation preserves polynomial addition. -/
@[simp] theorem scalarEval_add (radius : Fraction.Rational)
    (left right : CoefficientPolynomial) :
    scalarEval radius (Basic.add left right) =
      scalarEval radius left + scalarEval radius right :=
  scalarEvalCoefficients_add radius left.coefficients right.coefficients

/-- A prefixed zero block contributes the corresponding power of the evaluation argument. -/
theorem scalarEvalCoefficients_shift (radius :
  Fraction.Rational) :
    ∀ count coefficients,
      scalarEvalCoefficients radius
          (List.replicate count 0 ++ coefficients) =
        radius ^ count * scalarEvalCoefficients radius coefficients
  | 0, coefficients => by
      rw [List.replicate_zero, List.nil_append, pow_zero]
      ring1
  | count + 1, coefficients => by
      rw [List.replicate_succ, List.cons_append, scalarEvalCoefficients,
        scalarEvalCoefficients_shift radius count coefficients,
          pow_succ]
      ring1

/-- Evaluation of a shifted polynomial is the argument power times the original value. -/
@[simp] theorem scalarEval_shift (radius : Fraction.Rational)
  (count : Nat)
    (polynomial : CoefficientPolynomial) :
    scalarEval radius (Basic.shift count polynomial) =
      radius ^ count * scalarEval radius polynomial :=
  scalarEvalCoefficients_shift radius count polynomial.coefficients

/-- Evaluation of a constant polynomial returns its rational value. -/
@[simp] theorem scalarEval_constant (radius value :
  Fraction.Rational) :
    scalarEval radius (Basic.constant value) = value := by
  change value + radius * 0 = value
  ring1

/-- Evaluation of a monomial is its coefficient times the argument raised to its degree. -/
@[simp] theorem scalarEval_monomial (radius : Fraction.Rational)
  (degree : Nat)
    (value : Fraction.Rational) :
    scalarEval radius (Monomial.monomial degree value) = value * radius
      ^ degree := by
  rw [Monomial.monomial, scalarEval_shift,
    scalarEval_constant]
  ring1
end Purelib.Polynomial.Ascending.Rational.Evaluation

end

public section

namespace Purelib.Polynomial.Ascending.Rational.Evaluation

/-- The original affine coefficient table evaluates to the same supplied affine parameter. -/
theorem scalarEval_linear (radius origin slope : Fraction.Rational) :
    scalarEval radius (Basic.linear origin slope) = origin + slope * radius := by
  change origin + radius * (slope + radius * 0) = origin + slope * radius
  ring1

/-- Scalar Horner evaluation reads the same coefficientwise scaling without changing its retained table. -/
private theorem scalarEvalCoefficients_scale (radius factor : Fraction.Rational) : ∀ coefficients,
    scalarEvalCoefficients radius (coefficients.map (factor * ·)) =
      factor * scalarEvalCoefficients radius coefficients
  | [] => by dsimp only [List.map, scalarEvalCoefficients]; ring1
  | head :: tail => by
      rewrite [List.map_cons, scalarEvalCoefficients, scalarEvalCoefficients,
        scalarEvalCoefficients_scale radius factor tail]
      ring1

/-- Scalar evaluation preserves the original polynomial coefficient scaling operation. -/
theorem scalarEval_scale (radius factor : Fraction.Rational) (polynomial : CoefficientPolynomial) :
    scalarEval radius (Basic.scale factor polynomial) = factor * scalarEval radius polynomial :=
  scalarEvalCoefficients_scale radius factor polynomial.coefficients

/-- Scalar Horner evaluation reads the original finite convolution product. -/
private theorem scalarEvalCoefficients_mul (radius : Fraction.Rational) : ∀ left right,
    scalarEvalCoefficients radius (Basic.mulCoefficients left right) =
      scalarEvalCoefficients radius left * scalarEvalCoefficients radius right
  | [], _ => by dsimp only [Basic.mulCoefficients, scalarEvalCoefficients]; ring1
  | head :: tail, right => by
      rewrite [Basic.mulCoefficients, scalarEvalCoefficients_add, scalarEvalCoefficients_scale,
        scalarEvalCoefficients, scalarEvalCoefficients_mul radius tail right, scalarEvalCoefficients]
      ring1

/-- Scalar evaluation preserves multiplication of the same original ascending coefficient tables. -/
theorem scalarEval_mul (radius : Fraction.Rational) (left right : CoefficientPolynomial) :
    scalarEval radius (Basic.mul left right) = scalarEval radius left * scalarEval radius right :=
  scalarEvalCoefficients_mul radius left.coefficients right.coefficients

/-- Scalar evaluation reads every actual retained polynomial power as the corresponding scalar power. -/
theorem scalarEval_pow (radius : Fraction.Rational) (polynomial : CoefficientPolynomial) : ∀ count,
    scalarEval radius (Basic.pow polynomial count) = scalarEval radius polynomial ^ count
  | 0 => by change 1 + radius * 0 = _; ring1
  | count + 1 => by
      rewrite [Basic.pow, scalarEval_mul, scalarEval_pow radius polynomial count, pow_succ]
      rfl

end Purelib.Polynomial.Ascending.Rational.Evaluation
