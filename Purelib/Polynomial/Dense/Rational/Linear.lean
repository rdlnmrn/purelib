module

public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Rational.Division
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact readings of rational linear coefficient tables

The original descending pair retains its slope and constant coefficient.
A nonzero slope fixes its normalized degree. Dividing two such original
tables has the displayed constant remainder, including a zero remainder.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Linear

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- The original two-slot linear table evaluates to its scalar affine expression. -/
theorem eval (slope intercept point : Fraction.Rational) :
    (⟨[slope, intercept]⟩ : CoordinatePolynomial).eval point = slope * point + intercept := by
  change (0 * point + slope) * point + intercept = slope * point + intercept
  ring1

/-- A nonzero retained slope makes the original two-slot polynomial fail the zero test. -/
theorem isZero_false {slope intercept : Fraction.Rational} (nonzero : slope ≠ 0) :
    (⟨[slope, intercept]⟩ : CoordinatePolynomial).isZero = false := by
  change (⟨[slope, intercept]⟩ : CoordinatePolynomial).normalize.coeffs.isEmpty = false
  rewrite [DensePolynomial.normalize_linear_of_leading_ne_zero nonzero]
  rfl

/-- A nonzero slope retains both original normalized coefficient slots. -/
theorem degreeCount {slope intercept : Fraction.Rational} (nonzero : slope ≠ 0) :
    (⟨[slope, intercept]⟩ : CoordinatePolynomial).degreeCount = 2 := by
  change (⟨[slope, intercept]⟩ : CoordinatePolynomial).normalize.coeffs.length = 2
  rewrite [DensePolynomial.normalize_linear_of_leading_ne_zero nonzero]
  rfl

/-- The original linear table has degree one whenever its retained slope is nonzero. -/
theorem natDegree {slope intercept : Fraction.Rational} (nonzero : slope ≠ 0) :
    (⟨[slope, intercept]⟩ : CoordinatePolynomial).natDegree = 1 := by
  change (⟨[slope, intercept]⟩ : CoordinatePolynomial).degreeCount - 1 = 1
  rewrite [degreeCount nonzero]
  rfl

/-- Dividing original linear tables leaves their scalar constant remainder in normalized form.

The supplied divisor slope is nonzero. The constant quotient and remainder
satisfy the same pointwise division identity, and the original finite
remainder-uniqueness theorem identifies the retained long-division output.
The dividend slope and scalar remainder may both vanish.
-/
theorem remainder (firstSlope firstIntercept lastSlope lastIntercept : Fraction.Rational)
    (nonzero : lastSlope ≠ 0) :
    (DensePolynomial.divMod (⟨[firstSlope, firstIntercept]⟩ : CoordinatePolynomial)
      (⟨[lastSlope, lastIntercept]⟩ : CoordinatePolynomial)).remainder =
        (DensePolynomial.constant (firstIntercept - (firstSlope / lastSlope) * lastIntercept)).normalize := by
  apply Eq.symm
  apply Division.remainder_unique _ _ (DensePolynomial.constant (firstSlope / lastSlope))
  · exact isZero_false nonzero
  · exact DensePolynomial.normalize_normalize _
  · rewrite [DensePolynomial.degreeCount_normalize, degreeCount nonzero]
    exact Nat.lt_of_le_of_lt (DensePolynomial.degreeCount_constant_le_one _) (by decide)
  · intro point
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_constant, eval,
      DensePolynomial.eval_constant, eval]
    have cancel := Fraction.Field.div_mul_cancel_of_ne firstSlope lastSlope nonzero
    calc
      _ = firstIntercept + ((firstSlope / lastSlope) * lastSlope) * point := by ring1
      _ = firstSlope * point + firstIntercept := by
        rewrite [cancel]
        ring1

end Purelib.Polynomial.Dense.Rational.Linear
