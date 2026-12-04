module

public import Purelib.RationalFunctions.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.Dense
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient.Endpoint
public import Purelib.Data.Gaussian.Cast
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates

/-! # Positive real-axis steps in an original rational polynomial quotient -/

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Rational.Bounds

/-- The actual scalar denominator excludes zeros of the same original real-axis quotient. -/
private theorem defined_of_dense (expression : RationalPolynomial) (time : Rational)
    (nonzero : (Dense.toDense expression.denominator).eval time ≠ 0) : expression.Defined (ofCoordinate time) := by
  have scalarNonzero := nonzero
  rw [Dense.eval] at scalarNonzero
  intro zero
  change GaussianEvaluation.eval expression.denominator (ofCoordinate time) = 0 at zero
  have read := GaussianEvaluation.eval_scalar time expression.denominator
  exact scalarNonzero (congrArg Canonical.re (read.symm.trans zero))

/-- Preserve the original denominator near the real-axis origin by its finite scalar bound. -/
public def denominatorRadius (expression : RationalPolynomial) (defined : expression.Defined (ofCoordinate 0)) :
    {radius : Rational // 0 < radius ∧ radius ≤ 1 ∧
      ∀ time : Rational, 0 ≤ time → time ≤ radius → expression.Defined (ofCoordinate time)} :=
  let denominator := Dense.toDense expression.denominator
  let guard := Quotient.denominatorRadius denominator (expression.dense_denominator_ne denominator rfl 0 defined)
  ⟨guard.val, guard.property.1, guard.property.2.1, fun time nonnegative within =>
    defined_of_dense expression time (guard.property.2.2 time nonnegative within)⟩

/-- A positive right interval on the original real-axis numerator and denominator tables. -/
public abbrev RightPositive (expression : RationalPolynomial) :=
  Quotient.RightPositive (Dense.toDense expression.numerator) (Dense.toDense expression.denominator)

namespace RightPositive

variable {expression : RationalPolynomial}

/-- The original ascending quotient is defined throughout the same retained right interval. -/
public theorem original_defined (saved : RightPositive expression) (time : Rational)
    (nonnegative : 0 ≤ time) (inside : time ≤ saved.radius) : expression.Defined (ofCoordinate time) :=
  defined_of_dense expression time (saved.defined time nonnegative inside)

/-- The original real-axis quotient reading is strictly positive up to the same selected radius. -/
public theorem original_strict (saved : RightPositive expression) (time : Rational)
    (positive : 0 < time) (inside : time ≤ saved.radius) : 0 < (expression.eval (ofCoordinate time)).re := by
  have read := expression.dense_eval _ _ rfl rfl time (saved.original_defined time positive.le inside)
  rw [read]
  exact saved.strict time positive inside

/-- A genuinely positive original value at the origin yields the retained positive right interval. -/
public def ofPositive (expression : RationalPolynomial) (defined : expression.Defined (ofCoordinate 0))
    (anchor : 0 < (expression.eval (ofCoordinate 0)).re) : RightPositive expression :=
  let numerator := Dense.toDense expression.numerator
  let denominator := Dense.toDense expression.denominator
  have original := expression.dense_eval numerator denominator rfl rfl 0 defined
  Quotient.RightPositive.ofPositive numerator denominator
    (expression.dense_denominator_ne denominator rfl 0 defined)
    (by
      rw [original] at anchor
      exact anchor)

/-- An original zero anchor and its strictly positive formal derivative yield the retained positive right interval. -/
public def ofZeroDerivative (expression : RationalPolynomial) (defined : expression.Defined (ofCoordinate 0))
    (zero : (expression.eval (ofCoordinate 0)).re = 0)
    (increasing : 0 < (expression.derivativeEval (ofCoordinate 0)).re) : RightPositive expression :=
  let numerator := Dense.toDense expression.numerator
  let denominator := Dense.toDense expression.denominator
  have original := expression.dense_eval numerator denominator rfl rfl 0 defined
  have derivative := expression.dense_derivativeEval numerator denominator rfl rfl _ _ rfl rfl 0 defined
  Quotient.RightPositive.ofZeroDerivative numerator denominator
    (expression.dense_denominator_ne denominator rfl 0 defined)
    (by
      rw [original] at zero
      exact zero)
    (by
      rw [derivative] at increasing
      exact increasing)

end RightPositive

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
