module

public import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Original rational polynomial arithmetic

Finite numerator and denominator products construct arithmetic on the original
rational expression records. Exact readbacks and domain laws keep the original
denominator conditions explicit, including the extra numerator needed by division.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)

/-- Admit the original polynomial with the unit denominator table. -/
@[expose] def ofPolynomial (polynomial : CoefficientPolynomial) : RationalPolynomial :=
  ⟨polynomial, Basic.one⟩

/-- Add two original rational expressions with their actual numerator cross-products and common denominator product. -/
@[expose] def add (left right : RationalPolynomial) : RationalPolynomial :=
  ⟨Basic.add (Basic.mul left.numerator right.denominator) (Basic.mul right.numerator left.denominator),
    Basic.mul left.denominator right.denominator⟩

/-- The sum retains both original denominator domains at the same Gaussian point. -/
theorem add_defined (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) : (add left right).Defined point := by
  dsimp only [Defined, add]
  rewrite [GaussianEvaluation.eval_mul]
  exact Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined

/-- The actual numerator cross-products read the sum of the two original quotients on their common domain. -/
theorem add_eval (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) :
    (add left right).eval point = left.eval point + right.eval point := by
  dsimp only [eval, add]
  rewrite [GaussianEvaluation.eval_add, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul,
    GaussianEvaluation.eval_mul]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)
  rewrite [ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)]
  have regrouped :
      (GaussianEvaluation.eval left.numerator point / GaussianEvaluation.eval left.denominator point +
        GaussianEvaluation.eval right.numerator point / GaussianEvaluation.eval right.denominator point) *
          (GaussianEvaluation.eval left.denominator point * GaussianEvaluation.eval right.denominator point) =
      (GaussianEvaluation.eval left.numerator point / GaussianEvaluation.eval left.denominator point *
        GaussianEvaluation.eval left.denominator point) * GaussianEvaluation.eval right.denominator point +
      (GaussianEvaluation.eval right.numerator point / GaussianEvaluation.eval right.denominator point *
        GaussianEvaluation.eval right.denominator point) * GaussianEvaluation.eval left.denominator point := by ring1
  rewrite [regrouped, ExplicitField.div_mul_cancel _ leftDefined, ExplicitField.div_mul_cancel _ rightDefined]
  rfl

/-- Multiply the two original numerator tables and the two original denominator tables. -/
@[expose] def mul (left right : RationalPolynomial) : RationalPolynomial :=
  ⟨Basic.mul left.numerator right.numerator, Basic.mul left.denominator right.denominator⟩

/-- Divide the two original expressions using their original numerator and denominator cross products. -/
@[expose] def div (left right : RationalPolynomial) : RationalPolynomial :=
  ⟨Basic.mul left.numerator right.denominator, Basic.mul left.denominator right.numerator⟩

/-- The unit denominator of an admitted original polynomial reads one. -/
theorem ofPolynomial_denominator (polynomial : CoefficientPolynomial) (point : Canonical) :
    GaussianEvaluation.eval (ofPolynomial polynomial).denominator point = 1 := by
  change GaussianEvaluation.eval (Basic.constant 1) point = 1
  change Gaussian.Scale.scale 1 1 + point * 0 = 1
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1

/-- Admitting an original polynomial preserves its actual Gaussian value. -/
theorem ofPolynomial_eval (polynomial : CoefficientPolynomial) (point : Canonical) :
    (ofPolynomial polynomial).eval point = GaussianEvaluation.eval polynomial point := by
  dsimp only [eval]
  rewrite [ofPolynomial_denominator, ExplicitField.div_one]
  rfl

/-- The quotient-rule reading of an admitted original polynomial is its original polynomial derivative value. -/
theorem ofPolynomial_derivativeEval (polynomial : CoefficientPolynomial) (point : Canonical) :
    (ofPolynomial polynomial).derivativeEval point =
      GaussianEvaluation.eval (Derivative.derivative polynomial) point := by
  have unit : GaussianEvaluation.eval Basic.one point = 1 := ofPolynomial_denominator polynomial point
  have derivativeZero : GaussianEvaluation.eval (Derivative.derivative Basic.one) point = 0 := rfl
  dsimp only [derivativeEval, ofPolynomial]
  simp only [unit, derivativeZero, -eq_self, -iff_self]
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero,
    Gaussian.Basic.mul_one, ExplicitField.div_one]
  rfl

/-- Every admitted original polynomial has its actual unit denominator domain. -/
theorem ofPolynomial_defined (polynomial : CoefficientPolynomial) (point : Canonical) :
    (ofPolynomial polynomial).Defined point := by
  dsimp only [Defined]
  rewrite [ofPolynomial_denominator]
  exact Gaussian.BoundaryCanonical.one_ne_zero

/-- Multiplication preserves the original common denominator domain. -/
theorem mul_defined (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) : (mul left right).Defined point := by
  dsimp only [Defined, mul]
  rewrite [GaussianEvaluation.eval_mul]
  exact Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined

/-- The original product reading is the product of the same original quotient readings on their common domain. -/
theorem mul_eval (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) :
    (mul left right).eval point = left.eval point * right.eval point := by
  dsimp only [eval, mul]
  rewrite [GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)
  rewrite [ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)]
  have regrouped : (GaussianEvaluation.eval left.numerator point / GaussianEvaluation.eval left.denominator point *
      (GaussianEvaluation.eval right.numerator point / GaussianEvaluation.eval right.denominator point)) *
      (GaussianEvaluation.eval left.denominator point * GaussianEvaluation.eval right.denominator point) =
      (GaussianEvaluation.eval left.numerator point / GaussianEvaluation.eval left.denominator point *
        GaussianEvaluation.eval left.denominator point) *
      (GaussianEvaluation.eval right.numerator point / GaussianEvaluation.eval right.denominator point *
        GaussianEvaluation.eval right.denominator point) := by ring1
  rewrite [regrouped, ExplicitField.div_mul_cancel _ leftDefined, ExplicitField.div_mul_cancel _ rightDefined]
  rfl

/-- The original rational product has the actual product-rule derivative on both original denominator domains.

The finite coefficient product rule is read at the same Gaussian point.
Cancellation uses the squares of those same original denominators; no
cancelled expression replaces either original domain.
-/
theorem mul_derivativeEval (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) :
    (mul left right).derivativeEval point = left.derivativeEval point * right.eval point +
      left.eval point * right.derivativeEval point := by
  let ln := GaussianEvaluation.eval left.numerator point
  let ld := GaussianEvaluation.eval left.denominator point
  let rn := GaussianEvaluation.eval right.numerator point
  let rd := GaussianEvaluation.eval right.denominator point
  let ln' := GaussianEvaluation.eval (Derivative.derivative left.numerator) point
  let ld' := GaussianEvaluation.eval (Derivative.derivative left.denominator) point
  let rn' := GaussianEvaluation.eval (Derivative.derivative right.numerator) point
  let rd' := GaussianEvaluation.eval (Derivative.derivative right.denominator) point
  have numeratorDerivative : GaussianEvaluation.eval
      (Derivative.derivative (Basic.mul left.numerator right.numerator)) point = ln' * rn + ln * rn' := by
    rewrite [GaussianEvaluation.eval_eq_of_coefficientwise
      (Derivative.derivative_mul left.numerator right.numerator) point,
      GaussianEvaluation.eval_add, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
    rfl
  have denominatorDerivative : GaussianEvaluation.eval
      (Derivative.derivative (Basic.mul left.denominator right.denominator)) point = ld' * rd + ld * rd' := by
    rewrite [GaussianEvaluation.eval_eq_of_coefficientwise
      (Derivative.derivative_mul left.denominator right.denominator) point,
      GaussianEvaluation.eval_add, GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
    rfl
  have leftSquare : ld * ld ≠ 0 := Gaussian.Field.mul_ne_zero_direct leftDefined leftDefined
  have rightSquare : rd * rd ≠ 0 := Gaussian.Field.mul_ne_zero_direct rightDefined rightDefined
  have productDenominator : ld * rd ≠ 0 := Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined
  have common : (ld * rd) * (ld * rd) ≠ 0 :=
    Gaussian.Field.mul_ne_zero_direct productDenominator productDenominator
  have leftDerivative : left.derivativeEval point * (ld * ld) = ln' * ld - ln * ld' :=
    ExplicitField.div_mul_cancel _ leftSquare
  have rightDerivative : right.derivativeEval point * (rd * rd) = rn' * rd - rn * rd' :=
    ExplicitField.div_mul_cancel _ rightSquare
  have leftValue : left.eval point * ld = ln := ExplicitField.div_mul_cancel _ leftDefined
  have rightValue : right.eval point * rd = rn := ExplicitField.div_mul_cancel _ rightDefined
  have productClear : (mul left right).derivativeEval point * ((ld * rd) * (ld * rd)) =
      (ln' * rn + ln * rn') * (ld * rd) - (ln * rn) * (ld' * rd + ld * rd') := by
    dsimp only [derivativeEval, mul]
    rewrite [numeratorDerivative, denominatorDerivative, GaussianEvaluation.eval_mul,
      GaussianEvaluation.eval_mul]
    exact ExplicitField.div_mul_cancel _ common
  have rightClear : (left.derivativeEval point * right.eval point + left.eval point * right.derivativeEval point) *
      ((ld * rd) * (ld * rd)) = (ln' * ld - ln * ld') * rn * rd + ln * ld * (rn' * rd - rn * rd') := by
    calc
      _ = (left.derivativeEval point * (ld * ld)) * (right.eval point * rd) * rd +
          (left.eval point * ld) * ld * (right.derivativeEval point * (rd * rd)) := by ring1
      _ = _ := by rewrite [leftDerivative, rightDerivative, leftValue, rightValue]; rfl
  apply Gaussian.Field.mul_right_cancel_of_ne common
  exact productClear.trans ((show
    (ln' * rn + ln * rn') * (ld * rd) - (ln * rn) * (ld' * rd + ld * rd') =
      (ln' * ld - ln * ld') * rn * rd + ln * ld * (rn' * rd - rn * rd') by ring1).trans rightClear.symm)

/-- Multiply the original numerator and denominator by the same retained denominator table.

The finite operation keeps every original denominator zero. On real
parameters its new denominator is the square of the original scalar
reading, so genuine squared-floor bounds can admit either original sign.
-/
def squareDenominator (expression : RationalPolynomial) : RationalPolynomial :=
  ⟨Basic.mul expression.numerator expression.denominator, Basic.mul expression.denominator expression.denominator⟩

/-- Both computed finite tables are literal products of the same retained original tables. -/
private theorem squareDenominator_tables_proof (expression : RationalPolynomial) :
    (squareDenominator expression).numerator = Basic.mul expression.numerator expression.denominator ∧
      (squareDenominator expression).denominator = Basic.mul expression.denominator expression.denominator :=
  ⟨rfl, rfl⟩

/-- Read both actual squared-denominator tables without reconstructing their original products. -/
theorem squareDenominator_tables (expression : RationalPolynomial) :
    (squareDenominator expression).numerator = Basic.mul expression.numerator expression.denominator ∧
      (squareDenominator expression).denominator = Basic.mul expression.denominator expression.denominator :=
  squareDenominator_tables_proof expression

/-- Squaring the denominator preserves exactly the original Gaussian denominator domain. -/
theorem squareDenominator_defined_iff (expression : RationalPolynomial) (point : Canonical) :
    (squareDenominator expression).Defined point ↔ expression.Defined point := by
  dsimp only [Defined]
  rewrite [(squareDenominator_tables expression).2, GaussianEvaluation.eval_mul]
  constructor
  · intro actual zero
    apply actual
    rewrite [zero, Gaussian.Basic.mul_zero]
    rfl
  · intro actual
    exact Gaussian.Field.mul_ne_zero_direct actual actual

/-- The computed finite quotient reads the same original integrand on its exact original domain.

This is guarded finite field cancellation of the two actual products.
It does not differentiate a pointwise identity or discard an original pole.
-/
theorem squareDenominator_eval (expression : RationalPolynomial) (point : Canonical)
    (defined : expression.Defined point) :
    (squareDenominator expression).eval point = expression.eval point := by
  change GaussianEvaluation.eval (squareDenominator expression).numerator point /
    GaussianEvaluation.eval (squareDenominator expression).denominator point = _
  rewrite [(squareDenominator_tables expression).1, (squareDenominator_tables expression).2,
    GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct defined defined)
  rewrite [ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct defined defined)]
  have original : expression.eval point * GaussianEvaluation.eval expression.denominator point =
      GaussianEvaluation.eval expression.numerator point := ExplicitField.div_mul_cancel _ defined
  calc
    _ = (expression.eval point * GaussianEvaluation.eval expression.denominator point) *
        GaussianEvaluation.eval expression.denominator point := by rewrite [original]; rfl
    _ = _ := by ring1

/-- A nonzero original quotient reading has a nonzero original numerator reading. -/
theorem numerator_nonzero (expression : RationalPolynomial) (point : Canonical)
    (nonzero : expression.eval point ≠ 0) : GaussianEvaluation.eval expression.numerator point ≠ 0 := by
  intro numeratorZero
  apply nonzero
  dsimp only [eval]
  rewrite [numeratorZero, ExplicitField.zero_div]
  rfl

/-- Division preserves the original denominator domain when the actual original divisor reading is also nonzero. -/
theorem div_defined (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightNonzero : right.eval point ≠ 0) : (div left right).Defined point := by
  dsimp only [Defined, div]
  rewrite [GaussianEvaluation.eval_mul]
  exact Gaussian.Field.mul_ne_zero_direct leftDefined (right.numerator_nonzero point rightNonzero)

/-- Original division reads the same quotient where both denominators and the actual divisor are clear. -/
theorem div_eval (left right : RationalPolynomial) (point : Canonical)
    (leftDefined : left.Defined point) (rightDefined : right.Defined point)
    (rightNonzero : right.eval point ≠ 0) : (div left right).eval point = left.eval point / right.eval point := by
  have numeratorNonzero := right.numerator_nonzero point rightNonzero
  have rightNumerator : GaussianEvaluation.eval right.numerator point =
      right.eval point * GaussianEvaluation.eval right.denominator point :=
    (ExplicitField.div_mul_cancel _ rightDefined).symm
  change (GaussianEvaluation.eval (Basic.mul left.numerator right.denominator) point /
      GaussianEvaluation.eval (Basic.mul left.denominator right.numerator) point) = _
  rewrite [GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct leftDefined numeratorNonzero)
  rewrite [ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct leftDefined numeratorNonzero)]
  have regrouped : (left.eval point / right.eval point) *
      (GaussianEvaluation.eval left.denominator point * GaussianEvaluation.eval right.numerator point) =
      ((left.eval point / right.eval point) * right.eval point) *
        (GaussianEvaluation.eval left.denominator point * GaussianEvaluation.eval right.denominator point) := by
    rewrite [rightNumerator]
    ring1
  rewrite [regrouped, ExplicitField.div_mul_cancel _ rightNonzero]
  change _ = (GaussianEvaluation.eval left.numerator point / GaussianEvaluation.eval left.denominator point) * _
  rewrite [← Gaussian.Basic.mul_assoc, ExplicitField.div_mul_cancel _ leftDefined]
  rfl

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
