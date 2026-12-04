module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Tactic.Ring

/-!
# Rational parameters from a circle quarter to a diamond side

The same retained numerator and denominator tables map the original unit
circle quarter parameter to the first diamond side. Their actual quotient
rule, exact secant and quadratic remainder give finite whole-cell control;
no inverse parameter or completed integral is needed.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The original rational parameter from the unit circle quarter to the first diamond side. -/
@[expose] def parameter : RationalPolynomial := ⟨⟨[0, 2]⟩, ⟨[1, 2, -1]⟩⟩

/-- The scalar denominator of the retained circle-to-diamond parameter. -/
@[expose] def denominator (time : Rational) : Rational := 1 + 2 * time - time ^ 2

/-- The scalar diamond coordinate read by the same retained rational parameter. -/
@[expose] def value (time : Rational) : Rational := 2 * time / denominator time

/-- The actual scalar quotient-rule velocity of the circle-to-diamond parameter. -/
@[expose] def tangent (time : Rational) : Rational := 2 * (1 + time ^ 2) / denominator time ^ 2

/-- The stored numerator table evaluates to twice the original scalar time. -/
theorem numerator_eval (time : Rational) :
    GaussianEvaluation.eval parameter.numerator (Gaussian.Cast.Path.ofCoordinate time) = coordinate (2 * time) := by
  change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar time) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 0 + time * (2 + time * 0) = 2 * time
    ring1
  · rfl

/-- The stored denominator table evaluates to its original scalar quadratic. -/
theorem denominator_eval (time : Rational) :
    GaussianEvaluation.eval parameter.denominator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (denominator time) := by
  change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar time) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 1 + time * (2 + time * (-1 + time * 0)) = denominator time
    dsimp only [denominator]
    ring1
  · rfl

/-- A nonzero actual scalar denominator certifies the same retained parameter's domain. -/
theorem defined (time : Rational) (nonzero : denominator time ≠ 0) :
    parameter.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  intro zero
  rewrite [denominator_eval] at zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The original rational parameter reads its same scalar diamond coordinate. -/
theorem eval (time : Rational) (nonzero : denominator time ≠ 0) :
    parameter.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate (value time) := by
  dsimp only [RationalPolynomial.eval]
  rewrite [numerator_eval, denominator_eval]
  exact (Gaussian.RationalEmbedding.coordinate_div _ _ nonzero).symm

/-- The stored numerator derivative is the constant polynomial two. -/
private theorem numerator_derivative : Derivative.derivative parameter.numerator = Basic.constant 2 := by
  change (⟨[(1 : Rational) * 2]⟩ : Basic.CoefficientPolynomial) = ⟨[2]⟩
  rewrite [Fraction.Field.one_mul]
  rfl

/-- The stored denominator derivative is its original linear table. -/
private theorem denominator_derivative :
    Derivative.derivative parameter.denominator = Basic.linear 2 (-2) := by
  change (⟨[(1 : Rational) * 2, 2 * (-1)]⟩ : Basic.CoefficientPolynomial) = ⟨[2, -2]⟩
  rewrite [Fraction.Field.one_mul]
  rfl

/-- The actual retained quotient-rule derivative reads the stated scalar velocity.

The guard certifies the original denominator table. Both formal derivative
tables belong to that same retained rational expression.
-/
theorem derivative (time : Rational) (nonzero : denominator time ≠ 0) :
    parameter.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = coordinate (tangent time) := by
  dsimp only [RationalPolynomial.derivativeEval]
  rewrite [numerator_derivative, denominator_derivative, numerator_eval, denominator_eval,
]
  have scalar (polynomial : Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
        coordinate (scalarEval time polynomial) := GaussianEvaluation.eval_scalar time polynomial
  rewrite [scalar, scalar]
  have first : scalarEval time (Basic.constant 2) = (2 : Rational) := by
    change 2 + time * 0 = 2
    ring1
  have second : scalarEval time (Basic.linear 2 (-2)) = 2 - 2 * time := by
    change 2 + time * (-2 + time * 0) = 2 - 2 * time
    ring1
  have subtract (left right : Rational) : coordinate left - coordinate right = coordinate (left - right) :=
    (Gaussian.Cast.ofCoordinate_sub left right).symm
  rewrite [first, second, ← Gaussian.RationalEmbedding.coordinate_mul,
    ← Gaussian.RationalEmbedding.coordinate_mul, subtract,
    ← Gaussian.RationalEmbedding.coordinate_mul]
  have numerator : 2 * denominator time - (2 * time) * (2 - 2 * time) = 2 * (1 + time ^ 2) := by
    dsimp only [denominator]
    ring1
  rewrite [numerator, ← pow_two]
  exact (Gaussian.RationalEmbedding.coordinate_div _ _
    (by rewrite [pow_two]; exact Fraction.Field.mul_ne_zero_direct nonzero nonzero)).symm

/-- The denominator retains a unit floor and a ceiling of two throughout the original quarter interval.

Both inequalities concern every original parameter between zero and one,
including the axes and endpoints; no parameter inverse is assumed.
-/
theorem denominator_bounds {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ denominator time ∧ denominator time ≤ 2 := by
  constructor
  · apply Arithmetic.le_of_sub_nonneg_direct
    have positive := Arithmetic.mul_nonneg_direct lower
      (Arithmetic.sub_nonneg_direct (upper.trans (by decide : (1 : Rational) ≤ 2)))
    exact positive.trans_eq (by dsimp only [denominator]; ring1)
  · apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (1 - time)).trans_eq (by dsimp only [denominator]; ring1)

/-- Every original unit-circle quarter parameter has the same retained denominator domain. -/
theorem unit_defined {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    parameter.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  defined time ((show (0 : Rational) < 1 by decide).trans_le (denominator_bounds lower upper).1).ne'

/-- The original unit interval maps into the same original diamond-side parameter interval.

The unit denominator floor supplies actual quotient positivity. The upper
bound follows from the original squared parameter bound.
-/
theorem inside {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ value time ∧ value time ≤ 1 := by
  have positive := (show (0 : Rational) < 1 by decide).trans_le (denominator_bounds lower upper).1
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) lower) positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    rewrite [Fraction.Field.one_mul]
    apply Arithmetic.le_of_sub_nonneg_direct
    have square := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow] at square
    exact (Arithmetic.sub_nonneg_direct square).trans_eq (by dsimp only [denominator]; ring1)

/-- The actual first circle endpoint maps to the actual first diamond endpoint. -/
theorem initial : value 0 = 0 := by decide

/-- The actual last circle endpoint maps to the actual last diamond endpoint. -/
theorem terminal : value 1 = 1 := by decide

/-- The exact secant reads the same two original scalar denominators.

Only the two original denominator guards are required. The formula does
not divide by the time displacement and also covers equal parameters.
-/
theorem difference (first second : Rational)
    (firstNonzero : denominator first ≠ 0) (secondNonzero : denominator second ≠ 0) :
    value first - value second =
      (2 * (1 + first * second) / (denominator first * denominator second)) * (first - second) := by
  have firstCancel := Fraction.Field.div_mul_cancel_of_ne (2 * first) (denominator first) firstNonzero
  have secondCancel := Fraction.Field.div_mul_cancel_of_ne (2 * second) (denominator second) secondNonzero
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero)
  calc
    _ = ((2 * first / denominator first) * denominator first) * denominator second -
        ((2 * second / denominator second) * denominator second) * denominator first := by
      dsimp only [value]
      ring1
    _ = (2 * first) * denominator second - (2 * second) * denominator first := by
      rewrite [firstCancel, secondCancel]
      rfl
    _ = (2 * (1 + first * second)) * (first - second) := by dsimp only [denominator]; ring1
    _ = _ := by
      rewrite [show (2 * (1 + first * second) / (denominator first * denominator second) *
          (first - second)) * (denominator first * denominator second) =
        ((2 * (1 + first * second) / (denominator first * denominator second)) *
          (denominator first * denominator second)) * (first - second) by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero)]
      rfl

/-- The exact quadratic remainder retains the original base-point quotient-rule tangent.

The second parameter supplies the actual tangent. Clearing only the two
retained denominators gives the displayed quadratic displacement factor.
-/
theorem remainder (first second : Rational)
    (firstNonzero : denominator first ≠ 0) (secondNonzero : denominator second ≠ 0) :
    value first - value second - tangent second * (first - second) =
      (2 * ((1 + second ^ 2) * first + 2 * second - 2) /
        (denominator first * denominator second ^ 2)) * (first - second) ^ 2 := by
  have firstCancel := Fraction.Field.div_mul_cancel_of_ne (2 * first) (denominator first) firstNonzero
  have secondCancel := Fraction.Field.div_mul_cancel_of_ne (2 * second) (denominator second) secondNonzero
  have squareNonzero : denominator second ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct secondNonzero secondNonzero
  have tangentCancel := Fraction.Field.div_mul_cancel_of_ne (2 * (1 + second ^ 2))
    (denominator second ^ 2) squareNonzero
  have productNonzero := Fraction.Field.mul_ne_zero_direct firstNonzero squareNonzero
  apply Fraction.Field.mul_right_cancel_of_ne productNonzero
  calc
    _ = ((2 * first / denominator first) * denominator first) * denominator second ^ 2 -
        ((2 * second / denominator second) * denominator second) * denominator first * denominator second -
        ((2 * (1 + second ^ 2) / denominator second ^ 2) * denominator second ^ 2) *
          (first - second) * denominator first := by dsimp only [value, tangent]; ring1
    _ = (2 * first) * denominator second ^ 2 - (2 * second) * denominator first * denominator second -
        (2 * (1 + second ^ 2)) * (first - second) * denominator first := by
      rewrite [firstCancel, secondCancel, tangentCancel]
      rfl
    _ = (2 * ((1 + second ^ 2) * first + 2 * second - 2)) * (first - second) ^ 2 := by
      dsimp only [denominator]
      ring1
    _ = _ := by
      rewrite [show (2 * ((1 + second ^ 2) * first + 2 * second - 2) /
            (denominator first * denominator second ^ 2) * (first - second) ^ 2) *
          (denominator first * denominator second ^ 2) =
        ((2 * ((1 + second ^ 2) * first + 2 * second - 2) /
          (denominator first * denominator second ^ 2)) *
            (denominator first * denominator second ^ 2)) * (first - second) ^ 2 by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ productNonzero]
      rfl

/-- The actual unit-cell secant coefficient is nonnegative and at most four. -/
private theorem secant_bounds {first second : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    0 ≤ 2 * (1 + first * second) / (denominator first * denominator second) ∧
      2 * (1 + first * second) / (denominator first * denominator second) ≤ 4 := by
  have firstFloor := (denominator_bounds firstLower firstUpper).1
  have secondFloor := (denominator_bounds secondLower secondUpper).1
  have productLower : 1 ≤ denominator first * denominator second :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstFloor secondFloor (by decide)
        ((by decide : (0 : Rational) ≤ 1).trans firstFloor))
  have positive := (show (0 : Rational) < 1 by decide).trans_le productLower
  have nonnegative := Arithmetic.mul_nonneg_direct firstLower secondLower
  have productUpper : first * second ≤ 1 :=
    (Arithmetic.mul_le_mul_direct firstUpper secondUpper secondLower (by decide)).trans_eq (by decide)
  have numeratorUpper : 2 * (1 + first * second) ≤ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) productUpper)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by decide)
  constructor
  · exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) nonnegative)) positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    exact numeratorUpper.trans
      ((show (4 : Rational) = 4 * 1 by decide).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct productLower (by decide)))

/-- The same original quotient-rule tangent has a uniform squared bound of sixteen.

The unit-cell secant coefficient at equal parameters lies between zero
and four; its square bounds this actual quotient-rule reading.
-/
theorem tangent_bound {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangent time ^ 2 ≤ 16 := by
  have actual := secant_bounds lower upper lower upper
  rewrite [← pow_two, ← pow_two] at actual
  change 0 ≤ tangent time ∧ tangent time ≤ 4 at actual
  exact (Arithmetic.pow_le_pow_direct actual.1 actual.2 2).trans_eq (by decide)

/-- The parameter displacement is controlled by sixteen times the original squared time displacement.

Both parameters remain in the original unit cell. The exact secant and its
uniform coefficient bound provide the estimate, including equal endpoints.
-/
theorem displacement_bound {first second : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    (value first - value second) ^ 2 ≤ 16 * (first - second) ^ 2 := by
  have actual := secant_bounds firstLower firstUpper secondLower secondUpper
  have square := (Arithmetic.pow_le_pow_direct actual.1 actual.2 2).trans_eq (show (4 : Rational) ^ 2 = 16 by decide)
  rewrite [difference first second
    ((show (0 : Rational) < 1 by decide).trans_le (denominator_bounds firstLower firstUpper).1).ne'
    ((show (0 : Rational) < 1 by decide).trans_le (denominator_bounds secondLower secondUpper).1).ne',
    show (2 * (1 + first * second) / (denominator first * denominator second) * (first - second)) ^ 2 =
      (2 * (1 + first * second) / (denominator first * denominator second)) ^ 2 * (first - second) ^ 2 by ring1]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct square (Arithmetic.sq_nonneg_direct _)

/-- The exact remainder coefficient retains a unit denominator floor and two-sided numerator bound. -/
private theorem remainder_coefficient_bounds {first second : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    -(4 : Rational) ≤ 2 * ((1 + second ^ 2) * first + 2 * second - 2) /
        (denominator first * denominator second ^ 2) ∧
      2 * ((1 + second ^ 2) * first + 2 * second - 2) /
        (denominator first * denominator second ^ 2) ≤ 4 := by
  have squareNonnegative := Arithmetic.sq_nonneg_direct second
  have squareUpper := Arithmetic.pow_le_pow_direct secondLower secondUpper 2
  rewrite [one_pow] at squareUpper
  have coefficientLower : 0 ≤ 1 + second ^ 2 :=
    Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) squareNonnegative
  have coefficientUpper : 1 + second ^ 2 ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareUpper).trans_eq (by decide)
  have firstTermLower := Arithmetic.mul_nonneg_direct coefficientLower firstLower
  have firstTermUpper : (1 + second ^ 2) * first ≤ 2 :=
    (Arithmetic.mul_le_mul_direct coefficientUpper firstUpper firstLower (by decide)).trans_eq (by decide)
  have secondTermLower := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) secondLower
  have secondTermUpper : 2 * second ≤ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct secondUpper (by decide : (0 : Rational) ≤ 2)).trans_eq (by decide)
  have sumLower := Arithmetic.add_le_add_direct firstTermLower secondTermLower
  have sumUpper := Arithmetic.add_le_add_direct firstTermUpper secondTermUpper
  have numeratorLower : -(4 : Rational) ≤ 2 * ((1 + second ^ 2) * first + 2 * second - 2) := by
    have translated := Arithmetic.add_le_add_right_direct sumLower (-2)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct translated (by decide : (0 : Rational) ≤ 2)
    exact (show -(4 : Rational) = 2 * ((0 + 0) + -2) by ring1).trans_le
      (scaled.trans_eq (by ring1))
  have numeratorUpper : 2 * ((1 + second ^ 2) * first + 2 * second - 2) ≤ 4 := by
    have translated := Arithmetic.add_le_add_right_direct sumUpper (-2)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct translated (by decide : (0 : Rational) ≤ 2)
    exact (show _ = 2 * (((1 + second ^ 2) * first + 2 * second) + -2) by ring1).trans_le
      (scaled.trans_eq (by decide))
  have firstFloor := (denominator_bounds firstLower firstUpper).1
  have secondFloor := (denominator_bounds secondLower secondUpper).1
  have secondSquare : 1 ≤ denominator second ^ 2 := by
    exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) secondFloor 2)
  have productLower : 1 ≤ denominator first * denominator second ^ 2 :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstFloor secondSquare (by decide)
        ((by decide : (0 : Rational) ≤ 1).trans firstFloor))
  have positive := (show (0 : Rational) < 1 by decide).trans_le productLower
  have paid : 4 ≤ 4 * (denominator first * denominator second ^ 2) :=
    (show (4 : Rational) = 4 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct productLower (by decide))
  constructor
  · apply (Field.le_div_iff_pos positive).mpr
    exact (show (-4 : Rational) * (denominator first * denominator second ^ 2) =
      -(4 * (denominator first * denominator second ^ 2)) by ring1).trans_le
        ((Arithmetic.neg_le_neg_direct paid).trans numeratorLower)
  · exact (Field.div_le_iff_pos positive).mpr (numeratorUpper.trans paid)

/-- The actual retained quotient and tangent have a uniform quadratic remainder bound on the original unit cell.

Both original parameters range over the whole closed unit interval. The
true quotient remainder coefficient has absolute value at most four.
-/
theorem remainder_bound {first second : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    (value first - value second - tangent second * (first - second)) ^ 2 ≤ 16 * (first - second) ^ 4 := by
  have actual := remainder_coefficient_bounds firstLower firstUpper secondLower secondUpper
  have square := (Bounds.Square.sq_le_sq_of_bounds actual.1 actual.2).trans_eq (show (4 : Rational) ^ 2 = 16 by decide)
  rewrite [remainder first second
    ((show (0 : Rational) < 1 by decide).trans_le (denominator_bounds firstLower firstUpper).1).ne'
    ((show (0 : Rational) < 1 by decide).trans_le (denominator_bounds secondLower secondUpper).1).ne',
    show (2 * ((1 + second ^ 2) * first + 2 * second - 2) /
        (denominator first * denominator second ^ 2) * (first - second) ^ 2) ^ 2 =
      (2 * ((1 + second ^ 2) * first + 2 * second - 2) /
        (denominator first * denominator second ^ 2)) ^ 2 * (first - second) ^ 4 by ring1]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct square
    ((show (0 : Rational) ≤ ((first - second) ^ 2) ^ 2 from Arithmetic.sq_nonneg_direct _).trans_eq (by ring1))

/-- The actual diamond radius and retained parameter denominator recover the original circle radius square.

The equality uses the same rational coordinate and its original nonzero
denominator. No completed norm or parameter inverse occurs.
-/
theorem radius (time : Rational) (nonzero : denominator time ≠ 0) :
    ((1 - value time) ^ 2 + value time ^ 2) * denominator time ^ 2 = (1 + time ^ 2) ^ 2 := by
  have cancel : value time * denominator time = 2 * time := Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  calc
    _ = (denominator time - value time * denominator time) ^ 2 + (value time * denominator time) ^ 2 := by ring1
    _ = (denominator time - 2 * time) ^ 2 + (2 * time) ^ 2 := by rewrite [cancel]; rfl
    _ = _ := by dsimp only [denominator]; ring1

/-- The actual mapped diamond position retains zero exclusion on the same original parameter domain. -/
theorem radius_nonzero (time : Rational) (nonzero : denominator time ≠ 0) :
    (1 - value time) ^ 2 + value time ^ 2 ≠ 0 := by
  intro zero
  have original := radius time nonzero
  rewrite [zero, Fraction.Field.zero_mul_direct] at original
  have circleNonzero := kernel_scalar_denominator_nonzero time
  have squareNonzero : (1 + time ^ 2) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct circleNonzero circleNonzero
  exact squareNonzero original.symm

/-- The original first diamond-side turning kernel pulls back to the original unit-circle kernel.

The actual quotient-rule tangent is retained. The original radius identity
and denominator guard derive this scalar coefficient equality; an integral
or period comparison is not assumed.
-/
theorem kernel (time : Rational) (nonzero : denominator time ≠ 0) :
    (1 / ((1 - value time) ^ 2 + value time ^ 2)) * tangent time = 2 / (1 + time ^ 2) := by
  have original := radius time nonzero
  have circleNonzero := kernel_scalar_denominator_nonzero time
  have squareNonzero : (1 + time ^ 2) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct circleNonzero circleNonzero
  dsimp only [tangent]
  rewrite [Fraction.Field.div_mul_div_direct, Fraction.Field.one_mul, original]
  exact Fraction.Field.div_eq_div_of_cross_mul squareNonzero circleNonzero (by ring1)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
