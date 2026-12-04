module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Positive quotient floors from original interval certificates

Independent numerator and denominator certificates and the retained quotient
Horner bank determine a positive floor when the actual quotient is positive.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational

variable {numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational}
  {interval : Rat.Interval.Bounds}

/-- The retained numerator clearance and quotient ceiling determine a positive scalar floor. -/
def positiveFloor (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (numeratorSign : Dense.Rational.Sign.Interval.Basic.Certificate numerator interval)
    (denominatorSign : Dense.Rational.Sign.Interval.Basic.Certificate denominator interval) : Rational :=
  numeratorSign.squaredFloor / values.denominatorBounds.value /
    (values.numeratorBounds.value / denominatorSign.squaredFloor + 1)

/-- Independent original squared floors and retained quotient ceilings determine a scalar floor. -/
def positiveFloorOfFloors
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (numeratorFloor denominatorFloor : Rational) : Rational :=
  numeratorFloor / values.denominatorBounds.value /
    (values.numeratorBounds.value / denominatorFloor + 1)

/-- A positive value with known square bounds has a positive rational lower bound. -/
private theorem positive_of_square_bounds (value lower upper : Rational) (positive : 0 < value)
    (lowerPositive : 0 < lower) (lowerBound : lower ≤ value ^ 2)
    (upperNonnegative : 0 ≤ upper) (upperBound : value ^ 2 ≤ upper) :
    0 < lower / (upper + 1) ∧ lower / (upper + 1) ≤ value := by
  have onePositive : 0 < upper + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct
    upperNonnegative (by decide)
  have square := Arithmetic.sq_nonneg_direct (value - 1)
  have sum := Arithmetic.add_le_add_direct square positive.le
  have rearranged : 0 ≤ value ^ 2 + 1 - value := sum.trans_eq (by ring1)
  have valueBound : value ≤ upper + 1 :=
    (Arithmetic.le_of_sub_nonneg_direct rearranged).trans
      (Arithmetic.add_le_add_right_direct upperBound 1)
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct valueBound positive.le
  have squaredBound : value ^ 2 ≤ value * (upper + 1) :=
    (show value ^ 2 = value * value by ring1).trans_le multiplied
  have paid : lower ≤ value * (upper + 1) := lowerBound.trans squaredBound
  exact ⟨Fraction.Order.Field.div_pos_direct lowerPositive onePositive,
    (Fraction.Order.Field.div_le_iff_pos onePositive).mpr paid⟩

/-- Genuine original-table floors bound a positive original quotient below.

The floor follows from the retained quotient caches and independent numerator
and denominator inequalities. Positivity belongs to the actual quotient; it
is not inferred from its squared numerator. -/
theorem positiveFloor_le_ofFloors (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (numeratorFloor denominatorFloor : Rational)
    (numeratorPositive : 0 < numeratorFloor) (denominatorPositive : 0 < denominatorFloor)
    (time : Rational) (inside : interval.Contains time)
    (numeratorLower : numeratorFloor ≤ numerator.eval time ^ 2)
    (denominatorLower : denominatorFloor ≤ denominator.eval time ^ 2)
    (positive : 0 < (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re) :
    0 < positiveFloorOfFloors values numeratorFloor denominatorFloor ∧
      positiveFloorOfFloors values numeratorFloor denominatorFloor ≤
        (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  have defined := expression.defined_ofFloor denominatorOriginal denominatorFloor denominatorPositive time
    denominatorLower
  have original := expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal time defined
  have ratioPositive : 0 < numerator.eval time / denominator.eval time := by
    rewrite [original] at positive
    exact positive
  have numeratorUpper : numerator.eval time ^ 2 ≤ values.numeratorBounds.value := by
    rewrite [values.numeratorBounds_original]
    exact Lipschitz.eval_sq_le numerator interval inside
  have denominatorUpper : denominator.eval time ^ 2 ≤ values.denominatorBounds.value := by
    rewrite [values.denominatorBounds_original]
    exact Lipschitz.eval_sq_le denominator interval inside
  have denominatorSquarePositive := denominatorPositive.trans_le denominatorLower
  have denominatorCeilingPositive := denominatorSquarePositive.trans_le denominatorUpper
  have lowerPositive : 0 < numeratorFloor / values.denominatorBounds.value :=
    Fraction.Order.Field.div_pos_direct numeratorPositive denominatorCeilingPositive
  have lower : numeratorFloor / values.denominatorBounds.value ≤
      numerator.eval time ^ 2 / denominator.eval time ^ 2 :=
    (Fraction.Order.Field.divide_mono numeratorLower denominatorCeilingPositive).trans
      (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.sq_nonneg_direct _) denominatorSquarePositive denominatorUpper)
  have ratioSquare : (numerator.eval time / denominator.eval time) ^ 2 =
      numerator.eval time ^ 2 / denominator.eval time ^ 2 := by
    rewrite [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
    rfl
  have upper : (numerator.eval time / denominator.eval time) ^ 2 ≤
      values.numeratorBounds.value / denominatorFloor := by
    rewrite [ratioSquare]
    exact (Fraction.Order.Field.divide_mono numeratorUpper denominatorSquarePositive).trans
      (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        ((Arithmetic.sq_nonneg_direct _).trans numeratorUpper) denominatorPositive denominatorLower)
  have upperNonnegative : 0 ≤ values.numeratorBounds.value / denominatorFloor :=
    Fraction.Order.Field.div_nonneg_direct
      ((Arithmetic.sq_nonneg_direct _).trans numeratorUpper) denominatorPositive.le
  have actual := positive_of_square_bounds (numerator.eval time / denominator.eval time)
    (numeratorFloor / values.denominatorBounds.value)
    (values.numeratorBounds.value / denominatorFloor) ratioPositive lowerPositive
    (ratioSquare.symm ▸ lower) upperNonnegative upper
  rewrite [original]
  exact actual

/-- Independent successful numerator and denominator certificates bound the actual positive quotient below.

The same original dense tables, their supplied quotient caches and their exact source equations determine the
floor. Positivity is the actual quotient's own evidence; no sign follows from a square clearance alone.
-/
theorem positiveFloor_le_ofSigns (expression : RationalPolynomial)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (numeratorSign : Dense.Rational.Sign.Interval.Basic.Certificate numerator interval)
    (denominatorSign : Dense.Rational.Sign.Interval.Basic.Certificate denominator interval)
    (time : Rational) (inside : interval.Contains time)
    (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (positive : 0 < (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re) :
    0 < positiveFloor values numeratorSign denominatorSign ∧
      positiveFloor values numeratorSign denominatorSign ≤
        (expression.eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  have original := expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal time defined
  have ratioPositive : 0 < numerator.eval time / denominator.eval time := by
    rewrite [original] at positive
    exact positive
  have numeratorLower := numeratorSign.squaredFloor_le_eval_sq inside
  have denominatorLower := denominatorSign.squaredFloor_le_eval_sq inside
  have numeratorUpper : numerator.eval time ^ 2 ≤ values.numeratorBounds.value := by
    rewrite [values.numeratorBounds_original]
    exact Lipschitz.eval_sq_le numerator interval inside
  have denominatorUpper : denominator.eval time ^ 2 ≤ values.denominatorBounds.value := by
    rewrite [values.denominatorBounds_original]
    exact Lipschitz.eval_sq_le denominator interval inside
  have denominatorSquarePositive := denominatorSign.squaredFloor_pos.trans_le denominatorLower
  have denominatorCeilingPositive := denominatorSquarePositive.trans_le denominatorUpper
  have lowerPositive : 0 < numeratorSign.squaredFloor / values.denominatorBounds.value :=
    Fraction.Order.Field.div_pos_direct numeratorSign.squaredFloor_pos denominatorCeilingPositive
  have lower : numeratorSign.squaredFloor / values.denominatorBounds.value ≤
      numerator.eval time ^ 2 / denominator.eval time ^ 2 :=
    (Fraction.Order.Field.divide_mono numeratorLower denominatorCeilingPositive).trans
      (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.sq_nonneg_direct _) denominatorSquarePositive denominatorUpper)
  have ratioSquare : (numerator.eval time / denominator.eval time) ^ 2 =
      numerator.eval time ^ 2 / denominator.eval time ^ 2 := by
    rewrite [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
    rfl
  have upper := denominatorSign.ratio_sq_le inside numeratorUpper
  have upperNonnegative : 0 ≤ values.numeratorBounds.value / denominatorSign.squaredFloor :=
    Fraction.Order.Field.div_nonneg_direct
      ((Arithmetic.sq_nonneg_direct _).trans numeratorUpper) denominatorSign.squaredFloor_pos.le
  have actual := positive_of_square_bounds (numerator.eval time / denominator.eval time)
    (numeratorSign.squaredFloor / values.denominatorBounds.value)
    (values.numeratorBounds.value / denominatorSign.squaredFloor) ratioPositive lowerPositive
    (ratioSquare.symm ▸ lower) upperNonnegative upper
  rewrite [original]
  exact actual

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

end
