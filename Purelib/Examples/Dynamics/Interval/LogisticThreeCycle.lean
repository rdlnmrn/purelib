module

public import Purelib.Polynomial.Ascending.Rational.Composition
public import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Logistic polynomial and its cubic cycle factor

The exact coefficient and endpoint calculations identify three disjoint
sign-changing intervals for a cubic preserved by the logistic map. These
finite data do not by themselves construct or select the corresponding root
channels.
-/

public section
namespace Purelib.Examples.Dynamics.Interval.LogisticThreeCycle

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational

/-- Read the literal `24` through the direct integer cast. -/
private theorem cast_twenty_four : (24 : Fraction.Rational) = Fraction.Cast.fromInt 24 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 24

/-- Read the literal `56` through the direct integer cast. -/
private theorem cast_fifty_six : (56 : Fraction.Rational) = Fraction.Cast.fromInt 56 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 56

/-- Read the literal `64` through the direct integer cast. -/
private theorem cast_sixty_four : (64 : Fraction.Rational) = Fraction.Cast.fromInt 64 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 64

/-- Read the literal `80` through the direct integer cast. -/
private theorem cast_eighty : (80 : Fraction.Rational) = Fraction.Cast.fromInt 80 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 80

/-- Read the literal `112` through the direct integer cast. -/
private theorem cast_one_twelve : (112 : Fraction.Rational) = Fraction.Cast.fromInt 112 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 112

/-- The logistic polynomial `4*x*(1-x)`, in ascending coefficient order. -/
@[expose] def logistic : Basic.CoefficientPolynomial := ⟨[0, 4, -4]⟩

/-- The cubic `64*x³ - 112*x² + 56*x - 7`, in ascending coefficient order. -/
@[expose] def cycleFactor : Basic.CoefficientPolynomial := ⟨[-7, 56, -112, 64]⟩

/-- The cofactor `1 - 24*x + 80*x² - 64*x³`, in ascending coefficient order. -/
@[expose] def imageCofactor : Basic.CoefficientPolynomial := ⟨[1, -24, 80, -64]⟩

/-- Composition and multiplication yield the same complete padded coefficient table.

The two zero entries are retained because substitution and multiplication use
different finite table shapes; they do not alter either polynomial's value.
-/
theorem coefficient_identity :
    Composition.compose cycleFactor logistic =
      Basic.add (Basic.mul cycleFactor imageCofactor) ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by
  unfold cycleFactor logistic imageCofactor
  rw [cast_twenty_four, cast_fifty_six, cast_sixty_four, cast_eighty, cast_one_twelve]
  apply congrArg Basic.CoefficientPolynomial.mk
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · simp only [Fraction.Field.zero_add, Fraction.Field.zero_mul_direct,
      Fraction.Field.mul_zero_direct,
      Fraction.Field.mul_one_direct, add_zero]
    decide
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · simp only [Fraction.Field.zero_add, Fraction.Field.zero_mul_direct,
      Fraction.Field.mul_zero_direct,
      Fraction.Field.mul_one_direct, add_zero]
    decide
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · decide
  apply congrArg₂ List.cons
  · decide
  rfl

/-- The logistic image carries each zero of the cubic to another zero.

The equation evaluates the original coefficient tables at the actual input
and its logistic image.
-/
theorem image_identity (x : Fraction.Rational) :
    Evaluation.scalarEval (Evaluation.scalarEval x logistic) cycleFactor =
      Evaluation.scalarEval x cycleFactor * Evaluation.scalarEval x imageCofactor := by
  change -7 + (0 + x * (4 + x * (-4 + x * 0))) *
      (56 + (0 + x * (4 + x * (-4 + x * 0))) *
        (-112 + (0 + x * (4 + x * (-4 + x * 0))) *
          (64 + (0 + x * (4 + x * (-4 + x * 0))) * 0))) =
    (-7 + x * (56 + x * (-112 + x * (64 + x * 0)))) *
      (1 + x * (-24 + x * (80 + x * (-64 + x * 0))))
  ring1

/-- The cofactor of the cubic cycle factor in the third return difference. -/
@[expose] def returnCofactor : Basic.CoefficientPolynomial := ⟨[0, -9, 120, -432, 576, -256]⟩

/-- The third logistic return difference has the original cubic cycle factor.

This is an identity at every rational input, not an observation of finitely
many values. It exposes the original factor and the same input for later
transport to operational polynomial evaluations.
-/
theorem third_return_identity (x : Fraction.Rational) :
    Evaluation.scalarEval (Evaluation.scalarEval (Evaluation.scalarEval x logistic) logistic) logistic - x =
      Evaluation.scalarEval x cycleFactor * Evaluation.scalarEval x returnCofactor := by
  change
    0 + (0 + (0 + x * (4 + x * (-4 + x * 0))) *
      (4 + (0 + x * (4 + x * (-4 + x * 0))) *
        (-4 + (0 + x * (4 + x * (-4 + x * 0))) * 0))) *
      (4 + (0 + (0 + x * (4 + x * (-4 + x * 0))) *
        (4 + (0 + x * (4 + x * (-4 + x * 0))) *
          (-4 + (0 + x * (4 + x * (-4 + x * 0))) * 0))) *
        (-4 + (0 + (0 + x * (4 + x * (-4 + x * 0))) *
          (4 + (0 + x * (4 + x * (-4 + x * 0))) *
            (-4 + (0 + x * (4 + x * (-4 + x * 0))) * 0))) * 0)) - x =
    (-7 + x * (56 + x * (-112 + x * (64 + x * 0)))) *
      (0 + x * (-9 + x * (120 + x * (-432 + x * (576 + x * (-256 + x * 0))))))
  ring1

/-- The cubic changes from negative to positive across `(1/6,1/5)`. -/
theorem first_signs :
    Evaluation.scalarEval (1 / 6) cycleFactor < 0 ∧
      0 < Evaluation.scalarEval (1 / 5) cycleFactor := by
  unfold cycleFactor
  rw [cast_fifty_six, cast_sixty_four, cast_one_twelve]
  constructor <;> decide

/-- The cubic changes from positive to negative across `(3/5,5/8)`. -/
theorem second_signs :
    0 < Evaluation.scalarEval (3 / 5) cycleFactor ∧
      Evaluation.scalarEval (5 / 8) cycleFactor < 0 := by
  unfold cycleFactor
  rw [cast_fifty_six, cast_sixty_four, cast_one_twelve]
  constructor <;> decide

/-- The cubic changes from negative to positive across `(15/16,1)`. -/
theorem third_signs :
    Evaluation.scalarEval (15 / 16) cycleFactor < 0 ∧
      0 < Evaluation.scalarEval 1 cycleFactor := by
  unfold cycleFactor
  rw [cast_fifty_six, cast_sixty_four, cast_one_twelve]
  constructor <;> decide

/-- The logistic evaluation has its factored scalar form. -/
theorem logistic_identity (x : Fraction.Rational) :
    Evaluation.scalarEval x logistic = 4 * x * (1 - x) := by
  change 0 + x * (4 + x * (-4 + x * 0)) = _
  ring1

/-- The gap from one to the logistic value is the square of `2*x-1`. -/
theorem logistic_upper_identity (x : Fraction.Rational) :
    1 - Evaluation.scalarEval x logistic = (2 * x - 1) ^ 2 := by
  rw [logistic_identity]
  ring1

/-- The logistic map carries the entire rational interval `[0,1]` into itself.

The upper bound allows equality at the critical point `1/2`.
-/
theorem logistic_range (x : Fraction.Rational) (lower : 0 ≤ x) (upper : x ≤ 1) :
    0 ≤ Evaluation.scalarEval x logistic ∧ Evaluation.scalarEval x logistic ≤ 1 := by
  have first : 0 ≤ 4 * x := Arithmetic.mul_nonneg_direct
    (show (0 : Fraction.Rational) ≤ 4 by decide) lower
  have second : 0 ≤ 1 - x := Arithmetic.sub_nonneg_direct upper
  have resultLower : 0 ≤ Evaluation.scalarEval x logistic := by
    rw [logistic_identity]
    exact Arithmetic.mul_nonneg_direct first second
  have resultGap : 0 ≤ 1 - Evaluation.scalarEval x logistic := by
    rw [logistic_upper_identity]
    exact Arithmetic.sq_nonneg_direct (2 * x - 1)
  exact ⟨resultLower, Arithmetic.le_of_sub_nonneg_direct resultGap⟩

/-- Bound the logistic image using the two factors on an entire rational interval. -/
theorem logistic_interval_bounds (lower upper x : Fraction.Rational)
    (lowerNonnegative : 0 ≤ lower) (upperAtMostOne : upper ≤ 1)
    (lowerBound : lower ≤ x) (upperBound : x ≤ upper) :
    4 * lower * (1 - upper) ≤ Evaluation.scalarEval x logistic ∧
      Evaluation.scalarEval x logistic ≤ 4 * upper * (1 - lower) := by
  have xNonnegative : 0 ≤ x := lowerNonnegative.trans lowerBound
  have upperNonnegative : 0 ≤ upper := xNonnegative.trans upperBound
  have xAtMostOne : x ≤ 1 := upperBound.trans upperAtMostOne
  have positiveFour : (0 : Fraction.Rational) ≤ 4 := by decide
  have lowerFour : 4 * lower ≤ 4 * x :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct lowerBound positiveFour
  have upperFour : 4 * x ≤ 4 * upper :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct upperBound positiveFour
  have lowerComplement : 1 - upper ≤ 1 - x :=
    Arithmetic.sub_le_sub_left_direct upperBound 1
  have upperComplement : 1 - x ≤ 1 - lower :=
    Arithmetic.sub_le_sub_left_direct lowerBound 1
  have lowerComplementNonnegative : 0 ≤ 1 - upper :=
    Arithmetic.sub_nonneg_direct upperAtMostOne
  have xComplementNonnegative : 0 ≤ 1 - x :=
    Arithmetic.sub_nonneg_direct xAtMostOne
  have xFourNonnegative : 0 ≤ 4 * x :=
    Arithmetic.mul_nonneg_direct positiveFour xNonnegative
  have upperFourNonnegative : 0 ≤ 4 * upper :=
    Arithmetic.mul_nonneg_direct positiveFour upperNonnegative
  rw [logistic_identity]
  exact ⟨Arithmetic.mul_le_mul_direct lowerFour lowerComplement
      lowerComplementNonnegative xFourNonnegative,
    Arithmetic.mul_le_mul_direct upperFour upperComplement
      xComplementNonnegative upperFourNonnegative⟩

/-- The first two images of the first cubic-root interval lie in separated rational ranges.

The estimates hold for every rational input in the interval and use the
nonnegative factors of the logistic map. The second image may reach `1`.
-/
theorem first_iterate_bounds (x : Fraction.Rational) (lower : 1 / 6 ≤ x) (upper : x ≤ 1 / 5) :
    8 / 15 ≤ Evaluation.scalarEval x logistic ∧ Evaluation.scalarEval x logistic ≤ 2 / 3 ∧
      32 / 45 ≤ Evaluation.scalarEval (Evaluation.scalarEval x logistic) logistic ∧
      Evaluation.scalarEval (Evaluation.scalarEval x logistic) logistic ≤ 1 := by
  have first := logistic_interval_bounds (1 / 6) (1 / 5) x (by decide) (by decide) lower upper
  have firstLower : 8 / 15 ≤ Evaluation.scalarEval x logistic := by
    have constant : (8 / 15 : Fraction.Rational) = 4 * (1 / 6) * (1 - 1 / 5) := by decide
    rw [constant]
    exact first.1
  have firstUpper : Evaluation.scalarEval x logistic ≤ 2 / 3 := by
    have constant : (2 / 3 : Fraction.Rational) = 4 * (1 / 5) * (1 - 1 / 6) := by decide
    rw [constant]
    exact first.2
  have second := logistic_interval_bounds (8 / 15) (2 / 3) (Evaluation.scalarEval x logistic)
    (by decide) (by decide) firstLower firstUpper
  have secondLower : 32 / 45 ≤ Evaluation.scalarEval (Evaluation.scalarEval x logistic) logistic := by
    have castThirtyTwo : (32 : Fraction.Rational) = Fraction.Cast.fromInt 32 := by
      simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 32
    have castFortyFive : (45 : Fraction.Rational) = Fraction.Cast.fromInt 45 := by
      simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 45
    have constant : (32 / 45 : Fraction.Rational) = 4 * (8 / 15) * (1 - 2 / 3) := by
      rw [castThirtyTwo, castFortyFive]
      decide
    rw [constant]
    exact second.1
  have nonnegative : 0 ≤ Evaluation.scalarEval x logistic :=
    (show (0 : Fraction.Rational) ≤ 8 / 15 by decide).trans firstLower
  have atMostOne : Evaluation.scalarEval x logistic ≤ 1 :=
    firstUpper.trans (show (2 / 3 : Fraction.Rational) ≤ 1 by decide)
  exact ⟨firstLower, firstUpper, secondLower, (logistic_range _ nonnegative atMostOne).2⟩

end Purelib.Examples.Dynamics.Interval.LogisticThreeCycle
