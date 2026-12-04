module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Projective.Homography.Parameter

/-!
# Actual reversal of the original rational quarter circle

The rational parameter map swaps the two coordinates of the same original
unit-base circle point. It preserves the closed unit parameter interval and
reverses its endpoints, with the original nonzero denominator retained.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The actual rational parameter reversal of a counterclockwise primary-circle quarter arc. -/
@[expose] def reverseQuarter (parameter : Rational) : Rational := (1 - parameter) / (1 + parameter)

/-- The original quarter-reversal denominator is positive throughout the closed unit interval. -/
theorem reverseQuarter_denominator (parameter : Rational) (lower : 0 ≤ parameter) : 0 < 1 + parameter := by
  have added := Arithmetic.add_lt_add_right_direct (show (0 : Rational) < 1 by decide) parameter
  have zero : (0 : Rational) + parameter = parameter := by ring1
  rewrite [zero] at added
  exact lower.trans_lt added

/-- Multiplication by the same original nonzero denominator recovers the actual reversal numerator. -/
theorem reverseQuarter_product (parameter : Rational) (domain : 1 + parameter ≠ 0) :
    reverseQuarter parameter * (1 + parameter) = 1 - parameter :=
  Fraction.Field.div_mul_cancel_of_ne _ _ domain

/-- The actual rational quarter reversal preserves the original closed unit parameter interval. -/
theorem reverseQuarter_bounds (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    0 ≤ reverseQuarter parameter ∧ reverseQuarter parameter ≤ 1 := by
  have positive := reverseQuarter_denominator parameter lower
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct upper) positive.le
  · apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
    have negative := Arithmetic.neg_le_neg_direct lower
    have zero : -(0 : Rational) = 0 := by ring1
    rewrite [zero] at negative
    have added := Arithmetic.add_le_add_right_direct (negative.trans lower) 1
    calc
      1 - parameter = -parameter + 1 := by ring1
      _ ≤ parameter + 1 := added
      _ = (1 : Rational) * (1 + parameter) := by ring1

/-- The same actual rational quarter reversal exchanges its original endpoint parameters. -/
theorem reverseQuarter_endpoints : reverseQuarter 0 = 1 ∧ reverseQuarter 1 = 0 := by decide

/-- The difference of two actual quarter-reversal readings has its original positive-denominator factorization. -/
theorem reverseQuarter_difference (first second : Rational) (firstLower : 0 ≤ first) (secondLower : 0 ≤ second) :
    reverseQuarter first - reverseQuarter second =
      2 * (second - first) / ((1 + first) * (1 + second)) := by
  have firstPositive := reverseQuarter_denominator first firstLower
  have secondPositive := reverseQuarter_denominator second secondLower
  have common := Arithmetic.mul_pos_direct firstPositive secondPositive
  apply Fraction.Field.mul_right_cancel_of_ne common.ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ common.ne']
  calc
    (reverseQuarter first - reverseQuarter second) * ((1 + first) * (1 + second)) =
        (reverseQuarter first * (1 + first)) * (1 + second) -
          (reverseQuarter second * (1 + second)) * (1 + first) := by ring1
    _ = (1 - first) * (1 + second) - (1 - second) * (1 + first) := by
      rewrite [reverseQuarter_product first firstPositive.ne', reverseQuarter_product second secondPositive.ne']
      rfl
    _ = 2 * (second - first) := by ring1

/-- The actual original rational quarter reversal strictly decreases as the original parameter increases. -/
theorem reverseQuarter_decreasing (first second : Rational) (firstLower : 0 ≤ first) (secondLower : 0 ≤ second)
    (less : first < second) : reverseQuarter second < reverseQuarter first := by
  apply Arithmetic.lt_of_sub_pos_direct
  rewrite [reverseQuarter_difference first second firstLower secondLower]
  exact Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (by decide) (Arithmetic.sub_pos_direct less))
    (Arithmetic.mul_pos_direct (reverseQuarter_denominator first firstLower)
      (reverseQuarter_denominator second secondLower))

/-- Reversing twice restores the same original quarter parameter on its admitted closed interval. -/
theorem reverseQuarter_involutive (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    reverseQuarter (reverseQuarter parameter) = parameter := by
  let reversed := reverseQuarter parameter
  have originalPositive := reverseQuarter_denominator parameter lower
  have bounds := reverseQuarter_bounds parameter lower upper
  have reversedPositive := reverseQuarter_denominator reversed bounds.1
  have product := reverseQuarter_product parameter originalPositive.ne'
  have numerator : 1 - reversed = parameter * (1 + reversed) := by
    apply Fraction.Field.mul_right_cancel_of_ne originalPositive.ne'
    calc
      (1 - reversed) * (1 + parameter) = (1 + parameter) - reversed * (1 + parameter) := by ring1
      _ = (1 + parameter) - (1 - parameter) := by rewrite [product]; rfl
      _ = parameter * 2 := by ring1
      _ = parameter * ((1 + parameter) + (1 - parameter)) := by ring1
      _ = parameter * ((1 + parameter) + reversed * (1 + parameter)) := by rewrite [product]; rfl
      _ = (parameter * (1 + reversed)) * (1 + parameter) := by ring1
  apply Fraction.Field.mul_right_cancel_of_ne reversedPositive.ne'
  exact (reverseQuarter_product reversed reversedPositive.ne').trans numerator

/-- The original unit-base quarter circle reads the swapped actual coordinates at the rational reversed parameter.

Both readings consume the same original circle coefficients. Clearing only
their actual nonzero scalar denominators derives the swap from the retained
numerator-coordinate products, rather than assuming a circle symmetry.
-/
theorem circle_one_reverseQuarter (parameter : Rational) (lower : 0 ≤ parameter) :
    (circle 1).point (reverseQuarter parameter) =
      (⟨((circle 1).point parameter).im, ((circle 1).point parameter).re⟩ : Canonical) := by
  let reversed := reverseQuarter parameter
  let scale := 1 + parameter
  let original := (circle 1).point parameter
  let target := (circle 1).point reversed
  have positive := reverseQuarter_denominator parameter lower
  have product : reversed * scale = 1 - parameter := reverseQuarter_product parameter positive.ne'
  have squared : reversed ^ 2 * scale ^ 2 = (1 - parameter) ^ 2 := by
    calc
      reversed ^ 2 * scale ^ 2 = (reversed * scale) ^ 2 := by ring1
      _ = (1 - parameter) ^ 2 := congrArg (fun value : Rational => value ^ 2) product
  have denominator : (reversed ^ 2 + 1) * scale ^ 2 = 2 * (parameter ^ 2 + 1) := by
    calc
      (reversed ^ 2 + 1) * scale ^ 2 = reversed ^ 2 * scale ^ 2 + scale ^ 2 := by ring1
      _ = (1 - parameter) ^ 2 + scale ^ 2 := by rewrite [squared]; rfl
      _ = 2 * (parameter ^ 2 + 1) := by dsimp only [scale]; ring1
  have originalDenominator : 0 < parameter ^ 2 + 1 := by
    have added := Arithmetic.add_lt_add_left_direct (show (0 : Rational) < 1 by decide) (parameter ^ 2)
    have zero : parameter ^ 2 + 0 = parameter ^ 2 := by ring1
    rewrite [zero] at added
    exact (Arithmetic.sq_nonneg_direct parameter).trans_lt added
  have commonNonzero : 2 * (parameter ^ 2 + 1) ≠ 0 :=
    (Arithmetic.mul_pos_direct (by decide) originalDenominator).ne'
  have first := circle_one_coordinate_products parameter
  have second := circle_one_coordinate_products reversed
  apply Purelib.Data.Gaussian.Basic.ext
  · apply Fraction.Field.mul_right_cancel_of_ne commonNonzero
    calc
      target.re * (2 * (parameter ^ 2 + 1)) = (target.re * (reversed ^ 2 + 1)) * scale ^ 2 := by
        rewrite [← denominator]; ring1
      _ = (1 - reversed ^ 2) * scale ^ 2 := by rewrite [second.1]; rfl
      _ = scale ^ 2 - reversed ^ 2 * scale ^ 2 := by ring1
      _ = scale ^ 2 - (1 - parameter) ^ 2 := by rewrite [squared]; rfl
      _ = 2 * (2 * parameter) := by dsimp only [scale]; ring1
      _ = 2 * (original.im * (parameter ^ 2 + 1)) := by rewrite [first.2]; rfl
      _ = original.im * (2 * (parameter ^ 2 + 1)) := by ring1
  · apply Fraction.Field.mul_right_cancel_of_ne commonNonzero
    calc
      target.im * (2 * (parameter ^ 2 + 1)) = (target.im * (reversed ^ 2 + 1)) * scale ^ 2 := by
        rewrite [← denominator]; ring1
      _ = (2 * reversed) * scale ^ 2 := by rewrite [second.2]; rfl
      _ = 2 * (reversed * scale) * scale := by ring1
      _ = 2 * (1 - parameter) * scale := by rewrite [product]; rfl
      _ = 2 * (1 - parameter ^ 2) := by dsimp only [scale]; ring1
      _ = 2 * (original.re * (parameter ^ 2 + 1)) := by rewrite [first.1]; rfl
      _ = original.re * (2 * (parameter ^ 2 + 1)) := by ring1

section ReversePayments

open Purelib.Geometry.Projective

/-- The same original reflected quarter parameter has its literal fractional-linear value and signed jet. -/
private theorem reverseQuarter_homography (time : Rational) :
    Homography.Parameter.value ⟨-1, 1, 1, 1⟩ time = reverseQuarter time ∧
      Homography.Parameter.derivative ⟨-1, 1, 1, 1⟩ time = -2 / (1 + time) ^ 2 := by
  have numerator : (-1 : Rational) * time + 1 = 1 - time := by ring1
  have denominator : (1 : Rational) * time + 1 = 1 + time := by ring1
  constructor
  · change ((-1 : Rational) * time + 1) / (1 * time + 1) = (1 - time) / (1 + time)
    rewrite [numerator, denominator]
    rfl
  · change ((-1 : Rational) * 1 - 1 * 1) / (1 * time + 1) ^ 2 = _
    rewrite [denominator, show (-1 : Rational) * 1 - 1 * 1 = -2 by ring1]
    rfl

/-- The actual original quarter denominator has the unit floor on its whole closed source interval. -/
private theorem reverseQuarter_denominator_floor (time : Rational) (lower : 0 ≤ time) :
    1 ≤ Homography.Parameter.denominator ⟨-1, 1, 1, 1⟩ time := by
  have bound := Fraction.Order.Arithmetic.add_le_add_direct lower (Fraction.Order.Basic.le_refl 1)
  change 0 + 1 ≤ time + 1 at bound
  change 1 ≤ 1 * time + 1
  exact (show (1 : Rational) = 0 + 1 by ring1).trans_le
    (bound.trans_eq (by ring1))

/-- The retained nonlinear signed derivative has its genuine square bound on the original whole unit domain. -/
theorem reverseQuarter_tangent_bound (time : Rational) (lower : 0 ≤ time) (_upper : time ≤ 1) :
    (-2 / (1 + time) ^ 2) ^ 2 ≤ (4 : Rational) := by
  have estimate := Homography.Parameter.derivative_square_le ⟨-1, 1, 1, 1⟩ time 1 (by decide)
    (reverseQuarter_denominator_floor time lower)
  rewrite [(reverseQuarter_homography time).2] at estimate
  change (-2 / (1 + time) ^ 2) ^ 2 ≤ ((-1 : Rational) * 1 - 1 * 1) ^ 2 / 1 ^ 4 at estimate
  exact estimate.trans_eq (by decide)

/-- The same original fractional-linear map pays its actual finite displacement without an affine replacement. -/
theorem reverseQuarter_displacement_bound (first last : Rational) (firstLower : 0 ≤ first) (_firstUpper : first ≤ 1)
    (lastLower : 0 ≤ last) (_lastUpper : last ≤ 1) :
    (reverseQuarter first - reverseQuarter last) ^ 2 ≤ 4 * (first - last) ^ 2 := by
  have estimate := Homography.Parameter.displacement_square_le ⟨-1, 1, 1, 1⟩ first last 1 (by decide)
    (reverseQuarter_denominator_floor first firstLower) (reverseQuarter_denominator_floor last lastLower)
  rewrite [(reverseQuarter_homography first).1, (reverseQuarter_homography last).1] at estimate
  have factor : ((-1 : Rational) * 1 - 1 * 1) ^ 2 / 1 ^ 4 = 4 := by decide
  change _ ≤ (((-1 : Rational) * 1 - 1 * 1) ^ 2 / 1 ^ 4) * _ at estimate
  rewrite [factor] at estimate
  exact estimate

/-- The same original nonlinear jet pays its true second-order remainder on the closed source domain. -/
theorem reverseQuarter_remainder_bound (first last : Rational) (firstLower : 0 ≤ first) (_firstUpper : first ≤ 1)
    (lastLower : 0 ≤ last) (_lastUpper : last ≤ 1) :
    (reverseQuarter first - reverseQuarter last -
      (-2 / (1 + last) ^ 2) * (first - last)) ^ 2 ≤ 4 * (first - last) ^ 4 := by
  have estimate := Homography.Parameter.remainder_square_le ⟨-1, 1, 1, 1⟩ first last 1 (by decide)
    (reverseQuarter_denominator_floor first firstLower) (reverseQuarter_denominator_floor last lastLower)
  rewrite [(reverseQuarter_homography first).1, (reverseQuarter_homography last).1,
    (reverseQuarter_homography last).2] at estimate
  have factor : (((-1 : Rational) * 1 - 1 * 1) * 1) ^ 2 / 1 ^ 6 = 4 := by decide
  change _ ≤ ((((-1 : Rational) * 1 - 1 * 1) * 1) ^ 2 / 1 ^ 6) * _ at estimate
  rewrite [factor] at estimate
  exact estimate

/-- The two original positive reversal denominators retain their exact constant product. -/
private theorem reverseQuarter_denominator_product (time : Rational) (lower : 0 ≤ time) :
    (1 + reverseQuarter time) * (1 + time) = 2 := by
  have original := reverseQuarter_product time (reverseQuarter_denominator time lower).ne'
  calc
    _ = (1 + time) + reverseQuarter time * (1 + time) := by ring1
    _ = (1 + time) + (1 - time) := congrArg (fun value : Rational => (1 + time) + value) original
    _ = _ := by ring1

/-- The signed first jets of the reversed quarter compose to unit speed.

Both original parameters lie in the closed unit interval. Their positive
reversal denominators have constant product two, so the two signed tangent
factors cancel without choosing a new parameterization.
-/
theorem reverseQuarter_tangent_involutive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (-2 / (1 + reverseQuarter time) ^ 2) * (-2 / (1 + time) ^ 2) = 1 := by
  have first := reverseQuarter_denominator time lower
  have last := reverseQuarter_denominator (reverseQuarter time) (reverseQuarter_bounds time lower upper).1
  have product := reverseQuarter_denominator_product time lower
  have square : (1 + reverseQuarter time) ^ 2 * (1 + time) ^ 2 = 4 := by
    calc
      _ = ((1 + reverseQuarter time) * (1 + time)) ^ 2 := by ring1
      _ = _ := by rewrite [product]; decide
  apply Fraction.Field.mul_right_cancel_of_ne
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct last 2) (Arithmetic.pow_pos_direct first 2)).ne'
  calc
    _ = ((-2 / (1 + reverseQuarter time) ^ 2) * (1 + reverseQuarter time) ^ 2) *
        ((-2 / (1 + time) ^ 2) * (1 + time) ^ 2) := by ring1
    _ = 4 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct last 2).ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct first 2).ne']
      decide
    _ = _ := by rewrite [square]; decide

/-- The reversed quarter's first and second jets have zero composed acceleration.

On the closed unit interval both reversal denominators remain positive.
Their exact product identity clears the second-order chain expression,
retaining the original signed tangent and acceleration factors.
-/
theorem reverseQuarter_acceleration_involutive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (4 / (1 + reverseQuarter time) ^ 3) * (-2 / (1 + time) ^ 2) ^ 2 +
      (-2 / (1 + reverseQuarter time) ^ 2) * (4 / (1 + time) ^ 3) = 0 := by
  let a := 1 + time
  let b := 1 + reverseQuarter time
  have aPositive : 0 < a := reverseQuarter_denominator time lower
  have bPositive : 0 < b :=
    reverseQuarter_denominator (reverseQuarter time) (reverseQuarter_bounds time lower upper).1
  have product : b * a = 2 := reverseQuarter_denominator_product time lower
  have aPower := Arithmetic.pow_pos_direct aPositive 4
  have bPower := Arithmetic.pow_pos_direct bPositive 3
  change (4 / b ^ 3) * (-2 / a ^ 2) ^ 2 + (-2 / b ^ 2) * (4 / a ^ 3) = 0
  apply Fraction.Field.mul_right_cancel_of_ne (Arithmetic.mul_pos_direct bPower aPower).ne'
  have firstClear : (4 / b ^ 3) * (-2 / a ^ 2) ^ 2 * (b ^ 3 * a ^ 4) = 16 := by
    calc
      _ = ((4 / b ^ 3) * b ^ 3) * (((-2 / a ^ 2) * a ^ 2) ^ 2) := by ring1
      _ = _ := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ bPower.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct aPositive 2).ne']
        decide
  have lastClear : (-2 / b ^ 2) * (4 / a ^ 3) * (b ^ 3 * a ^ 4) = -8 * (b * a) := by
    calc
      _ = ((-2 / b ^ 2) * b ^ 2) * ((4 / a ^ 3) * a ^ 3) * (b * a) := by ring1
      _ = _ := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct bPositive 2).ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct aPositive 3).ne']
        ring1
  calc
    _ = (4 / b ^ 3) * (-2 / a ^ 2) ^ 2 * (b ^ 3 * a ^ 4) +
        (-2 / b ^ 2) * (4 / a ^ 3) * (b ^ 3 * a ^ 4) := by ring1
    _ = 16 + -8 * (b * a) := congrArg₂ (fun first last : Rational => first + last) firstClear lastClear
    _ = _ := by rewrite [product]; ring1


end ReversePayments

end Purelib.RationalFunctions.Curve.Canonical.Circle
