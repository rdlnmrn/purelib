module
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
public import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

public section

/-!
# Endpoint corrections for finite winding comparisons

The actual Gaussian source and target values determine two rational sign
jumps from their conjugate product. Their integer sum is the correction
used in synchronized polynomial-segment comparisons. Equal values retain
the same constant correction independently of their coordinates.
-/

namespace Purelib.Data.Gaussian.Sign.CauchyComparison

/-! ## Rouché comparison of two synchronized finite walks -/

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Compute the sum of two signed jumps from the retained Gaussian endpoint coordinates.

Form the real and imaginary coordinates of the conjugate-product comparison, then use those products and the retained
imaginary endpoint factor in the two original signJump calls. The integer result preserves their ordered signed sum. -/
@[expose] def vertexHomotopyCorrection2 (source target : Gaussian.Basic.Canonical) : Int
  :=
  let real := source.re * target.re + source.im * target.im
  let imaginary := source.re * target.im - source.im * target.re
  (Sign.Jump.signJump 1 (real * imaginary) : Int) +
    Sign.Jump.signJump 1 (imaginary * ((-source.im) * target.im))

/-- Comparing a Gaussian value with itself has the constant endpoint correction two.

The conjugate product has zero imaginary coordinate. Both retained sign
jumps therefore compare one with zero, independently of the value.
-/
theorem vertexHomotopyCorrection2_self (point : Gaussian.Basic.Canonical) :
    vertexHomotopyCorrection2 point point = 2 := by
  let real := point.re * point.re + point.im * point.im
  have imaginary : point.re * point.im - point.im * point.re = 0 := by ring1
  change (Sign.Jump.signJump 1 (real * (point.re * point.im - point.im * point.re)) : Int) +
    Sign.Jump.signJump 1 ((point.re * point.im - point.im * point.re) * ((-point.im) * point.im)) = 2
  rewrite [imaginary, Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
  decide

/-- Positive conjugate dot product and equal nonzero imaginary signs give endpoint correction two.

The conjugate product's imaginary coordinate may have either sign or
vanish. Its two retained jump factors then have opposite signs, or are
both zero, so the same ordered pair of jumps has constant total two.
-/
theorem vertexHomotopyCorrection2_eq_two_of_positive_dot (source target : Gaussian.Basic.Canonical)
    (positiveDot : 0 < source.re * target.re + source.im * target.im)
    (sameImaginarySign : 0 < source.im * target.im) :
    vertexHomotopyCorrection2 source target = 2 := by
  let real := source.re * target.re + source.im * target.im
  let imaginary := source.re * target.im - source.im * target.re
  let factor := (-source.im) * target.im
  have realPositive : 0 < real := positiveDot
  have factorNegative : factor < 0 :=
    (show factor = -(source.im * target.im) by ring1).trans_lt
      ((Order.Arithmetic.neg_lt_neg_direct sameImaginarySign).trans_eq
        (by ring1 : -(0 : Fraction.Rational) = 0))
  have onePositive : (0 : Fraction.Rational) < 1 := by decide
  change (Sign.Jump.signJump 1 (real * imaginary) : Int) +
    Sign.Jump.signJump 1 (imaginary * factor) = 2
  unfold Sign.Jump.signJump
  rcases lt_trichotomy imaginary 0 with negative | zero | positive
  · have firstNegative := Order.Arithmetic.mul_neg_of_pos_of_neg_direct realPositive negative
    have secondPositive := Order.Arithmetic.mul_pos_of_neg_of_neg_direct negative factorNegative
    rewrite [Sign.Basic.sign_of_pos onePositive, Sign.Basic.sign_of_neg firstNegative,
      Sign.Basic.sign_of_pos secondPositive]
    decide
  · rewrite [zero, Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct,
      Sign.Basic.sign_of_pos onePositive, Sign.Basic.sign_zero]
    decide
  · have firstPositive := Order.Arithmetic.mul_pos_direct realPositive positive
    have secondNegative := Order.Arithmetic.mul_neg_of_pos_of_neg_direct positive factorNegative
    rewrite [Sign.Basic.sign_of_pos onePositive, Sign.Basic.sign_of_pos firstPositive,
      Sign.Basic.sign_of_neg secondNegative]
    decide

/-- Displacement below both original target coordinate squares gives endpoint correction two.

The same quadrance bound forces positive real-coordinate and imaginary-
coordinate products. Their positive sum and the original imaginary product
supply the two scalar premises of the retained correction formula.
-/
theorem vertexHomotopyCorrection2_eq_two_of_normSq_sub_lt (source target : Gaussian.Basic.Canonical)
    (realClose : Gaussian.Norm.Basic.normSq (source - target) < target.re ^ 2)
    (imaginaryClose : Gaussian.Norm.Basic.normSq (source - target) < target.im ^ 2) :
    vertexHomotopyCorrection2 source target = 2 := by
  have products := Gaussian.Norm.Coordinates.products_pos_of_normSq_sub_lt source target realClose imaginaryClose
  have positiveDot : 0 < source.re * target.re + source.im * target.im :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_lt
      (Order.Arithmetic.add_lt_add_direct products.1 products.2)
  exact vertexHomotopyCorrection2_eq_two_of_positive_dot source target positiveDot products.2

/-- The common factor one plus i gives endpoint correction two for the same close Gaussian values.

The supplied squared displacement is at most one over thirty-two. The
same factor doubles that displacement's squared norm, while both actual
target coordinate squares equal one; the original coordinate-closeness
law then determines the retained correction.
-/
theorem vertexHomotopyCorrection2_common_eq_two (source target : Canonical)
    (residual : normSq (source - target) ≤ (1 / 32 : Fraction.Rational))
    (realSquare : (((⟨1, 1⟩ : Canonical) * target).re) ^ 2 = (1 : Fraction.Rational))
    (imaginarySquare : (((⟨1, 1⟩ : Canonical) * target).im) ^ 2 = (1 : Fraction.Rational)) :
    vertexHomotopyCorrection2 ((⟨1, 1⟩ : Canonical) * source) ((⟨1, 1⟩ : Canonical) * target) = 2 := by
  let factor : Canonical := ⟨1, 1⟩
  have difference : factor * source - factor * target = factor * (source - target) := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
  have factorNorm : normSq factor = (2 : Fraction.Rational) := by decide
  have multiplication := Gaussian.Norm.Basic.normSq_mul factor (source - target)
  rewrite [factorNorm] at multiplication
  have scaled : normSq (factor * source - factor * target) = 2 * normSq (source - target) :=
    (congrArg normSq difference).trans multiplication
  have doubled : (2 : Fraction.Rational) * (1 / 32) = 1 / 16 := by
    change (2 : Fraction.Rational) * (1 / ((32 : Nat) : Fraction.Rational)) =
      1 / ((16 : Nat) : Fraction.Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 32, Fraction.Cast.natCast_eq_fromInt 16]
    decide
  have threshold : (1 / 16 : Fraction.Rational) < 1 := by
    change 1 / ((16 : Nat) : Fraction.Rational) < (1 : Fraction.Rational)
    rewrite [Fraction.Cast.natCast_eq_fromInt 16]
    decide
  have paid : normSq (factor * source - factor * target) ≤ (1 / 16 : Fraction.Rational) :=
    scaled.trans_le ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct residual
      (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq doubled)
  have close : normSq (factor * source - factor * target) < (1 : Fraction.Rational) :=
    paid.trans_lt threshold
  exact vertexHomotopyCorrection2_eq_two_of_normSq_sub_lt (factor * source) (factor * target)
    (close.trans_eq realSquare.symm) (close.trans_eq imaginarySquare.symm)

end Purelib.Data.Gaussian.Sign.CauchyComparison
