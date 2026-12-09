module

public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Fourth-order squared remainder payments on shrinking directed chords -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)

/-- A linear chord rate turns a relative width cutoff into the strict angular Taylor payment.

The squared remainder uses the fourth power of the physical chord length.
The exact signed margin grows linearly with the original source width;
the displayed cutoff only compares the second power of that width with
the fixed growth rates.
-/
public theorem strictRemainder_paid_of_relativeChord {chord : Canonical}
    {width rate coefficient angular : Rational}
    (widthPositive : 0 < width) (coefficientNonnegative : 0 ≤ coefficient)
    (length : coordinateLength chord ≤ rate * width)
    (cutoff : coefficient * rate ^ 4 * width ^ 2 / 4 < angular ^ 2) :
    coefficient * normSq chord ^ 2 / 4 < (angular * width) ^ 2 := by
  have quadrance := (normSq_le_coordinateLength_sq chord).trans
    (pow_le_pow_direct (coordinateLength_nonnegative chord) length 2)
  have fourth : normSq chord ^ 2 ≤ rate ^ 4 * width ^ 4 :=
    (pow_le_pow_direct (normSq_nonneg chord) quadrance 2).trans_eq (by ring1)
  have positive : 0 < width ^ 2 := pow_pos_direct widthPositive 2
  calc
    _ = coefficient * normSq chord ^ 2 * (4 : Rational)⁻¹ :=
      Rat.Fraction.Field.div_eq_mul_inv_direct _ _
    _ ≤ coefficient * (rate ^ 4 * width ^ 4) * (4 : Rational)⁻¹ :=
      mul_le_mul_of_nonneg_right_direct
        (mul_le_mul_of_nonneg_left_direct fourth coefficientNonnegative) (by decide)
    _ = (coefficient * rate ^ 4 * width ^ 2 / 4) * width ^ 2 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ < angular ^ 2 * width ^ 2 := mul_lt_mul_of_pos_right_direct cutoff positive
    _ = (angular * width) ^ 2 := by ring1

end Purelib.Integration.Energy.AffineTriangle
