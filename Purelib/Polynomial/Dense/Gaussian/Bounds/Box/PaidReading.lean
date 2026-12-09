module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A retained positive coefficient under spatial and model variation -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Fraction.Order

/-- The original paid triangle tolerance spends at most one sixteenth of its retained coefficient quadrance. -/
private theorem reading_margin (reading : Canonical) {epsilon lower : Fraction.Rational}
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (readingLower : lower ≤ normSq reading)
    (paid : epsilon * (2 * normSq reading + 3) < lower / 4) :
    epsilon ^ 2 / 2 ≤ normSq reading / 16 := by
  let magnitude := normSq reading
  have quadrance := Gaussian.Norm.Basic.normSq_nonneg reading
  have factor : 3 ≤ 2 * magnitude + 3 :=
    (show (3 : Fraction.Rational) = 0 + 3 by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (Arithmetic.mul_nonneg_direct (by decide) quadrance) _)
  have budget : epsilon * 3 ≤ magnitude / 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct factor epsilonPositive.le).trans
      (paid.le.trans (Field.divide_mono readingLower (by decide)))
  have scaled : epsilon * 12 ≤ magnitude := by
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct budget (by decide : (0 : Fraction.Rational) ≤ 4)
    exact (show epsilon * 12 = (epsilon * 3) * 4 by ring1).trans_le
      (multiplied.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)))
  have linear : epsilon ≤ magnitude / 12 := (Field.le_div_iff_pos (by decide)).mpr scaled
  have square : epsilon ^ 2 ≤ epsilon :=
    (show epsilon ^ 2 = epsilon * epsilon by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct epsilonUnit epsilonPositive.le).trans_eq
        (Fraction.Field.mul_one_direct _))
  have divideTwice : (magnitude / 12) / 2 = magnitude / 24 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    exact (Fraction.Field.mul_assoc _ _ _).trans
      (congrArg (fun ratio => magnitude * ratio) (by decide))
  have enlarged : (magnitude / 12) / 2 ≤ magnitude / 16 :=
    divideTwice.trans_le (Field.div_le_div_of_nonneg_left_direct quadrance (by decide) (by decide))
  exact (Field.divide_mono (square.trans linear) (by decide)).trans enlarged

/-- A fine coefficient inherits a quarter of the saved reading's quadrance after three paid differences.

The original center difference, the coarse spatial difference and the
same-sheet model difference have distinct quantitative certificates.
-/
public theorem normSq_of_paid_errors_le (reading first middle last : Canonical) {epsilon lower : Fraction.Rational}
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (readingLower : lower ≤ normSq reading)
    (paid : epsilon * (2 * normSq reading + 3) < lower / 4)
    (centerError : normSq (first - reading) ≤ epsilon ^ 2 / 2)
    (spatial : normSq (first - middle) ≤ normSq reading / 64)
    (modelError : normSq (middle - last) ≤ normSq reading / 64) :
    normSq reading / 4 ≤ normSq last := by
  let magnitude := normSq reading
  have centerRead : normSq (reading - first) ≤ magnitude / 16 :=
    ((congrArg normSq (show reading - first = -(first - reading) by ring1)).trans
      (Gaussian.Norm.Basic.normSq_neg _)).trans_le
      (centerError.trans (reading_margin reading epsilonPositive epsilonUnit readingLower paid))
  have after : normSq (first - last) ≤ 2 * (magnitude / 64 + magnitude / 64) :=
    (Gaussian.Norm.Bounds.normSq_sub_le_via first middle last).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct spatial modelError) (by decide))
  have scales : 2 * (magnitude / 16 + 2 * (magnitude / 64 + magnitude / 64)) = magnitude / 4 := by
    have divisor : (64 : Fraction.Rational) ≠ 0 :=
      (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (64 : Nat))).ne'
    have quarter : (magnitude / 4) * 64 = magnitude * 16 := by
      calc
        _ = ((magnitude / 4) * 4) * 16 := by ring1
        _ = _ := congrArg (fun value => value * 16) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    have sixteenth : (magnitude / 16) * 64 = magnitude * 4 := by
      calc
        _ = ((magnitude / 16) * 16) * 4 := by ring1
        _ = _ := congrArg (fun value => value * 4) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    have sixtyFourth := Fraction.Field.div_mul_cancel_of_ne magnitude 64 divisor
    apply Fraction.Field.mul_right_cancel_of_ne divisor
    calc
      _ = 2 * ((magnitude / 16) * 64 + 2 * ((magnitude / 64) * 64 + (magnitude / 64) * 64)) := by ring1
      _ = magnitude * 16 := by rw [sixteenth, sixtyFourth]; ring1
      _ = _ := quarter.symm
  have close : normSq (reading - last) ≤ magnitude / 4 :=
    (Gaussian.Norm.Bounds.normSq_sub_le_via reading first last).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct centerRead after)
        (by decide)).trans_eq scales)
  exact Gaussian.Norm.Bounds.quarter_normSq_le_of_close reading last close

/-- An actual fine affine coefficient preserves one quarter of the original paid reading's quadrance.

The first evaluation is the saved coarse mixed polynomial at its paid
center. Its exact box Lipschitz bound pays the spatial movement to the
fine point. A separate comparison of the two full mixed polynomials at
that same fine point pays the remaining model change.
-/
public theorem normSq_of_paid_reading_le (coarse fine : CoefficientPolynomial) {box : Box}
    (center point reading : Canonical) {epsilon lower : Fraction.Rational}
    (centerInside : box.Contains center) (pointInside : box.Contains point)
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (readingLower : lower ≤ normSq reading)
    (paid : epsilon * (2 * normSq reading + 3) < lower / 4)
    (centerError : normSq (coarse.eval center - reading) ≤ epsilon ^ 2 / 2)
    (spaceError : denseLipschitzBound coarse box * normSq (center - point) ≤ normSq reading / 64)
    (modelError : normSq (coarse.eval point - fine.eval point) ≤ normSq reading / 64) :
    normSq reading / 4 ≤ normSq (fine.eval point) := by
  exact normSq_of_paid_errors_le reading (coarse.eval center) (coarse.eval point) (fine.eval point)
    epsilonPositive epsilonUnit readingLower paid centerError
    ((normSq_eval_sub_eval_le_denseLipschitzBound coarse centerInside pointInside).trans spaceError) modelError

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box
