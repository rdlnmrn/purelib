module

public import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Gap
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Tactic.Ring

/-! # Quotient ranges on the original strict half-plane cells -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane.PivotCertificate

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct)
open Purelib.Polynomial
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Rational.Substitution.Affine (subst subst_eval)

variable {pivot : CoordinatePolynomial} {interval : Interval.Bounds}

/-- The retained translated numerator range bounds its original quotient with the certified pivot.

Translation preserves the same original interval and table evaluations. A
strict gap in the translated pivot range pays division by the absolute
pivot. When the enclosure still contains zero, the original pivot
certificate pays the squared ratio instead.
-/
public def quotientRadius (certificate : PivotCertificate pivot interval) (numerator : CoordinatePolynomial) :
    {radius : Rational // 0 < radius ∧ ∀ time, interval.Contains time →
      -radius ≤ numerator.eval time / pivot.eval time ∧ numerator.eval time / pivot.eval time ≤ radius} := by
  let shifted : Interval.Bounds :=
    ⟨0, interval.upper - interval.lower, Arithmetic.sub_nonneg_direct interval.valid⟩
  let translated (polynomial : CoordinatePolynomial) := subst polynomial interval.lower 1
  let range (polynomial : CoordinatePolynomial) := Dense.Rational.Enclosure.Basic.evaluate (translated polynomial)
    shifted
  let numeratorRange := range numerator
  let pivotRange := range pivot
  let gap := Interval.Gap.gap pivotRange
  have contains (polynomial : CoordinatePolynomial) (time : Rational) (inside : interval.Contains time) :
      (range polynomial).Contains (polynomial.eval time) := by
    let t := time - interval.lower
    have shiftedInside : shifted.Contains t :=
      ⟨Arithmetic.sub_nonneg_direct inside.1, Arithmetic.sub_le_sub_right_direct inside.2 _⟩
    have original : (translated polynomial).eval t = polynomial.eval time :=
      (subst_eval _ _ _ _).trans (congrArg polynomial.eval (by dsimp only [t]; ring1))
    exact original ▸ Dense.Rational.Enclosure.Basic.evaluate_contains _ _ shiftedInside
  if positive : 0 < gap then
    let upper := max (-numeratorRange.lower) numeratorRange.upper
    let radius := max 1 (upper / gap)
    have upperNonnegative : 0 ≤ upper := by
      have sample := contains numerator interval.lower ⟨Basic.le_refl _, interval.valid⟩
      exact (Arithmetic.abs_nonneg_direct _).trans (Basic.max_le (sample.2.trans (Basic.le_max_right _ _))
        ((Arithmetic.neg_le_neg_direct sample.1).trans (Basic.le_max_left _ _)))
    refine ⟨radius, (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _), ?_⟩
    intro time inside
    let source := numerator.eval time
    let divisor := pivot.eval time
    have sourceInside := contains numerator time inside
    have sourceBound : Fraction.abs source ≤ upper :=
      Basic.max_le (sourceInside.2.trans (Basic.le_max_right _ _))
        ((Arithmetic.neg_le_neg_direct sourceInside.1).trans (Basic.le_max_left _ _))
    have gap_le : gap ≤ Fraction.abs divisor :=
      Interval.Gap.gap_le_abs pivotRange (contains pivot time inside)
    have cancelled : Fraction.abs (source / divisor) * Fraction.abs divisor = Fraction.abs source := by
      rw [← abs_mul_direct, Fraction.Field.div_mul_cancel_of_ne _ _ (certificate.eval_ne_zero inside)]
    have scaled : Fraction.abs (source / divisor) * Fraction.abs divisor ≤ (upper / gap) * Fraction.abs divisor := by
      rw [cancelled]
      exact sourceBound.trans ((Fraction.Field.div_mul_cancel_of_ne upper gap positive.ne').symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct gap_le (Field.div_nonneg_direct upperNonnegative positive.le)))
    have bound : Fraction.abs (source / divisor) ≤ radius :=
      (Arithmetic.le_of_mul_le_mul_right_direct scaled (positive.trans_le gap_le)).trans (Basic.le_max_right _ _)
    have reversed := Arithmetic.neg_le_neg_direct ((Basic.le_max_right (source / divisor) _).trans bound)
    rw [neg_neg] at reversed
    exact ⟨reversed, (Basic.le_max_left (source / divisor) _).trans bound⟩
  else
    let budget := numeratorRange.squareBound / certificate.squaredFloor
    let radius := budget + 1
    have nonnegative : 0 ≤ budget :=
      Field.div_nonneg_direct numeratorRange.squareBound_nonneg certificate.squaredFloor_pos.le
    have positiveRadius : 0 < radius :=
      (by decide : (0 : Rational) < 1).trans_le
        ((Arithmetic.add_le_add_direct nonnegative (Basic.le_refl (1 : Rational))).trans_eq (by rfl))
    refine ⟨radius, positiveRadius, ?_⟩
    intro time inside
    have numeratorBound := numeratorRange.sq_le_squareBound (contains numerator time inside)
    have squared := certificate.ratio_sq_le inside numeratorBound
    have larger : budget ≤ radius ^ 2 := by
      apply Arithmetic.le_of_sub_nonneg_direct
      have terms := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct budget)
        (Arithmetic.add_le_add_direct nonnegative (by decide : (0 : Rational) ≤ 1))
      exact (show (0 : Rational) = 0 + (0 + 0) by ring1).trans_le (terms.trans_eq (by dsimp [radius]; ring1))
    have bounded : (numerator.eval time / pivot.eval time) ^ 2 ≤ radius ^ 2 := squared.trans larger
    exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct positiveRadius.le bounded,
      Arithmetic.le_of_sq_le_sq_direct positiveRadius.le bounded⟩

end Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane.PivotCertificate
