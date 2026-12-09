module

public import Purelib.Geometry.Rational.Box.Neighborhood
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A positive prefix of a directed affine segment in a retained box -/

namespace Purelib.Geometry.Rational.Box.Neighborhood

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational.Affine (line line_zero normSq_line_sub)

/-- Select a positive original affine clock up to which the directed line stays strictly in the same box.

The center is the actual first point. Its original coordinate gap and
the given direction quadrance determine a single bounded clock, including
for constant segments. Every earlier nonnegative clock retains this box.
-/
public def selectLinePrefix (box : Box) (first direction : Canonical) (strict : box.StrictContains first) :
    {last : Rational // 0 < last ∧ last ≤ 1 ∧
      ∀ time, 0 ≤ time → time ≤ last → box.StrictContains (line first direction time)} := by
  let radius := radius box first 1
  have radiusPositive : 0 < radius := radius_pos strict (by decide)
  let width := normSq direction
  have widthNonnegative := normSq_nonneg direction
  let scale := width + 1
  have scalePositive : 0 < scale := add_pos_of_nonneg_of_pos_direct widthNonnegative (by decide)
  have toScale : width ≤ scale := (show width = width + 0 by ring1).trans_le
    (add_le_add_direct (Basic.le_refl _) (by decide))
  let last := min 1 (radius ^ 2 / scale)
  have positive : 0 < last := Basic.lt_min (by decide)
    (Field.div_pos_direct (pow_pos_direct radiusPositive 2) scalePositive)
  have unit : last ≤ 1 := Basic.min_le_left _ _
  have square : last ^ 2 ≤ last :=
    (pow_two last).trans_le ((mul_le_mul_of_nonneg_left_direct unit positive.le).trans_eq
      (Fraction.Field.mul_one_direct _))
  have cost : width * last ^ 2 ≤ radius ^ 2 := by
    calc
      _ ≤ width * last := mul_le_mul_of_nonneg_left_direct square widthNonnegative
      _ ≤ scale * last := mul_le_mul_of_nonneg_right_direct toScale positive.le
      _ ≤ scale * (radius ^ 2 / scale) :=
        mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) scalePositive.le
      _ = (radius ^ 2 / scale) * scale := Fraction.Field.mul_comm _ _
      _ = radius ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne'
  refine ⟨last, positive, unit, ?_⟩
  intro time timeNonnegative timeLe
  have exactDistance : normSq (line first direction time - first) = width * time ^ 2 :=
    (congrArg (fun startPoint => normSq (line first direction time - startPoint))
      (line_zero first direction)).symm.trans ((normSq_line_sub first direction time 0).trans
        (congrArg (fun value : Rational => width * value ^ 2) (show time - 0 = time by ring1)))
  exact strictContains_of_distance_le strict (show (0 : Rational) < 1 by decide)
    (exactDistance.trans_le ((mul_le_mul_of_nonneg_left_direct
      (pow_le_pow_direct timeNonnegative timeLe 2) widthNonnegative).trans cost))

end Purelib.Geometry.Rational.Box.Neighborhood
