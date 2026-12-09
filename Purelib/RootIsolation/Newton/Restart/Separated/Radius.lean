module

public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Common radii for separated Newton squares

One finite rational minimum pays the absolute coordinate cap, doubled
Taylor remainder and doubled-square uniqueness requests. The same scalar
construction serves individual power fibres and whole clear-segment budgets.
-/

public section

namespace Purelib.RootIsolation.Newton.Restart.Separated.Radius

open Purelib.Data.Rat

/-- Compute a Newton-square radius from positive derivative and Taylor quadrance bounds. -/
@[expose] def ofBounds (margin taylor : Fraction.Rational) : Fraction.Rational :=
  min (min (1 / 8) (margin / (72 * taylor))) ((margin / (8 * taylor)) / 64)

/-- Positive supplied derivative and Taylor bounds make the computed radius positive. -/
theorem positive {margin taylor : Fraction.Rational} (marginPositive : 0 < margin) (taylorPositive : 0 < taylor) :
    0 < ofBounds margin taylor :=
  Fraction.Order.Basic.lt_min
    (Fraction.Order.Basic.lt_min (by decide)
      (Fraction.Order.Field.div_pos_direct marginPositive
        (Order.Arithmetic.mul_pos_direct
          (Fraction.Cast.Order.natCast_pos_direct (n := 72) (by decide)) taylorPositive)))
    (Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Field.div_pos_direct marginPositive
        (Order.Arithmetic.mul_pos_direct (by decide) taylorPositive))
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)))

/-- The computed radius is at most one eighth. -/
theorem le_eighth (margin taylor : Fraction.Rational) : ofBounds margin taylor ≤ 1 / 8 :=
  (Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_left _ _)

/-- The computed radius pays the doubled Newton Taylor remainder. -/
theorem taylorSmall {margin taylor : Fraction.Rational} (marginPositive : 0 < margin) (taylorPositive : 0 < taylor) :
    2 * (36 * taylor * ofBounds margin taylor ^ 2) ≤ margin := by
  let radius := ofBounds margin taylor
  have radiusPositive : 0 < radius := positive marginPositive taylorPositive
  have radiusLeOne : radius ≤ 1 := (le_eighth _ _).trans (by decide)
  have squareLe : radius ^ 2 ≤ radius := by
    rewrite [pow_two]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusLeOne radiusPositive.le).trans_eq
      (Fraction.Field.one_mul _)
  have denominatorPositive : 0 < (72 : Fraction.Rational) * taylor :=
    Order.Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 72) (by decide)) taylorPositive
  have paid : radius * (72 * taylor) ≤ margin :=
    (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mp
      ((Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_right _ _))
  calc
    2 * (36 * taylor * radius ^ 2) = (72 * taylor) * radius ^ 2 := by ring1
    _ ≤ (72 * taylor) * radius :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe denominatorPositive.le
    _ = radius * (72 * taylor) := Fraction.Field.mul_comm _ _
    _ ≤ margin := paid

/-- Every doubled computed square has diagonal quadrance below the derivative uniqueness threshold. -/
theorem uniquenessSmall {margin taylor : Fraction.Rational}
    (marginPositive : 0 < margin) (taylorPositive : 0 < taylor) :
    32 * ofBounds margin taylor ^ 2 < margin / (8 * taylor) := by
  let radius := ofBounds margin taylor
  have radiusPositive : 0 < radius := positive marginPositive taylorPositive
  have radiusLeOne : radius ≤ 1 := (le_eighth _ _).trans (by decide)
  have squareLe : radius ^ 2 ≤ radius := by
    rewrite [pow_two]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusLeOne radiusPositive.le).trans_eq
      (Fraction.Field.one_mul _)
  have paid : radius * 64 ≤ margin / (8 * taylor) :=
    (Fraction.Order.Field.le_div_iff_pos
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mp (Fraction.Order.Basic.min_le_right _ _)
  have strict : 32 * radius < 64 * radius := Order.Arithmetic.mul_lt_mul_of_pos_right_direct
    (show (32 : Fraction.Rational) < 64 from
      Fraction.Cast.Order.natCast_lt_direct (m := 32) (n := 64) (by decide)) radiusPositive
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le).trans_lt
    (strict.trans_le ((Fraction.Field.mul_comm _ _).trans_le paid))

/-- A thirty-two-fold square pays uniqueness for a clipped margin and a Taylor bound at least one.

The same retained radius supplies this larger neighborhood. Its explicit
linear uniqueness cap and the clipped derivative margin bound the expanded
diagonal without another radius search.
-/
theorem expandedUniquenessSmall {margin taylor : Fraction.Rational}
    (marginPositive : 0 < margin) (marginClipped : margin ≤ 1 / 8) (taylorFloor : 1 ≤ taylor) :
    8 * (32 * ofBounds margin taylor) ^ 2 < margin / (8 * taylor) := by
  have taylorPositive : 0 < taylor := (show (0 : Fraction.Rational) < 1 by decide).trans_le taylorFloor
  let threshold := margin / (8 * taylor)
  have denominatorFloor : (1 : Fraction.Rational) ≤ 8 * taylor := by
    have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct taylorFloor
      (show (0 : Fraction.Rational) ≤ 8 by decide)
    rewrite [Fraction.Field.mul_one_direct] at bounded
    exact (show (1 : Fraction.Rational) ≤ 8 by decide).trans bounded
  have thresholdPositive : 0 < threshold := Fraction.Order.Field.div_pos_direct marginPositive
    ((show (0 : Fraction.Rational) < 1 by decide).trans_le denominatorFloor)
  have thresholdBound : threshold ≤ 1 / 4 :=
    ((Fraction.Order.Field.divide_le_self marginPositive.le denominatorFloor).trans marginClipped).trans (by decide)
  let scaled := 32 * ofBounds margin taylor
  have scaledPositive : 0 < scaled := Order.Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))
    (positive marginPositive taylorPositive)
  have paid : scaled ≤ threshold / 2 := by
    have radiusBound : ofBounds margin taylor ≤ threshold / 64 := Fraction.Order.Basic.min_le_right _ _
    have bounded : 32 * ofBounds margin taylor ≤ 32 * (threshold / 64) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radiusBound
        (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le
    have scalar : 32 * (threshold / 64) = threshold / 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      rw [← Fraction.Field.mul_assoc, Fraction.Field.mul_comm 32 threshold, Fraction.Field.mul_assoc]
      have exactCoefficient : (32 : Fraction.Rational) * 64⁻¹ = 2⁻¹ := by
        rw [show (32 : Fraction.Rational) = Fraction.Cast.fromInt 32 from Fraction.Cast.natCast_eq_fromInt 32,
          show (64 : Fraction.Rational) = Fraction.Cast.fromInt 64 from Fraction.Cast.natCast_eq_fromInt 64]
        decide
      rw [exactCoefficient]
    exact bounded.trans_eq scalar
  have scaledBound : scaled ≤ 1 / 8 := by
    have divided := Fraction.Order.Field.divide_mono thresholdBound (show (0 : Fraction.Rational) < 2 by decide)
    exact paid.trans (divided.trans_eq (by decide))
  have factor : 8 * scaled ≤ 1 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct scaledBound (by decide)).trans_eq (by decide)
  have diagonal : 8 * scaled ^ 2 ≤ scaled := by
    have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct factor scaledPositive.le
    calc
      8 * scaled ^ 2 = (8 * scaled) * scaled := by ring1
      _ ≤ 1 * scaled := bounded
      _ = scaled := Fraction.Field.one_mul _
  have halfSmall : threshold / 2 < threshold := by
    have small := Order.Arithmetic.mul_lt_mul_of_pos_right_direct
      (show (1 / 2 : Fraction.Rational) < 1 by decide) thresholdPositive
    exact (Fraction.Field.mul_comm _ _).trans_lt (small.trans_eq (Fraction.Field.one_mul _))
  exact diagonal.trans_lt (paid.trans_lt halfSmall)

/-- Twice the computed positive radius is strictly below the unit coordinate padding. -/
theorem twice_small {margin taylor : Fraction.Rational} : 2 * ofBounds margin taylor < 1 := by
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (le_eighth margin taylor)
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  exact paid.trans_lt (show (2 : Fraction.Rational) * (1 / 8) < 1 by decide)

end Purelib.RootIsolation.Newton.Restart.Separated.Radius
