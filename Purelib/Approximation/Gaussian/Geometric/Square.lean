module

public import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction

/-!
# One retained geometric tail in overlapping square and reciprocal domains

A finite movement request selects one original sample and tail. A single
quadrance comparison then certifies either a square bound on every tail
sample or a positive lower quadrance bound for every same tail sample.
The two alternatives overlap; no limiting side or triangle is selected.
-/

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Geometric

/-- The closed near-reading weights have the retained square margin. -/
private theorem near_coefficient :
    (3 : Fraction.Rational) * (256 : Fraction.Rational)⁻¹ + (3 / 2) * (5 / 8) = 243 / 256 := by
  conv_lhs =>
    simp only [show (3 : Fraction.Rational) = Fraction.Cast.fromInt 3 from Fraction.Cast.natCast_eq_fromInt 3,
      show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256,
      show (2 : Fraction.Rational) = Fraction.Cast.fromInt 2 from Fraction.Cast.natCast_eq_fromInt 2,
      show (5 : Fraction.Rational) = Fraction.Cast.fromInt 5 from Fraction.Cast.natCast_eq_fromInt 5,
      show (8 : Fraction.Rational) = Fraction.Cast.fromInt 8 from Fraction.Cast.natCast_eq_fromInt 8]
  conv_rhs =>
    rw [show (243 : Fraction.Rational) = Fraction.Cast.fromInt 243 from Fraction.Cast.natCast_eq_fromInt 243,
      show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256]
  decide

/-- The closed far-reading subtraction has the retained positive square margin. -/
private theorem far_coefficient :
    (79 / 256 : Fraction.Rational) = (5 / 8) * (2 : Fraction.Rational)⁻¹ - (256 : Fraction.Rational)⁻¹ := by
  conv_lhs =>
    rw [show (79 : Fraction.Rational) = Fraction.Cast.fromInt 79 from Fraction.Cast.natCast_eq_fromInt 79,
      show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256]
  conv_rhs =>
    rw [show (5 : Fraction.Rational) = Fraction.Cast.fromInt 5 from Fraction.Cast.natCast_eq_fromInt 5,
      show (8 : Fraction.Rational) = Fraction.Cast.fromInt 8 from Fraction.Cast.natCast_eq_fromInt 8,
      show (2 : Fraction.Rational) = Fraction.Cast.fromInt 2 from Fraction.Cast.natCast_eq_fromInt 2,
      show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256]
  decide

/-- A small sample displacement and a near reading give a strict numerical square margin. -/
private theorem near_norm (square : Fraction.Rational) (reading value : Canonical)
    (movement : Gaussian.Norm.Basic.normSq (value - reading) ≤ square / 256)
    (near : Gaussian.Norm.Basic.normSq reading ≤ (5 / 8) * square) :
    Gaussian.Norm.Basic.normSq value ≤ (243 / 256) * square := by
  have restore : (value - reading) + reading = value := by
    apply Gaussian.Basic.ext
    · change (value.re - reading.re) + reading.re = value.re
      ring1
    · change (value.im - reading.im) + reading.im = value.im
      ring1
  have bounded := Gaussian.Norm.Bounds.normSq_add_le_three_one_and_half (value - reading) reading
  have paid := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct movement
      (by decide : (0 : Fraction.Rational) ≤ 3))
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct near
      (by decide : (0 : Fraction.Rational) ≤ 3 / 2))
  have factor : 3 * (square / 256) + (3 / 2) * ((5 / 8) * square) =
      ((3 : Fraction.Rational) * (256 : Fraction.Rational)⁻¹ + (3 / 2) * (5 / 8)) * square := by
    rw [Fraction.Field.div_eq_mul_inv_direct square 256]
    ring1
  exact ((congrArg Gaussian.Norm.Basic.normSq restore).symm.trans_le (bounded.trans paid)).trans_eq
    (factor.trans (congrArg (fun coefficient : Fraction.Rational => coefficient * square) near_coefficient))

/-- The same displacement and a far reading give a uniform positive tail quadrance margin. -/
private theorem far_norm (square : Fraction.Rational) (reading value : Canonical)
    (movement : Gaussian.Norm.Basic.normSq (value - reading) ≤ square / 256)
    (far : (5 / 8) * square ≤ Gaussian.Norm.Basic.normSq reading) :
    (79 / 256) * square ≤ Gaussian.Norm.Basic.normSq value := by
  have restore : value - (value - reading) = reading := by
    apply Gaussian.Basic.ext
    · change value.re - (value.re - reading.re) = reading.re
      ring1
    · change value.im - (value.im - reading.im) = reading.im
      ring1
  have bounded := Gaussian.Norm.Bounds.normSq_sub_le_two value (value - reading)
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct
      (Fraction.Order.Basic.le_refl (Gaussian.Norm.Basic.normSq value)) movement)
    (by decide : (0 : Fraction.Rational) ≤ 2)
  have doubled : (5 / 8) * square ≤ 2 * (Gaussian.Norm.Basic.normSq value + square / 256) :=
    far.trans ((congrArg Gaussian.Norm.Basic.normSq restore).symm.trans_le (bounded.trans paid))
  have half : ((5 / 8) * square) / 2 ≤ Gaussian.Norm.Basic.normSq value + square / 256 :=
    (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mpr
      (doubled.trans_eq (Fraction.mul_comm 2 _))
  have subtracted : ((5 / 8) * square) / 2 - square / 256 ≤ Gaussian.Norm.Basic.normSq value :=
    Order.Arithmetic.sub_le_iff_le_add_direct.mpr half
  have factor : ((5 / 8) * square) / 2 - square / 256 =
      ((5 / 8) * (2 : Fraction.Rational)⁻¹ - (256 : Fraction.Rational)⁻¹) * square := by
    rw [Fraction.Field.div_eq_mul_inv_direct ((5 / 8) * square) 2,
      Fraction.Field.div_eq_mul_inv_direct square 256]
    ring1
  exact ((congrArg (fun coefficient : Fraction.Rational => coefficient * square) far_coefficient).trans
    factor.symm).trans_le subtracted

/-- Select one actual tail in overlapping square-bounded or reciprocal-bounded domains.

The original finite search pays movement below radius squared divided by
256 after the supplied minimum. The retained sample is inspected once at
that same floor. Both alternatives certify every sample of the stored
original tail, with margins 243/256 and 79/256 of the same radius square.
-/
public def squareCover (input : GeometricApproximation) (radius : Fraction.Rational)
    (positive : 0 < radius) (minimum : Nat := 0) :
    (floor : {value : Nat // minimum ≤ value ∧ quarterRadius input.errorScale value < radius ^ 2 / 256}) ×
    (_reading : {value : Canonical // value = input.sample floor.val}) ×
    (tail : {value : GeometricApproximation // value = input.tail floor.val}) ×
      PSum (∀ index, Gaussian.Norm.Basic.normSq (tail.val.sample index) ≤ (243 / 256) * radius ^ 2)
        (∀ index, (79 / 256) * radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (tail.val.sample index)) := by
  let floor := Search.firstQuarterBelow input.errorScale minimum (radius ^ 2 / 256)
  let reading := input.sample floor
  let tail := input.tail floor
  have targetPositive : 0 < radius ^ 2 / 256 := Fraction.Order.Field.div_pos_direct
    (Order.Arithmetic.pow_pos_direct positive 2)
    (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
  have paid : quarterRadius input.errorScale floor < radius ^ 2 / 256 :=
    Search.firstQuarterBelow_accurate input.errorScale input.errorScale_nonneg minimum _ targetPositive
  have movement (index : Nat) :
      Gaussian.Norm.Basic.normSq (tail.sample index - reading) ≤ radius ^ 2 / 256 :=
    (input.later_close (Data.Nat.Order.le_max_left floor index)).trans paid.le
  let cachedFloor : {value : Nat // minimum ≤ value ∧
      quarterRadius input.errorScale value < radius ^ 2 / 256} :=
    ⟨floor, Search.firstQuarterBelow_ge input.errorScale minimum _, paid⟩
  if near : Gaussian.Norm.Basic.normSq reading ≤ (5 / 8) * radius ^ 2 then
    exact ⟨cachedFloor, ⟨reading, rfl⟩, ⟨tail, rfl⟩,
      PSum.inl (fun index => near_norm (radius ^ 2) reading (tail.sample index) (movement index) near)⟩
  else
    have far : (5 / 8) * radius ^ 2 ≤ Gaussian.Norm.Basic.normSq reading :=
      (Order.Arithmetic.lt_of_not_ge_direct near).le
    exact ⟨cachedFloor, ⟨reading, rfl⟩, ⟨tail, rfl⟩,
      PSum.inr (fun index => far_norm (radius ^ 2) reading (tail.sample index) (movement index) far)⟩

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
