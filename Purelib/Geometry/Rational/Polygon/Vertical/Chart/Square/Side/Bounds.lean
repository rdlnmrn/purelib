module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Curve
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Uniform exact rational magnitudes for the original projective side clock -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}
variable {surface : triangles.Surface} {side : SquareSide triangles}

/-- The projective side speed factor is separated from zero with rational endpoints. -/
theorem clockFactor_bounds (side : SquareSide triangles) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    (1 / 9 : Rational) ≤ side.clockFactor time ∧ side.clockFactor time ≤ 9 := by
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let q := (1 - time) * a + time * b
  have first : 1 ≤ a ∧ a ≤ 3 := BarycentricSquare.map_denominator_bounds _ side.nativeStart_mem
  have last : 1 ≤ b ∧ b ≤ 3 := BarycentricSquare.map_denominator_bounds _ side.nativeFinish_mem
  have qBounds : 1 ≤ q ∧ q ≤ 3 := by
    change 1 ≤ (1 - time) * a + time * b ∧ (1 - time) * a + time * b ≤ 3
    rw [← BarycentricSquare.normalizer_affine _ _ time]
    exact BarycentricSquare.map_denominator_bounds _ (side.nativePoint_mem time low high)
  have qPositive : 0 < q := side.normalizer_positive time low high
  have qSquare := Arithmetic.mul_pos_direct qPositive qPositive
  have qLow : 1 ≤ q * q := (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_direct qBounds.1 qBounds.1 (by decide +kernel) qPositive.le)
  have qHigh : q * q ≤ 9 :=
    (Arithmetic.mul_le_mul_direct qBounds.2 qBounds.2 qPositive.le (by decide +kernel)).trans_eq (by decide +kernel)
  have topLow : 1 ≤ a * b := (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_direct first.1 last.1 (by decide +kernel) ((by decide +kernel : (0 : Rational) ≤ 1).trans
      first.1))
  have topHigh : a * b ≤ 9 :=
    (Arithmetic.mul_le_mul_direct first.2 last.2 ((by decide +kernel : (0 : Rational) ≤ 1).trans last.1)
      (by decide +kernel)).trans_eq (by decide +kernel)
  change (1 / 9 : Rational) ≤ a * b / (q * q) ∧ a * b / (q * q) ≤ 9
  have lower := (Arithmetic.mul_le_mul_of_nonneg_left_direct qHigh
    (by decide +kernel : (0 : Rational) ≤ 1 / 9)).trans_eq (by decide +kernel : (1 / 9 : Rational) * 9 = 1)
  have upper := (show (9 : Rational) = 9 * 1 by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct qLow (by decide +kernel))
  exact ⟨(Field.le_div_iff_pos qSquare).mpr (lower.trans topLow),
    (Field.div_le_iff_pos qSquare).mpr (topHigh.trans upper)⟩

/-- The exact radial derivative multiplier of the original projective relative speed has magnitude at most twelve. -/
private theorem radialMagnitude (side : SquareSide triangles) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    let a := BarycentricSquare.normalizer side.nativeStart
    let b := BarycentricSquare.normalizer side.nativeFinish
    let q := (1 - time) * a + time * b
    Fraction.abs (-(2 * (b - a)) / q) ≤ 12 := by
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let q := (1 - time) * a + time * b
  have qLow : 1 ≤ q := by
    change 1 ≤ (1 - time) * a + time * b
    rw [← BarycentricSquare.normalizer_affine _ _ time]
    exact (BarycentricSquare.map_denominator_bounds _ (side.nativePoint_mem time low high)).1
  have qPositive : 0 < q := side.normalizer_positive time low high
  have inverse : q⁻¹ ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct (by decide +kernel) qLow).trans_eq (by decide +kernel)
  have first : 1 ≤ a ∧ a ≤ 3 := BarycentricSquare.map_denominator_bounds _ side.nativeStart_mem
  have last : 1 ≤ b ∧ b ≤ 3 := BarycentricSquare.map_denominator_bounds _ side.nativeFinish_mem
  have bound : Fraction.abs (b - a) ≤ 6 := by
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct]
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_neg_direct, abs_of_nonnegative ((by decide +kernel : (0 : Rational) ≤ 1).trans first.1),
      abs_of_nonnegative ((by decide +kernel : (0 : Rational) ≤ 1).trans last.1)]
    exact (Arithmetic.add_le_add_direct last.2 first.2).trans_eq (by decide +kernel)
  change Fraction.abs (-(2 * (b - a)) / q) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_neg_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct qPositive).le,
    show Fraction.abs (2 : Rational) = 2 by decide +kernel]
  have numerator := Arithmetic.mul_le_mul_of_nonneg_left_direct bound (by decide +kernel : (0 : Rational) ≤ 2)
  exact (Arithmetic.mul_le_mul_direct numerator inverse (Field.inv_pos_direct qPositive).le
    (by decide +kernel)).trans_eq (by decide +kernel)

/-- The original fixed affine ray gives a strictly positive lower bound for the squared physical speed. -/
@[expose] def tangentFloor (surface : triangles.Surface) (side : SquareSide triangles) : Rational :=
  let ray := side.direction surface
  (1 / 81 : Rational) * (ray.x ^ 2 + ray.y ^ 2)

/-- The displayed physical speed floor is strictly positive because the same original ray is nonzero. -/
theorem tangentFloor_positive (surface : triangles.Surface) (side : SquareSide triangles) :
    0 < side.tangentFloor surface := by
  let direction := side.direction surface
  have original := side.direction_nonzero surface
  have normPositive : 0 < direction.x ^ 2 + direction.y ^ 2 := by
    by_cases first : direction.x = 0
    · have second : direction.y ≠ 0 := fun zero => original (Point.ext first zero)
      exact Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct _)
        (Arithmetic.exact_rational_sq_pos second)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.exact_rational_sq_pos first)
        (Arithmetic.sq_nonneg_direct _)
  exact Arithmetic.mul_pos_direct (by decide +kernel) normPositive

namespace Jets

/-- The exact original projective velocity and acceleration have uniform coordinate magnitudes.

Both bounds are computed from the original physical affine direction.
The derivative multiplier is radial and uses the same original unit
clock, including its two endpoints.
-/
theorem derivativeMagnitude (jets : side.Jets surface) (time : Rational)
    (low : 0 ≤ time) (high : time ≤ 1) :
    let direction := side.direction surface
    let bound := max (Fraction.abs direction.x) (Fraction.abs direction.y)
    let velocity := Chain.point (jets.first.tangent time)
    let acceleration := Chain.point (jets.second.tangent time)
    Fraction.abs velocity.x ≤ 9 * bound ∧ Fraction.abs velocity.y ≤ 9 * bound ∧
      Fraction.abs acceleration.x ≤ 108 * bound ∧ Fraction.abs acceleration.y ≤ 108 * bound := by
  let direction := side.direction surface
  let bound := max (Fraction.abs direction.x) (Fraction.abs direction.y)
  let a := BarycentricSquare.normalizer side.nativeStart
  let b := BarycentricSquare.normalizer side.nativeFinish
  let q := (1 - time) * a + time * b
  let f := side.clockFactor time
  let g := -(2 * (b - a)) / q
  have phase : Fraction.abs f ≤ 9 := by
    rw [abs_of_nonnegative (side.clockFactor_positive time low high).le]
    exact (side.clockFactor_bounds time low high).2
  have radial := side.radialMagnitude time low high
  have acceleration : Fraction.abs (g * f) ≤ 108 := by
    rw [abs_mul_direct]
    exact (Arithmetic.mul_le_mul_direct radial phase (Arithmetic.abs_nonneg_direct _) (by decide +kernel)).trans_eq
      (by decide +kernel)
  have pay {coefficient ceiling value : Rational} (small : Fraction.abs coefficient ≤ ceiling)
      (nonnegative : 0 ≤ ceiling) (bounded : Fraction.abs value ≤ bound) :
      Fraction.abs (coefficient * value) ≤ ceiling * bound := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct small bounded (Arithmetic.abs_nonneg_direct _) nonnegative
  dsimp only
  rw [jets.tangent_direction time low high, jets.acceleration_direction time low high]
  exact ⟨pay phase (by decide +kernel) (Basic.le_max_left _ _),
    pay phase (by decide +kernel) (Basic.le_max_right _ _),
    pay acceleration (by decide +kernel) (Basic.le_max_left _ _),
    pay acceleration (by decide +kernel) (Basic.le_max_right _ _)⟩

/-- The same actual retained velocity satisfies the positive squared physical speed floor. -/
theorem tangentFloor_le (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let velocity := Chain.point (jets.first.tangent time)
    side.tangentFloor surface ≤ velocity.x ^ 2 + velocity.y ^ 2 := by
  let direction := side.direction surface
  let factor := side.clockFactor time
  have normNonnegative : 0 ≤ direction.x ^ 2 + direction.y ^ 2 :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have lower : (1 / 81 : Rational) ≤ factor ^ 2 :=
    (show (1 / 81 : Rational) = (1 / 9 : Rational) ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) (side.clockFactor_bounds time low high).1 2)
  dsimp only
  rw [jets.tangent_direction time low high]
  apply (Arithmetic.mul_le_mul_of_nonneg_right_direct lower normNonnegative).trans_eq
  dsimp only [scale]
  ring1

end Jets

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

end
