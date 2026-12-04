module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Corner
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finding the same original crossing angle in two retained rational brackets -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- Common bounds for the actual derivatives of two original graph arcs.

The same ceiling controls the magnitudes of both original slopes. The
variation applies to both actual derivatives on the original horizontal
extent, before any root bracket is selected.
-/
public structure SlopeModulus (extent : Bounds) (first second : RationalFunction 2) where
  /-- A bound on both absolute original slopes. -/
  ceiling : Rational
  /-- A uniform variation coefficient for both original slopes. -/
  rate : Rational
  /-- Original slope magnitudes have a nonnegative ceiling. -/
  ceiling_nonnegative : 0 ≤ ceiling
  /-- The retained common variation coefficient is nonnegative. -/
  rate_nonnegative : 0 ≤ rate
  /-- The original first and second slopes at the same point are bounded. -/
  bounded : ∀ x, extent.Contains x →
    Fraction.abs (slope first x) ≤ ceiling ∧ Fraction.abs (slope second x) ≤ ceiling
  /-- Both retained original slope changes are paid by their horizontal separation. -/
  variation : ∀ x y, extent.Contains x → extent.Contains y →
    Fraction.abs (slope first x - slope first y) ≤ rate * Fraction.abs (x - y) ∧
      Fraction.abs (slope second x - slope second y) ≤ rate * Fraction.abs (x - y)

namespace SlopeModulus

variable {extent : Bounds} {first second : RationalFunction 2}

/-- A common bound on two values also pays their positively weighted interpolation. -/
private theorem blend_bounds {left right time limit : Rational} (low : 0 ≤ time) (high : time ≤ 1)
    (leftBound : Fraction.abs left ≤ limit) (rightBound : Fraction.abs right ≤ limit) :
    Fraction.abs ((1 - time) * left + time * right) ≤ limit := by
  have one := Arithmetic.sub_nonneg_direct high
  calc
    _ ≤ Fraction.abs ((1 - time) * left) + Fraction.abs (time * right) := abs_add_le_direct _ _
    _ = (1 - time) * Fraction.abs left + time * Fraction.abs right := by
      rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative one, abs_of_nonnegative low]
    _ ≤ (1 - time) * limit + time * limit := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct leftBound one)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct rightBound low)
    _ = _ := by ring1

/-- A common bound on two original data pays their difference by twice that bound. -/
private theorem difference_bound {left right limit : Rational}
    (leftBound : Fraction.abs left ≤ limit) (rightBound : Fraction.abs right ≤ limit) :
    Fraction.abs (left - right) ≤ 2 * limit := by
  rw [show left - right = left + -right by ring1]
  refine (abs_add_le_direct left (-right)).trans ?_
  rw [abs_neg_direct]
  exact (Arithmetic.add_le_add_direct leftBound rightBound).trans_eq (by ring1)

/-- A ray with fixed horizontal component one has squared norm at least one. -/
private theorem norm_floor (value : Rational) : 1 ≤ 1 + value ^ 2 :=
  (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))

/-- Taking the original inverse of a denominator at least one only decreases its absolute size. -/
private theorem inv_floor {value : Rational} (bound : 1 ≤ value) : 0 < value⁻¹ ∧ value⁻¹ ≤ 1 :=
  let positive : (0 : Rational) < 1 := by decide +kernel
  ⟨Field.inv_pos_direct (positive.trans_le bound),
    (Field.inv_le_inv_of_pos_direct positive bound).trans_eq (by decide +kernel)⟩

/-- The reciprocal is nonexpanding on original positive denominators bounded below by one. -/
private theorem inv_variation {left right : Rational} (leftFloor : 1 ≤ left) (rightFloor : 1 ≤ right) :
    Fraction.abs (left⁻¹ - right⁻¹) ≤ Fraction.abs (left - right) := by
  have one : (0 : Rational) < 1 := by decide +kernel
  have leftPositive := one.trans_le leftFloor
  have rightPositive := one.trans_le rightFloor
  have product : 1 ≤ left * right :=
    (by decide +kernel : (1 : Rational) = 1 * 1).trans_le
      (Arithmetic.mul_le_mul_direct leftFloor rightFloor one.le leftPositive.le)
  have inverse := inv_floor product
  have subtract : left⁻¹ - right⁻¹ = (right - left) * (left * right)⁻¹ := by
    have together := Fraction.Field.div_sub_div_direct 1 left 1 right leftPositive.ne' rightPositive.ne'
    rw [Fraction.Field.div_eq_mul_inv_direct 1 left, Fraction.Field.div_eq_mul_inv_direct 1 right,
      Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.one_mul, Fraction.Field.one_mul] at together
    exact together
  rw [subtract, abs_mul_direct, abs_of_nonnegative inverse.1.le, abs_sub_comm_direct right left]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct inverse.2 (Arithmetic.abs_nonneg_direct _)).trans_eq (by ring1)

/-- The actual original corner coefficients obey a uniform enclosure-width modulus.

The estimate retains the signed numerator and the norm of the actual ray
connector. Its reciprocal is controlled by the fixed horizontal component.
-/
public theorem coefficient_variation (modulus : SlopeModulus extent first second) {x y time : Rational}
    (xInside : extent.Contains x) (yInside : extent.Contains y) (low : 0 ≤ time) (high : time ≤ 1) :
    Fraction.abs (cornerCoefficient first second x time - cornerCoefficient first second y time) ≤
      (2 + 4 * modulus.ceiling ^ 2) * (modulus.rate * Fraction.abs (x - y)) := by
  let radius := modulus.rate * Fraction.abs (x - y)
  let ax := slope first x - slope second x
  let ay := slope first y - slope second y
  let bx := blendSlope first second x time
  let by' := blendSlope first second y time
  let dx := 1 + bx ^ 2
  let dy := 1 + by' ^ 2
  have xb := modulus.bounded x xInside
  have yb := modulus.bounded y yInside
  have close := modulus.variation x y xInside yInside
  have numerator : Fraction.abs (ax - ay) ≤ 2 * radius := by
    rw [show ax - ay =
      (slope first x - slope first y) - (slope second x - slope second y) by dsimp only [ax, ay]; ring1]
    exact difference_bound close.1 close.2
  have lastNumerator : Fraction.abs ay ≤ 2 * modulus.ceiling := difference_bound yb.1 yb.2
  have firstBlend : Fraction.abs bx ≤ modulus.ceiling := blend_bounds low high xb.2 xb.1
  have lastBlend : Fraction.abs by' ≤ modulus.ceiling := blend_bounds low high yb.2 yb.1
  have blendClose : Fraction.abs (bx - by') ≤ radius := by
    rw [show bx - by' = (1 - time) * (slope second x - slope second y) +
      time * (slope first x - slope first y) by dsimp only [bx, by', blendSlope]; ring1]
    exact blend_bounds low high close.2 close.1
  have blendSum : Fraction.abs (bx + by') ≤ 2 * modulus.ceiling := calc
    _ ≤ Fraction.abs bx + Fraction.abs by' := abs_add_le_direct _ _
    _ ≤ _ := (Arithmetic.add_le_add_direct firstBlend lastBlend).trans_eq (by ring1)
  have determinant : Fraction.abs (dx - dy) ≤ radius * (2 * modulus.ceiling) := by
    rw [show dx - dy = (bx - by') * (bx + by') by dsimp only [dx, dy]; ring1, abs_mul_direct]
    have radiusNonnegative : 0 ≤ radius :=
      Arithmetic.mul_nonneg_direct modulus.rate_nonnegative (Arithmetic.abs_nonneg_direct _)
    exact Arithmetic.mul_le_mul_direct blendClose blendSum (Arithmetic.abs_nonneg_direct _) radiusNonnegative
  have inverse := inv_floor (norm_floor bx)
  have inverseClose := (inv_variation (norm_floor bx) (norm_floor by')).trans determinant
  rw [cornerCoefficient_eq, cornerCoefficient_eq, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  change Fraction.abs (ax * dx⁻¹ - ay * dy⁻¹) ≤ _
  rw [show ax * dx⁻¹ - ay * dy⁻¹ = (ax - ay) * dx⁻¹ + ay * (dx⁻¹ - dy⁻¹) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative inverse.1.le]
  have radiusNonnegative : 0 ≤ radius :=
    Arithmetic.mul_nonneg_direct modulus.rate_nonnegative (Arithmetic.abs_nonneg_direct _)
  have numeratorPaid := Arithmetic.mul_le_mul_direct numerator inverse.2 inverse.1.le
    (Arithmetic.mul_nonneg_direct (by decide +kernel) radiusNonnegative)
  have inversePaid := Arithmetic.mul_le_mul_direct lastNumerator inverseClose (Arithmetic.abs_nonneg_direct _)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) modulus.ceiling_nonnegative)
  exact (Arithmetic.add_le_add_direct numeratorPaid inversePaid).trans_eq (by ring1)

end SlopeModulus

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
