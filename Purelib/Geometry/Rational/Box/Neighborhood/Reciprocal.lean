module

public import Purelib.Geometry.Rational.Box.Neighborhood
public import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Positive rational domains for the original reciprocal map

A strict nonzero target point determines a positive source box about its
actual reciprocal. Every source member has a fixed positive quadrance
floor and its reciprocal remains in the original target box.
-/

public section

namespace Purelib.Geometry.Rational.Box.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational

/-- A retained source region whose actual reciprocal readings enter the original target box. -/
abbrev ReciprocalRegion (target : Box) (point : Gaussian.Basic.Canonical) :=
  {region : Box // region.StrictContains point⁻¹ ∧ ∀ value, region.Contains value →
    Gaussian.Norm.Basic.normSq point⁻¹ / 4 ≤ Gaussian.Norm.Basic.normSq value ∧ target.StrictContains value⁻¹}

/-- The original unit-radius square places its displayed center strictly between its four sides. -/
private theorem unitSquare_center (point : Gaussian.Basic.Canonical) :
    (Square.Centered.Affine.centeredSquare point 1 (by decide)).StrictContains point := by
  have lower (coordinate : Fraction.Rational) : coordinate - 1 < coordinate := by
    calc
      coordinate - 1 < coordinate - 0 :=
        Order.Arithmetic.sub_lt_sub_left_direct (by decide) coordinate
      _ = coordinate := by ring1
  have upper (coordinate : Fraction.Rational) : coordinate < coordinate + 1 := by
    calc
      coordinate = coordinate + 0 := by ring1
      _ < coordinate + 1 := Order.Arithmetic.add_lt_add_left_direct (by decide) coordinate
  exact ⟨lower point.re, upper point.re, lower point.im, upper point.im⟩

/-- Construct a positive reciprocal preimage region from one original strict nonzero target point.

The original inner-box radius pays the target side gaps. A unit source
square supplies one rational upper bound; its reciprocal slope and a
quarter-center lower bound determine a second original inner box.
-/
def reciprocalRegion (target : Box) (point : Gaussian.Basic.Canonical)
    (strict : target.StrictContains point) (nonzero : point ≠ 0) : ReciprocalRegion target point := by
  let center := point⁻¹
  have centerNonzero : center ≠ 0 := Gaussian.Field.inv_ne_zero_direct nonzero
  have centerInverse : center⁻¹ = point := Gaussian.Basic.Canonical.inv_inv_nonzero point nonzero
  let ambient := Square.Centered.Affine.centeredSquare center 1 (by decide)
  have centerStrict : ambient.StrictContains center := unitSquare_center center
  let targetRadius := radius target point 1
  have targetPositive : 0 < targetRadius := radius_pos strict (by decide)
  let lower := Gaussian.Norm.Basic.normSq center / 4
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos centerNonzero) (by decide)
  let slope := Gaussian.Power.Bounds.inverseSlope ambient.normSqBound lower 1
  have slopeNonnegative : 0 ≤ slope :=
    Gaussian.Power.Bounds.inverseSlope_nonnegative ambient.normSqBound_nonneg lowerPositive 1
  have slopePositive : 0 < slope + 1 := slopeNonnegative.trans_lt (by
    calc
      slope = slope + 0 := by ring1
      _ < slope + 1 := Order.Arithmetic.add_lt_add_left_direct (by decide) slope)
  let budget := min lower (targetRadius ^ 2 / (slope + 1))
  have budgetPositive : 0 < budget := Fraction.Order.Basic.lt_min lowerPositive
    (Fraction.Order.Field.div_pos_direct
      (Order.Arithmetic.pow_pos_direct targetPositive 2) slopePositive)
  let region := innerBox ambient center centerStrict budget budgetPositive
  have centerInside : region.Contains center := (innerBox_strictContains_center centerStrict budgetPositive).contains
  have refines : region.Refines ambient :=
    Refinement.StrictInterior.refines (innerBox_strictInterior centerStrict budgetPositive)
  have distance {value : Gaussian.Basic.Canonical} (inside : region.Contains value) :
      Gaussian.Norm.Basic.normSq (value - center) ≤ budget :=
    (innerBox_distance_lt centerStrict budgetPositive inside).le
  have boundedBelow {value : Gaussian.Basic.Canonical} (inside : region.Contains value) :
      lower ≤ Gaussian.Norm.Basic.normSq value := by
    have small : 4 * Gaussian.Norm.Basic.normSq (value - center) ≤ Gaussian.Norm.Basic.normSq center := by
      calc
        _ ≤ 4 * lower := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          ((distance inside).trans (Fraction.Order.Basic.min_le_left _ _)) (by decide)
        _ = lower * 4 := Fraction.Field.mul_comm _ _
        _ = Gaussian.Norm.Basic.normSq center := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    exact Gaussian.Norm.Bounds.lower_of_tail value center small
  have paid : slope * budget ≤ targetRadius ^ 2 := by
    have coefficient : slope ≤ slope + 1 := by
      calc
        slope = slope + 0 := by ring1
        _ ≤ slope + 1 := Order.Arithmetic.add_le_add_direct
          (Fraction.Order.Basic.le_refl _) (by decide)
    calc
      slope * budget ≤ (slope + 1) * budget :=
        Order.Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient budgetPositive.le
      _ ≤ (slope + 1) * (targetRadius ^ 2 / (slope + 1)) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Fraction.Order.Basic.min_le_right _ _) slopePositive.le
      _ = (targetRadius ^ 2 / (slope + 1)) * (slope + 1) := Fraction.Field.mul_comm _ _
      _ = targetRadius ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ slopePositive.ne'
  refine ⟨region, innerBox_strictContains_center centerStrict budgetPositive, ?_⟩
  intro value inside
  refine ⟨boundedBelow inside, ?_⟩
  have inverses := Gaussian.Power.Bounds.normSq_inv_sub_inv_le ambient.normSqBound_nonneg lowerPositive 1
    (ambient.normSq_le_normSqBound (refines.contains inside))
    (ambient.normSq_le_normSqBound (refines.contains centerInside))
    (boundedBelow inside) (boundedBelow centerInside)
  rewrite [pow_one, pow_one, centerInverse] at inverses
  exact strictContains_of_distance_le strict (show (0 : Fraction.Rational) < 1 by decide)
    (inverses.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (distance inside) slopeNonnegative).trans paid))

namespace ReciprocalRegion

/-- The original reciprocal anchor lies strictly inside the same retained source region. -/
theorem center_inside {target : Box} {point : Gaussian.Basic.Canonical}
    (region : ReciprocalRegion target point) : region.val.StrictContains point⁻¹ := region.property.1

/-- Every actual region member keeps the original quarter-center quadrance floor. -/
theorem lower {target : Box} {point : Gaussian.Basic.Canonical} (region : ReciprocalRegion target point)
    {value : Gaussian.Basic.Canonical} (inside : region.val.Contains value) :
    Gaussian.Norm.Basic.normSq point⁻¹ / 4 ≤ Gaussian.Norm.Basic.normSq value :=
  (region.property.2 value inside).1

/-- The same actual source-region member maps strictly inside the original target box. -/
theorem inverse_inside {target : Box} {point : Gaussian.Basic.Canonical} (region : ReciprocalRegion target point)
    {value : Gaussian.Basic.Canonical} (inside : region.val.Contains value) : target.StrictContains value⁻¹ :=
  (region.property.2 value inside).2

end ReciprocalRegion

end Purelib.Geometry.Rational.Box.Neighborhood
