module

public import Purelib.Geometry.Rational.Box.Neighborhood
public import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Projective.Chordal.Reciprocal
import Purelib.Geometry.Rational.Box.Square.Centered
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

/-- A rational source half-width for inversion relative to the original centre and requested target radius. -/
@[expose] def reciprocalHalfWidth (center : Gaussian.Basic.Canonical) (target : Fraction.Rational) :
    Fraction.Rational := target * Gaussian.Norm.Basic.normSq center / 3

/-- A nonzero centre gives a positive source half-width for every positive target radius. -/
theorem reciprocalHalfWidth_positive {center : Gaussian.Basic.Canonical} (nonzero : center ≠ 0)
    {target : Fraction.Rational} (positive : 0 < target) : 0 < reciprocalHalfWidth center target :=
  Fraction.Order.Field.div_pos_direct
    (Order.Arithmetic.mul_pos_direct positive (Gaussian.Norm.Basic.normSq_pos nonzero)) (by decide)

/-- Inversion carries a centred square into the requested reciprocal disk at every point retaining quarter
of the centre quadrance. The proof pays the two endpoint factors using the squared distance to a corner. -/
theorem inverse_distance_of_halfWidth {value center : Gaussian.Basic.Canonical} (nonzero : center ≠ 0)
    {radius target : Fraction.Rational} (positive : 0 ≤ radius)
    (width : radius ≤ reciprocalHalfWidth center target)
    (inside : (Square.Centered.BoxTransport.centeredBox center radius positive).Contains value)
    (lower : Gaussian.Norm.Basic.normSq center / 4 ≤ Gaussian.Norm.Basic.normSq value) :
    Gaussian.Norm.Basic.normSq (value⁻¹ - center⁻¹) ≤ target ^ 2 := by
  let n := Gaussian.Norm.Basic.normSq center
  apply Projective.Chordal.Reciprocal.affine_displacement_le nonzero
    (Fraction.Order.Field.div_pos_direct (Gaussian.Norm.Basic.normSq_pos nonzero) (by decide)) lower
  refine (Square.Centered.centeredSquare_normSq_sub_center_le center positive inside).trans ?_
  calc
    _ ≤ 2 * (target * n / 3) ^ 2 := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.pow_le_pow_direct positive width 2) (by decide)
    _ = (target * n) ^ 2 * (2 * (3 : Fraction.Rational)⁻¹ ^ 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
    _ ≤ (target * n) ^ 2 * (4 : Fraction.Rational)⁻¹ :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) (Order.Arithmetic.sq_nonneg_direct _)
    _ = target ^ 2 * ((n / 4) * n) := by rw [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- Construct a positive reciprocal preimage region from one original strict nonzero target point.

The source half-width preserves a quarter of the centre quadrance and transports the target side gaps
through chordal inversion.
-/
def reciprocalRegion (target : Box) (point : Gaussian.Basic.Canonical)
    (strict : target.StrictContains point) (nonzero : point ≠ 0) : ReciprocalRegion target point := by
  let center := point⁻¹
  have centerNonzero : center ≠ 0 := Gaussian.Field.inv_ne_zero_direct nonzero
  have centerInverse : center⁻¹ = point := Gaussian.Basic.Canonical.inv_inv_nonzero point nonzero
  let targetRadius := radius target point 1
  have targetPositive : 0 < targetRadius := radius_pos strict (by decide)
  let q := Gaussian.Norm.Basic.normSq center
  let floorWidth := min 1 (q / 8)
  have floorWidthPositive : 0 < floorWidth := Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct (Gaussian.Norm.Basic.normSq_pos centerNonzero) (by decide))
  let r := min floorWidth (reciprocalHalfWidth center targetRadius)
  have positive : 0 < r := Fraction.Order.Basic.lt_min floorWidthPositive (reciprocalHalfWidth_positive centerNonzero
    targetPositive)
  let region := Square.Centered.BoxTransport.centeredBox center r positive.le
  refine ⟨region, Square.Centered.centeredBox_strict_center center positive, fun value inside => ?_⟩
  have guarded : r ≤ floorWidth := Fraction.Order.Basic.min_le_left _ _
  have unit : r ≤ 1 := guarded.trans (Fraction.Order.Basic.min_le_left _ _)
  have radial : r * 8 ≤ q := (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 8)).mp
    (guarded.trans (Fraction.Order.Basic.min_le_right _ _))
  have small : 4 * Gaussian.Norm.Basic.normSq (value - center) ≤ q := by
    calc
      _ ≤ 4 * (2 * r ^ 2) := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Square.Centered.centeredSquare_normSq_sub_center_le center positive.le inside) (by decide)
      _ = r * (r * 8) := by ring1
      _ ≤ 1 * q := Order.Arithmetic.mul_le_mul_direct unit radial
        (Order.Arithmetic.mul_nonneg_direct positive.le (by decide)) (by decide)
      _ = q := _root_.one_mul _
  have floor := Gaussian.Norm.Bounds.lower_of_tail value center small
  have inverses := inverse_distance_of_halfWidth centerNonzero positive.le (Fraction.Order.Basic.min_le_right _ _)
    inside floor
  rw [centerInverse] at inverses
  exact ⟨floor, strictContains_of_distance_le strict (by decide : (0 : Fraction.Rational) < 1) inverses⟩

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
