module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
public import Purelib.Geometry.Polygons.SignedArea.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # Oriented area of the original triangle contraction

The four corners retain the original scale and chord-time endpoints. Their
shoelace area remains valid when a parameter interval or the center collapses.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Polygons.SignedArea

/-- The original contraction maps the four ordered corners of a parameter rectangle. -/
@[expose] def rectangleVertices (index : Quadrant) (a b c d : Rational) : List (Point Rational) :=
  [parameterize index a c, parameterize index b c,
    parameterize index b d, parameterize index a d]

/-- The doubled signed area of the actual image is its exact integrated Jacobian.

The ordered vertices include degenerate intervals and the collapsed center.
No injectivity or nonzero-area hypothesis is needed for this finite identity.
-/
theorem rectangle_double_signed_area (index : Quadrant) (a b c d : Rational) :
    Basic.polygonDoubleSignedArea (rectangleVertices index a b c d) = (a + b) * (b - a) * (d - c) := by
  change Basic.polygonDoubleSignedArea [parameterize index a c, parameterize index b c,
    parameterize index b d, parameterize index a d] = _
  simp only [-eq_self, -iff_self, parameterize_readback, Triangle.parameterize_readback]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Basic.polygonDoubleSignedArea,
      Basic.polygonDoubleSignedAreaAux, Determinant.positionDeterminant] <;> ring1

/-- The signed area is the exact mean-scale Jacobian times the original rectangle content. -/
theorem rectangle_signed_area (index : Quadrant) (a b c d : Rational) :
    Basic.polygonSignedArea (rectangleVertices index a b c d) = ((a + b) * (b - a) * (d - c)) / 2 := by
  change Basic.polygonDoubleSignedArea (rectangleVertices index a b c d) / 2 = _
  rw [rectangle_double_signed_area]

/-- The exact area discrepancy retains the original scale tag and rectangle endpoints.

The tag need not be the midpoint. This identity separates the geometric area
from the saved Jacobian weight at that actual tag, including degenerate leaves.
-/
theorem rectangle_area_tag_discrepancy (index : Quadrant) (a b c d tag : Rational) :
    Basic.polygonSignedArea (rectangleVertices index a b c d) - tag * (b - a) * (d - c) =
      ((a + b - 2 * tag) * (b - a) * (d - c)) / 2 := by
  rw [rectangle_signed_area, Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  have twoInv : (2 : Rational) * 2⁻¹ = 1 := by decide
  calc
    _ = (a + b) * (b - a) * (d - c) * 2⁻¹ -
        (tag * (b - a) * (d - c)) * (2 * 2⁻¹) := by rw [twoInv]; ring1
    _ = _ := by ring1

/-- The original polygon-to-tag discrepancy is bounded by the scale width and content.

The ordered scale endpoints contain the actual tag. The squared inequality
also covers either collapsed side, without division by an interval width.
-/
theorem rectangle_area_tag_discrepancy_sq_le (index : Quadrant) (a b c d tag : Rational)
    (lower : a ≤ tag) (upper : tag ≤ b) :
    4 * (Basic.polygonSignedArea (rectangleVertices index a b c d) -
      tag * (b - a) * (d - c)) ^ 2 ≤ (b - a) ^ 2 * ((b - a) * (d - c)) ^ 2 := by
  have gap : (a + b - 2 * tag) ^ 2 ≤ (b - a) ^ 2 := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ 4 * ((tag - a) * (b - tag)) :=
        Order.Arithmetic.mul_nonneg_direct (by decide)
          (Order.Arithmetic.mul_nonneg_direct (Order.Arithmetic.sub_nonneg_direct lower)
            (Order.Arithmetic.sub_nonneg_direct upper))
      _ = (b - a) ^ 2 - (a + b - 2 * tag) ^ 2 := by ring1
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct gap
    (Order.Arithmetic.sq_nonneg_direct ((b - a) * (d - c)))
  have twice : 2 * (Basic.polygonSignedArea (rectangleVertices index a b c d) -
      tag * (b - a) * (d - c)) = (a + b - 2 * tag) * ((b - a) * (d - c)) := by
    rw [rectangle_area_tag_discrepancy]
    have cancel := Field.div_mul_cancel_of_ne
      ((a + b - 2 * tag) * (b - a) * (d - c)) 2 (by decide)
    calc
      _ = (((a + b - 2 * tag) * (b - a) * (d - c)) / 2) * 2 := by ring1
      _ = _ := by rw [cancel]; ring1
  calc
    _ = (2 * (Basic.polygonSignedArea (rectangleVertices index a b c d) -
      tag * (b - a) * (d - c))) ^ 2 := by ring1
    _ = ((a + b - 2 * tag) * ((b - a) * (d - c))) ^ 2 := by rw [twice]
    _ = (a + b - 2 * tag) ^ 2 * ((b - a) * (d - c)) ^ 2 := by ring1
    _ ≤ _ := paid

/-- The ordered rectangle's signed area discrepancy is bounded on both sides.

The bound uses the original scale width and content, and remains valid for
collapsed sides and either endpoint as the scale tag.
-/
theorem rectangle_area_tag_discrepancy_bounds (index : Quadrant) (a b c d tag : Rational)
    (lower : a ≤ tag) (upper : tag ≤ b) (timeOrder : c ≤ d) :
    -((b - a) * ((b - a) * (d - c))) ≤
        Basic.polygonSignedArea (rectangleVertices index a b c d) - tag * (b - a) * (d - c) ∧
      Basic.polygonSignedArea (rectangleVertices index a b c d) - tag * (b - a) * (d - c) ≤
        (b - a) * ((b - a) * (d - c)) := by
  let error := Basic.polygonSignedArea (rectangleVertices index a b c d) - tag * (b - a) * (d - c)
  have width := Order.Arithmetic.sub_nonneg_direct (lower.trans upper)
  have height := Order.Arithmetic.sub_nonneg_direct timeOrder
  have radiusNonnegative : 0 ≤ (b - a) * ((b - a) * (d - c)) :=
    Order.Arithmetic.mul_nonneg_direct width (Order.Arithmetic.mul_nonneg_direct width height)
  have small : error ^ 2 ≤ 4 * error ^ 2 := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ 3 * error ^ 2 := Order.Arithmetic.mul_nonneg_direct (by decide)
        (Order.Arithmetic.sq_nonneg_direct error)
      _ = 4 * error ^ 2 - error ^ 2 := by ring1
  have square : error ^ 2 ≤ ((b - a) * ((b - a) * (d - c))) ^ 2 := by
    calc
      _ ≤ 4 * error ^ 2 := small
      _ ≤ (b - a) ^ 2 * ((b - a) * (d - c)) ^ 2 :=
        rectangle_area_tag_discrepancy_sq_le index a b c d tag lower upper
      _ = _ := by ring1
  exact Purelib.Data.Rat.Bounds.Square.signed_bounds_of_sq_le_sq radiusNonnegative square

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
