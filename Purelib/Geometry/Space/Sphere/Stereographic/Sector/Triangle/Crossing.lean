module

public import Purelib.Geometry.Plane.Quadrant
public import Purelib.Geometry.Triangles.Crossing
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original axis-triangle horizontal crossings -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles

/-- The three original axis-triangle side determinants read inverse-rotated coordinates.

The cyclic sides retain the actual origin and consecutive quadrant axes. The
middle determinant is the signed distance in barycentric coordinates from the
original chord's supporting line.
-/
theorem axis_sides (quarter : Quadrant) (point : Point Rational) :
    Crossing.side point ⟨0, 0⟩ (Quadrant.axis quarter) = (Quadrant.unrotate quarter point).y ∧
    Crossing.side point (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) =
      1 - ((Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y) ∧
    Crossing.side point (Quadrant.axis (Quadrant.next quarter)) ⟨0, 0⟩ =
      (Quadrant.unrotate quarter point).x := by
  have cases : ∀ q : Quadrant, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rw [Quadrant.next_axis]
  rcases cases quarter with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three] <;>
    dsimp only [Crossing.side, Determinant.positionDeterminant, Vector.displacement] <;>
    constructor <;> first | ring1 | (constructor <;> ring1)

/-- Away from the original axes and chord, the actual axis triangle has its signed crossing.

Strictly positive inverse-rotated coordinates select the open quadrant. The
separate chord exclusion is essential: boundary crossings follow the original
lower-inclusive, upper-exclusive horizontal-ray convention.
-/
theorem axis_triangle_crossing (quarter : Quadrant) (point : Point Rational)
    (xPositive : 0 < (Quadrant.unrotate quarter point).x)
    (yPositive : 0 < (Quadrant.unrotate quarter point).y)
    (offChord : (Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y ≠ 1) :
    Crossing.triangle point ⟨0, 0⟩ (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) =
      if (Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y < 1 then 1 else 0 := by
  obtain ⟨firstSide, secondSide, thirdSide⟩ := axis_sides quarter point
  by_cases inside : (Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y < 1
  · rw [ite_eq_left inside]
    apply Crossing.triangle_of_positive_sides
    · rw [firstSide]; exact yPositive
    · rw [secondSide]; exact Arithmetic.sub_pos_direct inside
    · rw [thirdSide]; exact xPositive
  · rw [ite_eq_right inside]
    by_contra nonzero
    have middleNonzero : 1 - ((Quadrant.unrotate quarter point).x +
        (Quadrant.unrotate quarter point).y) ≠ 0 := by
      intro zero
      apply offChord
      calc
        _ = 1 - (1 - ((Quadrant.unrotate quarter point).x +
            (Quadrant.unrotate quarter point).y)) := by ring1
        _ = 1 := by rw [zero]; ring1
    have sides := Crossing.strict_sides_of_crossing point ⟨0, 0⟩
      (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) nonzero
      (firstSide.symm ▸ yPositive.ne') (secondSide.symm ▸ middleNonzero) (thirdSide.symm ▸ xPositive.ne')
    rcases sides with positive | negative
    · apply inside
      apply Arithmetic.lt_of_sub_pos_direct
      rw [← secondSide]
      exact positive.2.1
    · rw [firstSide] at negative
      exact yPositive.2 negative.1.le

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
