module
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Line.Incidence
import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Triangles.Quadrea.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Tactic.Ring

open Purelib

open Purelib.Geometry

open Purelib.Geometry.Plane.Point

open Purelib.Geometry.Triangles

/-!
# Divine Proportions, Chapter 9: finite oriented areas

An oriented polygon is represented by a finite `List` of points.  The
denominator-free primitive is twice its signed area; the book's signed area is
obtained by dividing that finite sum by two.  This keeps the cancellation and
characteristic assumptions visible while the core shoelace and
Bretschneider identities remain polynomial.
-/

@[expose] public section

namespace Purelib.Geometry.Triangles.SignedArea

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]

/-- Twice the signed area of an oriented triangle. -/
def triangleDoubleSignedArea (first second third : Plane.Point
  K) : K :=
  Determinant.positionDeterminant first second + Determinant.positionDeterminant second third +
    Determinant.positionDeterminant third first

/-- The book's signed area of an oriented triangle. -/
def triangleSignedArea (first second third : Plane.Point K) : K
  :=
  triangleDoubleSignedArea first second third / 2

/-- The triangle quadrea is sixteen times the square of its signed area. -/
theorem triangle_quadrea_eq_sixteen_signed_area_square
    (first second third : Plane.Point K) (twoNonzero : (2 : K) ≠ 0) :
    Quadrea.Basic.quadrea first second third =
      16 * triangleSignedArea first second third ^ 2 := by
  have doubled :
      2 * triangleSignedArea first second third =
        triangleDoubleSignedArea first second third := by
    unfold triangleSignedArea
    calc
      2 * (triangleDoubleSignedArea first second third / 2) =
          (triangleDoubleSignedArea first second third / 2) * 2 := by ring1
      _ = triangleDoubleSignedArea first second third :=
        Algebra.Field.ExplicitField.div_mul_cancel _ twoNonzero
  calc
    Quadrea.Basic.quadrea first second third =
        4 * triangleDoubleSignedArea first second third ^ 2 := by
      rw [Quadrea.Basic.quadrea_coordinate_formula]
      unfold Plane.Line.Incidence.pointDeterminant triangleDoubleSignedArea Determinant.positionDeterminant
      ring1
    _ = 16 * triangleSignedArea first second third ^ 2 := by
      rw [← doubled]
      ring1
end Purelib.Geometry.Triangles.SignedArea

end

public section

namespace Purelib.Geometry.Triangles.SignedArea

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The signed rational area of the three ordered Gaussian coordinate points. -/
@[expose] def coordinateTriangleArea
    (first second third : Canonical) : Fraction.Rational :=
  ((second.re - first.re) * (third.im - first.im) -
    (second.im - first.im) * (third.re - first.re)) / 2

/-- Cycling the actual ordered coordinate vertices preserves the original signed triangle area. -/
theorem coordinateTriangleArea_cyclic (first second third : Canonical) :
    coordinateTriangleArea second third first = coordinateTriangleArea first second third := by
  dsimp only [coordinateTriangleArea]
  apply congrArg (fun value : Rational => value / 2)
  ring1

/-- Positive original area gives a positive exact doubled coordinate numerator. -/
private theorem area_numerator_pos (first second third : Canonical)
    (positive : 0 < coordinateTriangleArea first second third) :
    0 < (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) := by
  have twice := Arithmetic.mul_pos_direct positive (by decide : (0 : Rational) < 2)
  change 0 < (((second.re - first.re) * (third.im - first.im) -
    (second.im - first.im) * (third.re - first.re)) / 2) * 2 at twice
  have restored := Fraction.Field.div_mul_cancel_of_ne
    ((second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re))
    2 (by decide : (2 : Rational) ≠ 0)
  exact restored ▸ twice

/-- An edge on a lower supporting horizontal line points right in a positively oriented triangle.

Both actual edge endpoints lie on the supplied line. The retained third
vertex lies weakly above it; positive signed area forces a strictly
positive horizontal edge displacement.
-/
theorem lower_edge_rightward (first second third : Canonical) (height : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstHeight : first.im = height) (secondHeight : second.im = height)
    (above : height ≤ third.im) : first.re < second.re := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (third.im - height) * (second.re - first.re) := by
    rewrite [firstHeight, secondHeight]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct above))

/-- An edge on a right supporting vertical line points up in a positively oriented triangle. -/
theorem right_edge_upward (first second third : Canonical) (abscissa : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstAbscissa : first.re = abscissa) (secondAbscissa : second.re = abscissa)
    (left : third.re ≤ abscissa) : first.im < second.im := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (abscissa - third.re) * (second.im - first.im) := by
    rewrite [firstAbscissa, secondAbscissa]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct left))

/-- An edge on an upper supporting horizontal line points left in a positively oriented triangle. -/
theorem upper_edge_leftward (first second third : Canonical) (height : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstHeight : first.im = height) (secondHeight : second.im = height)
    (below : third.im ≤ height) : second.re < first.re := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (height - third.im) * (first.re - second.re) := by
    rewrite [firstHeight, secondHeight]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct below))

/-- An edge on a left supporting vertical line points down in a positively oriented triangle. -/
theorem left_edge_downward (first second third : Canonical) (abscissa : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstAbscissa : first.re = abscissa) (secondAbscissa : second.re = abscissa)
    (right : abscissa ≤ third.re) : second.im < first.im := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (third.re - abscissa) * (first.im - second.im) := by
    rewrite [firstAbscissa, secondAbscissa]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct right))

/-- A nonzero coordinate triangle area requires three pairwise distinct original coordinate points. -/
theorem coordinateTriangleArea_distinct (first second third : Canonical)
    (nonzero : coordinateTriangleArea first second third ≠ 0) :
    first ≠ second ∧ second ≠ third ∧ third ≠ first := by
  constructor
  · intro same
    subst second
    apply nonzero
    unfold coordinateTriangleArea
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring0
  · constructor
    · intro same
      subst third
      apply nonzero
      unfold coordinateTriangleArea
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring0
    · intro same
      subst third
      apply nonzero
      unfold coordinateTriangleArea
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring0

end Purelib.Geometry.Triangles.SignedArea

end
