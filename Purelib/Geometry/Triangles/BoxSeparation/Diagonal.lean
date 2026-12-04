module

public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Strict points in the original halves of a rational box -/

public section
namespace Purelib.Geometry.Triangles.BoxSeparation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.Crossing.Chain (point)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

set_option genInjectivity false in
/-- The original diagonal separates the strict point into a strict box half or a tie.

The strict branches retain positive barycentric coordinates on the three actual
corners and preserve the supplied point. The tie retains equality of the actual
oriented diagonal reading with zero.
-/
inductive DiagonalLocation (box : Box) (query : Point Rational) where
  /-- Below the diagonal, the lower-right original corner is selected. -/
  | below (negative : side query (point (Corners.lowerLeft box))
      (point (Corners.upperRight box)) < 0)
      (interior : InteriorPoint (point (Corners.lowerLeft box))
        (point (Corners.lowerRight box)) (point (Corners.upperRight box)))
      (same : interior.point = query) : DiagonalLocation box query
  /-- Above the diagonal, the upper-left original corner is selected. -/
  | above (positive : 0 < side query (point (Corners.lowerLeft box))
      (point (Corners.upperRight box)))
      (interior : InteriorPoint (point (Corners.lowerLeft box))
        (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (same : interior.point = query) : DiagonalLocation box query
  /-- The point lies on the original supporting diagonal. -/
  | tie (zero : side query (point (Corners.lowerLeft box))
      (point (Corners.upperRight box)) = 0) : DiagonalLocation box query

constructive_injectivity DiagonalLocation

/-- Classify a strict point by the actual lower-left to upper-right diagonal.

The two positive-coordinate certificates use the corresponding original box
corners, while a point on the diagonal is returned as a separate exact tie.
-/
def classifyDiagonal (box : Box) (proper : box.Proper) (query : Point Rational)
    (strict : box.StrictContains ⟨query.x, query.y⟩) : DiagonalLocation box query := by
  let w := box.xUpper - box.xLower
  let h := box.yUpper - box.yLower
  let u := (query.x - box.xLower) / w
  let v := (query.y - box.yLower) / h
  have wp : 0 < w := Arithmetic.sub_pos_direct proper.1
  have hp : 0 < h := Arithmetic.sub_pos_direct proper.2
  have up : 0 < u := Field.div_pos_direct (Arithmetic.sub_pos_direct strict.1) wp
  have vp : 0 < v := Field.div_pos_direct (Arithmetic.sub_pos_direct strict.2.2.1) hp
  have ul : u < 1 := by
    apply (Field.div_lt_iff_pos wp).mpr
    have bound := Arithmetic.sub_lt_sub_right_direct strict.2.1 box.xLower
    calc
      _ < w := bound
      _ = 1 * w := by ring1
  have vl : v < 1 := by
    apply (Field.div_lt_iff_pos hp).mpr
    have bound := Arithmetic.sub_lt_sub_right_direct strict.2.2.2 box.yLower
    calc
      _ < h := bound
      _ = 1 * h := by ring1
  have uw : u * w = query.x - box.xLower :=
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ wp.ne'
  have vh : v * h = query.y - box.yLower :=
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ hp.ne'
  have factor : (v - u) * (w * h) =
      side query (point (Corners.lowerLeft box)) (point (Corners.upperRight box)) := by
    calc
      _ = w * (v * h) - h * (u * w) := by ring1
      _ = w * (query.y - box.yLower) - h * (query.x - box.xLower) := by rw [uw, vh]
      _ = _ := by
        dsimp only [w, h, side, point, Corners.lowerLeft, Corners.upperRight,
          Purelib.Geometry.Plane.Point.Vector.displacement,
          Purelib.Geometry.Plane.Point.Determinant.positionDeterminant,
          Purelib.Data.Gaussian.Components.Basic.point]
        ring1
  have whp : 0 < w * h := Arithmetic.mul_pos_direct wp hp
  by_cases uv : u < v
  · let value := InteriorPoint.ofWeights (point (Corners.lowerLeft box))
        (point (Corners.upperRight box)) (point (Corners.upperLeft box))
        (1 - v) u (v - u) (Arithmetic.sub_pos_direct vl) up (Arithmetic.sub_pos_direct uv)
        (by ring1)
    apply DiagonalLocation.above ?_ value ?_
    · rw [← factor]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct uv) whp
    · apply Point.ext
      · change (1 - v) * box.xLower + u * box.xUpper + (v - u) * box.xLower = query.x
        calc
          _ = box.xLower + u * w := by dsimp only [w]; ring1
          _ = query.x := by rw [uw]; ring1
      · change (1 - v) * box.yLower + u * box.yUpper + (v - u) * box.yUpper = query.y
        calc
          _ = box.yLower + v * h := by dsimp only [h]; ring1
          _ = query.y := by rw [vh]; ring1
  · by_cases vu : v < u
    · let value := InteriorPoint.ofWeights (point (Corners.lowerLeft box))
          (point (Corners.lowerRight box)) (point (Corners.upperRight box))
          (1 - u) (u - v) v (Arithmetic.sub_pos_direct ul) (Arithmetic.sub_pos_direct vu) vp
          (by ring1)
      apply DiagonalLocation.below ?_ value ?_
      · apply Arithmetic.lt_of_sub_pos_direct
        calc
          0 < (u - v) * (w * h) := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct vu) whp
          _ = 0 - side query (point (Corners.lowerLeft box)) (point (Corners.upperRight box)) := by
            rw [← factor]
            ring1
      · apply Point.ext
        · change (1 - u) * box.xLower + (u - v) * box.xUpper + v * box.xUpper = query.x
          calc
            _ = box.xLower + u * w := by dsimp only [w]; ring1
            _ = query.x := by rw [uw]; ring1
        · change (1 - u) * box.yLower + (u - v) * box.yLower + v * box.yUpper = query.y
          calc
            _ = box.yLower + v * h := by dsimp only [h]; ring1
            _ = query.y := by rw [vh]; ring1
    · apply DiagonalLocation.tie
      have eq : u = v := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct vu)
        (Arithmetic.le_of_not_gt_direct uv)
      rw [← factor, eq]
      ring1

end Purelib.Geometry.Triangles.BoxSeparation
