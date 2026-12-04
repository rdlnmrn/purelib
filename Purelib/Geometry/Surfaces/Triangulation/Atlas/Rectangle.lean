module
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Fin.Cases

import Purelib.Data.Rat.Bounds.Square

public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The original two-face rectangle region

The original quadrilateral topology retains its four vertex positions and
both original face indices. Membership is exactly the original nonnegative
barycentric predicate. Positive box widths give actual normalized coordinates,
constructive face selection and the exact diagonal intersection. These region
laws make no curvature, source-integral or tangent-charge assignment.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Position the original four vertices at the lower-left, upper-right, upper-left and lower-right box corners. -/
@[expose] def positions (box : Box) : VectorData (Point Rational) 4 :=
  .cons ⟨box.xLower, box.yLower⟩ (.cons ⟨box.xUpper, box.yUpper⟩
    (.cons ⟨box.xLower, box.yUpper⟩ (.cons ⟨box.xUpper, box.yLower⟩ .nil)))

/-- Read membership at an original face and retained coordinate bank through the original barycentric predicate. -/
abbrev FaceContains (points : VectorData (Point Rational) 4) (face : Fin 2)
    (point : Point Rational) : Prop :=
  LiesOnTriangle point (points (Quadrilateral.disk.faces face).first)
    (points (Quadrilateral.disk.faces face).second) (points (Quadrilateral.disk.faces face).third)

/-- Normalize the same original point using the original box endpoint differences. -/
@[expose] def normalize (box : Box) (point : Point Rational) : Point Rational :=
  ⟨(point.x - box.xLower) / box.widthX, (point.y - box.yLower) / box.widthY⟩

/-- Unit upper-triangle membership is its exact three scalar coordinate inequalities. -/
private theorem upper_unit_iff (point : Point Rational) :
    LiesOnTriangle point ⟨0, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩ ↔
      0 ≤ point.x ∧ point.x ≤ point.y ∧ point.y ≤ 1 := by
  constructor
  · intro member
    obtain ⟨a, b, c, ha, hb, hc, total, readback⟩ := member
    have x : b = point.x := by
      calc
        b = (Affine.affineCombinationThree a ⟨0, 0⟩ b ⟨1, 1⟩ c ⟨0, 1⟩).x := by
          dsimp only [Affine.affineCombinationThree]
          ring1
        _ = point.x := congrArg Point.x readback
    have y : b + c = point.y := by
      calc
        b + c = (Affine.affineCombinationThree a ⟨0, 0⟩ b ⟨1, 1⟩ c ⟨0, 1⟩).y := by
          dsimp only [Affine.affineCombinationThree]
          ring1
        _ = point.y := congrArg Point.y readback
    refine ⟨hb.trans_eq x, ?_, ?_⟩
    · calc
        point.x = 0 + b := by rewrite [← x]; ring1
        _ ≤ c + b := Order.Arithmetic.add_le_add_right_direct hc b
        _ = point.y := by rewrite [← y]; ring1
    · calc
        point.y = 0 + (b + c) := by rewrite [← y]; ring1
        _ ≤ a + (b + c) := Order.Arithmetic.add_le_add_right_direct ha (b + c)
        _ = a + b + c := by ring1
        _ = 1 := total
  · intro inside
    refine LiesOnTriangle.ofWeights point ⟨0, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩
      (1 - point.y) point.x (point.y - point.x)
      (Order.Arithmetic.sub_nonneg_direct inside.2.2) inside.1
      (Order.Arithmetic.sub_nonneg_direct inside.2.1) (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Unit lower-triangle membership is its exact three scalar coordinate inequalities. -/
private theorem lower_unit_iff (point : Point Rational) :
    LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ ↔
      0 ≤ point.y ∧ point.y ≤ point.x ∧ point.x ≤ 1 := by
  constructor
  · intro member
    obtain ⟨a, b, c, ha, hb, hc, total, readback⟩ := member
    have x : b + c = point.x := by
      calc
        b + c = (Affine.affineCombinationThree a ⟨0, 0⟩ b ⟨1, 0⟩ c ⟨1, 1⟩).x := by
          dsimp only [Affine.affineCombinationThree]
          ring1
        _ = point.x := congrArg Point.x readback
    have y : c = point.y := by
      calc
        c = (Affine.affineCombinationThree a ⟨0, 0⟩ b ⟨1, 0⟩ c ⟨1, 1⟩).y := by
          dsimp only [Affine.affineCombinationThree]
          ring1
        _ = point.y := congrArg Point.y readback
    refine ⟨hc.trans_eq y, ?_, ?_⟩
    · calc
        point.y = 0 + c := by rewrite [← y]; ring1
        _ ≤ b + c := Order.Arithmetic.add_le_add_right_direct hb c
        _ = point.x := x
    · calc
        point.x = 0 + (b + c) := by rewrite [← x]; ring1
        _ ≤ a + (b + c) := Order.Arithmetic.add_le_add_right_direct ha (b + c)
        _ = a + b + c := by ring1
        _ = 1 := total
  · intro inside
    refine LiesOnTriangle.ofWeights point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩
      (1 - point.x) (point.x - point.y) point.y
      (Order.Arithmetic.sub_nonneg_direct inside.2.2)
      (Order.Arithmetic.sub_nonneg_direct inside.2.1) inside.1 (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- The displayed normalization is the original affine inverse coordinate operation. -/
private theorem normalize_affine (box : Box) (point : Point Rational) :
    Affine.translationPoint (-(box.xLower * box.widthX⁻¹)) (-(box.yLower * box.widthY⁻¹))
      (Vector.transform (⟨box.widthX⁻¹, 0, 0, box.widthY⁻¹⟩ : Matrix2 Rational) point) =
      normalize box point := by
  apply Point.ext <;> dsimp only [Affine.translationPoint, Vector.transform, normalize]
  · change box.widthX⁻¹ * point.x + 0 * point.y + -(box.xLower * box.widthX⁻¹) =
      (point.x - box.xLower) * box.widthX⁻¹
    ring1
  · change 0 * point.x + box.widthY⁻¹ * point.y + -(box.yLower * box.widthY⁻¹) =
      (point.y - box.yLower) * box.widthY⁻¹
    ring1

/-- Restoring the actual normalized point recovers its original coordinates with the same nonzero widths. -/
private theorem restore_normalize (box : Box) (proper : box.Proper) (point : Point Rational) :
    Affine.translationPoint box.xLower box.yLower
      (Vector.transform (⟨box.widthX, 0, 0, box.widthY⟩ : Matrix2 Rational) (normalize box point)) = point := by
  apply Point.ext
  · dsimp only [Affine.translationPoint, Vector.transform, normalize]
    calc
      _ = ((point.x - box.xLower) / box.widthX) * box.widthX + box.xLower := by ring1
      _ = point.x := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne (point.x - box.xLower) box.widthX
          (show box.widthX ≠ 0 from (Order.Arithmetic.sub_pos_direct proper.1).ne')]
        ring1
  · dsimp only [Affine.translationPoint, Vector.transform, normalize]
    calc
      _ = ((point.y - box.yLower) / box.widthY) * box.widthY + box.yLower := by ring1
      _ = point.y := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne (point.y - box.yLower) box.widthY
          (show box.widthY ≠ 0 from (Order.Arithmetic.sub_pos_direct proper.2).ne')]
        ring1

/-- The actual normalization sends the original lower-left corner to the unit origin. -/
private theorem normalize_lower_left (box : Box) : normalize box ⟨box.xLower, box.yLower⟩ = ⟨0, 0⟩ := by
  apply Point.ext
  · change (box.xLower - box.xLower) * box.widthX⁻¹ = 0
    ring1
  · change (box.yLower - box.yLower) * box.widthY⁻¹ = 0
    ring1

/-- The actual normalization sends the original upper-right corner to the unit diagonal endpoint. -/
private theorem normalize_upper_right (box : Box) (proper : box.Proper) :
    normalize box ⟨box.xUpper, box.yUpper⟩ = ⟨1, 1⟩ := by
  apply Point.ext
  · change box.widthX * box.widthX⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel box.widthX (Order.Arithmetic.sub_pos_direct proper.1).ne'
  · change box.widthY * box.widthY⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel box.widthY (Order.Arithmetic.sub_pos_direct proper.2).ne'

/-- The actual normalization sends the original upper-left corner to the unit upper-left corner. -/
private theorem normalize_upper_left (box : Box) (proper : box.Proper) :
    normalize box ⟨box.xLower, box.yUpper⟩ = ⟨0, 1⟩ := by
  apply Point.ext
  · change (box.xLower - box.xLower) * box.widthX⁻¹ = 0
    ring1
  · change box.widthY * box.widthY⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel box.widthY (Order.Arithmetic.sub_pos_direct proper.2).ne'

/-- The actual normalization sends the original lower-right corner to the unit lower-right corner. -/
private theorem normalize_lower_right (box : Box) (proper : box.Proper) :
    normalize box ⟨box.xUpper, box.yLower⟩ = ⟨1, 0⟩ := by
  apply Point.ext
  · change box.widthX * box.widthX⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel box.widthX (Order.Arithmetic.sub_pos_direct proper.1).ne'
  · change (box.yLower - box.yLower) * box.widthY⁻¹ = 0
    ring1

/-- Normalization preserves exactly the original upper face's barycentric region. -/
private theorem upper_normalized (box : Box) (proper : box.Proper) (point : Point Rational) :
    FaceContains (positions box) 0 point ↔
      LiesOnTriangle (normalize box point) ⟨0, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩ := by
  change LiesOnTriangle point ⟨box.xLower, box.yLower⟩ ⟨box.xUpper, box.yUpper⟩
    ⟨box.xLower, box.yUpper⟩ ↔ _
  constructor
  · intro member
    have image := member.affine (⟨box.widthX⁻¹, 0, 0, box.widthY⁻¹⟩ : Matrix2 Rational)
      ⟨-(box.xLower * box.widthX⁻¹), -(box.yLower * box.widthY⁻¹)⟩
    rewrite [normalize_affine, normalize_affine, normalize_affine, normalize_affine,
      normalize_lower_left, normalize_upper_right box proper, normalize_upper_left box proper] at image
    exact image
  · intro member
    have image := member.affine (⟨box.widthX, 0, 0, box.widthY⟩ : Matrix2 Rational) ⟨box.xLower, box.yLower⟩
    rewrite [restore_normalize box proper] at image
    have first := restore_normalize box proper ⟨box.xLower, box.yLower⟩
    have second := restore_normalize box proper ⟨box.xUpper, box.yUpper⟩
    have third := restore_normalize box proper ⟨box.xLower, box.yUpper⟩
    rewrite [normalize_lower_left] at first
    rewrite [normalize_upper_right box proper] at second
    rewrite [normalize_upper_left box proper] at third
    rewrite [first, second, third] at image
    exact image

/-- Normalization preserves exactly the original lower face's barycentric region. -/
private theorem lower_normalized (box : Box) (proper : box.Proper) (point : Point Rational) :
    FaceContains (positions box) 1 point ↔
      LiesOnTriangle (normalize box point) ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ := by
  change LiesOnTriangle point ⟨box.xLower, box.yLower⟩ ⟨box.xUpper, box.yLower⟩
    ⟨box.xUpper, box.yUpper⟩ ↔ _
  constructor
  · intro member
    have image := member.affine (⟨box.widthX⁻¹, 0, 0, box.widthY⁻¹⟩ : Matrix2 Rational)
      ⟨-(box.xLower * box.widthX⁻¹), -(box.yLower * box.widthY⁻¹)⟩
    rewrite [normalize_affine, normalize_affine, normalize_affine, normalize_affine,
      normalize_lower_left, normalize_lower_right box proper, normalize_upper_right box proper] at image
    exact image
  · intro member
    have image := member.affine (⟨box.widthX, 0, 0, box.widthY⟩ : Matrix2 Rational) ⟨box.xLower, box.yLower⟩
    rewrite [restore_normalize box proper] at image
    have first := restore_normalize box proper ⟨box.xLower, box.yLower⟩
    have second := restore_normalize box proper ⟨box.xUpper, box.yLower⟩
    have third := restore_normalize box proper ⟨box.xUpper, box.yUpper⟩
    rewrite [normalize_lower_left] at first
    rewrite [normalize_lower_right box proper] at second
    rewrite [normalize_upper_right box proper] at third
    rewrite [first, second, third] at image
    exact image

/-- Original upper-face membership is characterized by the normalized diagonal order and endpoint bounds. -/
theorem upper_iff (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) :
    FaceContains points 0 point ↔ 0 ≤ (normalize box point).x ∧
      (normalize box point).x ≤ (normalize box point).y ∧ (normalize box point).y ≤ 1 := by
  cases original
  exact (upper_normalized box proper point).trans (upper_unit_iff _)

/-- Original lower-face membership is characterized by the reverse normalized diagonal order and endpoint bounds. -/
theorem lower_iff (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) :
    FaceContains points 1 point ↔ 0 ≤ (normalize box point).y ∧
      (normalize box point).y ≤ (normalize box point).x ∧ (normalize box point).x ≤ 1 := by
  cases original
  exact (lower_normalized box proper point).trans (lower_unit_iff _)

/-- Original box membership gives both actual normalized coordinates in the unit interval. -/
theorem normalize_inside (box : Box) (proper : box.Proper) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (0 ≤ (normalize box point).x ∧ (normalize box point).x ≤ 1) ∧
      (0 ≤ (normalize box point).y ∧ (normalize box point).y ≤ 1) :=
  ⟨Order.Field.fraction_inside proper.1 ⟨inside.1, inside.2.1⟩,
    Order.Field.fraction_inside proper.2 ⟨inside.2.2.1, inside.2.2.2⟩⟩

/-- Construct an original face containing the same supplied point in the original proper rectangle.

The selector compares its actual normalized coordinates once and returns the
original face index with its complete original barycentric membership proof.
The supplied coordinate bank is adopted through an erased construction equation. -/
@[expose] def choose (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) : { face : Fin 2 // FaceContains points face point } :=
  let normalized := normalize box point
  if ordered : normalized.x ≤ normalized.y then
    ⟨0, (upper_iff box proper original point).mpr
      ⟨(normalize_inside box proper point inside).1.1, ordered, (normalize_inside box proper point inside).2.2⟩⟩
  else
    ⟨1, (lower_iff box proper original point).mpr
      ⟨(normalize_inside box proper point inside).2.1,
        (Order.Basic.le_total normalized.x normalized.y).resolve_left ordered,
        (normalize_inside box proper point inside).1.2⟩⟩

/-- The same original upper face is contained in the original box region. -/
theorem upper_inside (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) (member : FaceContains points 0 point) :
    box.Contains ⟨point.x, point.y⟩ := by
  have bounds := (upper_iff box proper original point).mp member
  have x := Order.Field.inside_of_fraction_inside proper.1 ⟨bounds.1, bounds.2.1.trans bounds.2.2⟩
  have y := Order.Field.inside_of_fraction_inside proper.2 ⟨bounds.1.trans bounds.2.1, bounds.2.2⟩
  exact ⟨x.1, x.2, y.1, y.2⟩

/-- The same original lower face is contained in the original box region. -/
theorem lower_inside (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) (member : FaceContains points 1 point) :
    box.Contains ⟨point.x, point.y⟩ := by
  have bounds := (lower_iff box proper original point).mp member
  have x := Order.Field.inside_of_fraction_inside proper.1 ⟨bounds.1.trans bounds.2.1, bounds.2.2⟩
  have y := Order.Field.inside_of_fraction_inside proper.2 ⟨bounds.1, bounds.2.1.trans bounds.2.2⟩
  exact ⟨x.1, x.2, y.1, y.2⟩

/-- The two original closed face regions cover exactly the original proper rectangle. -/
theorem coverage (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) :
    box.Contains ⟨point.x, point.y⟩ ↔ FaceContains points 0 point ∨ FaceContains points 1 point := by
  constructor
  · intro inside
    have normalized := normalize_inside box proper point inside
    cases Order.Basic.le_total (normalize box point).x (normalize box point).y with
    | inl ordered => exact .inl ((upper_iff box proper original point).mpr ⟨normalized.1.1, ordered, normalized.2.2⟩)
    | inr ordered => exact .inr ((lower_iff box proper original point).mpr ⟨normalized.2.1, ordered, normalized.1.2⟩)
  · intro member
    cases member with
    | inl upper => exact upper_inside box proper original point upper
    | inr lower => exact lower_inside box proper original point lower

/-- The actual original face intersection is exactly the original rectangle's normalized diagonal. -/
theorem intersection (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (original : points = positions box) (point : Point Rational) :
    FaceContains points 0 point ∧ FaceContains points 1 point ↔
      box.Contains ⟨point.x, point.y⟩ ∧ (normalize box point).x = (normalize box point).y := by
  constructor
  · intro both
    have upper := (upper_iff box proper original point).mp both.1
    have lower := (lower_iff box proper original point).mp both.2
    exact ⟨upper_inside box proper original point both.1,
      Order.Basic.le_antisymm _ _ upper.2.1 lower.2.1⟩
  · intro diagonal
    have bounds := normalize_inside box proper point diagonal.1
    have forward : (normalize box point).x ≤ (normalize box point).y :=
      diagonal.2 ▸ Order.Basic.le_refl _
    have backward : (normalize box point).y ≤ (normalize box point).x :=
      diagonal.2.symm ▸ Order.Basic.le_refl _
    exact ⟨(upper_iff box proper original point).mpr ⟨bounds.1.1, forward, bounds.2.2⟩,
      (lower_iff box proper original point).mpr ⟨bounds.2.1, backward, bounds.1.2⟩⟩

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData

/-- Read the physical direction in the original rectangle's two width coordinates. -/
def rayDirection (box : Box) (direction : Point Rational) : Point Rational :=
  ⟨direction.x / box.widthX, direction.y / box.widthY⟩

/-- The complete direction factory retains both original width denominators and the physical vector. -/
theorem rayDirection_factory (box : Box) (direction : Point Rational) :
    rayDirection box direction = ⟨direction.x / box.widthX, direction.y / box.widthY⟩ := by rfl

/-- Compute a short-ray step from the actual strict edge fraction and saved normalized direction.

The two endpoint clearances are genuine rectangle clearances about the
shared diagonal. No positive parent-triangle interior floor is used.
-/
def diagonalRayRadius (fraction : Rational) (direction : Point Rational) : Rational :=
  min 1 ((min fraction (1 - fraction) / 2) ^ 2 / (direction.x ^ 2 + direction.y ^ 2 + 1))

/-- The complete diagonal step factory uses the same original fraction and supplied direction cache. -/
theorem diagonalRayRadius_factory (fraction : Rational) (direction : Point Rational) :
    diagonalRayRadius fraction direction =
      min 1 ((min fraction (1 - fraction) / 2) ^ 2 / (direction.x ^ 2 + direction.y ^ 2 + 1)) := by rfl

private theorem positive_margin (fraction : Rational) (positive : 0 < fraction) (below : fraction < 1) :
    0 < min fraction (1 - fraction) / 2 :=
  Field.div_pos_direct (Basic.lt_min positive (Arithmetic.sub_pos_direct below)) (by decide)

private theorem positive_speed (direction : Point Rational) : 0 < direction.x ^ 2 + direction.y ^ 2 + 1 := by
  have squares : 0 ≤ direction.x ^ 2 + direction.y ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  exact squares.trans_lt ((show direction.x ^ 2 + direction.y ^ 2 =
    (direction.x ^ 2 + direction.y ^ 2) + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) _))

/-- Every original strict edge fraction gives a positive finite step, including zero coordinate directions. -/
theorem diagonalRayRadius_positive (fraction : Rational) (positive : 0 < fraction) (below : fraction < 1)
    (direction : Point Rational) : 0 < diagonalRayRadius fraction direction := by
  have margin := positive_margin fraction positive below
  exact Basic.lt_min (by decide) (Field.div_pos_direct
    ((Arithmetic.mul_pos_direct margin margin).trans_eq (by ring1)) (positive_speed direction))

/-- A bounded original ray keeps both true width coordinates strictly between the rectangle endpoints. -/
theorem diagonalRay_bounds (fraction : Rational) (positive : 0 < fraction) (below : fraction < 1)
    (direction : Point Rational) (time : Rational) (nonnegative : 0 ≤ time)
    (bounded : time ≤ diagonalRayRadius fraction direction) :
    0 < fraction + time * direction.x ∧ fraction + time * direction.x < 1 ∧
      0 < fraction + time * direction.y ∧ fraction + time * direction.y < 1 := by
  let margin := min fraction (1 - fraction) / 2
  let speed := direction.x ^ 2 + direction.y ^ 2
  have marginPositive : 0 < margin := positive_margin fraction positive below
  have speedPositive : 0 < speed + 1 := positive_speed direction
  have speedNonnegative : 0 ≤ speed :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have one : time ≤ 1 := bounded.trans (Basic.min_le_left _ _)
  have square : time ^ 2 ≤ time := (show time ^ 2 = time * time by ring1).trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct one nonnegative).trans_eq (by ring1))
  have speedBound : speed ≤ speed + 1 := (show speed = speed + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl speed) (by decide))
  have budget : time ≤ margin ^ 2 / (speed + 1) := bounded.trans (Basic.min_le_right _ _)
  have errorBound : speed * time ^ 2 ≤ margin ^ 2 := by
    calc
      _ ≤ speed * time := Arithmetic.mul_le_mul_of_nonneg_left_direct square speedNonnegative
      _ ≤ (speed + 1) * time := Arithmetic.mul_le_mul_of_nonneg_right_direct speedBound nonnegative
      _ ≤ (speed + 1) * (margin ^ 2 / (speed + 1)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct budget speedPositive.le
      _ = (margin ^ 2 / (speed + 1)) * (speed + 1) := by ring1
      _ = margin ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ speedPositive.ne'
  have half : margin < min fraction (1 - fraction) := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne (min fraction (1 - fraction)) 2
      (by decide : (2 : Rational) ≠ 0)
    calc
      margin = margin + 0 := by ring1
      _ < margin + margin := Arithmetic.add_lt_add_left_direct marginPositive margin
      _ = margin * 2 := by ring1
      _ = min fraction (1 - fraction) := cancel
  have lower : margin < fraction := half.trans_le (Basic.min_le_left _ _)
  have upper : margin < 1 - fraction := half.trans_le (Basic.min_le_right _ _)
  have coordinate (value : Rational) (bound : (time * value) ^ 2 ≤ margin ^ 2) :
      0 < fraction + time * value ∧ fraction + time * value < 1 := by
    have signed := Bounds.Square.signed_bounds_of_sq_le_sq marginPositive.le bound
    constructor
    · calc
        0 < fraction - margin := Arithmetic.sub_pos_direct lower
        _ = -margin + fraction := by ring1
        _ ≤ time * value + fraction := Arithmetic.add_le_add_right_direct signed.1 fraction
        _ = fraction + time * value := by ring1
    · calc
        fraction + time * value = time * value + fraction := by ring1
        _ ≤ margin + fraction := Arithmetic.add_le_add_right_direct signed.2 fraction
        _ < (1 - fraction) + fraction := Arithmetic.add_lt_add_right_direct upper fraction
        _ = 1 := by ring1
  have first : (time * direction.x) ^ 2 ≤ margin ^ 2 := by
    calc
      _ ≤ (time * direction.x) ^ 2 + (time * direction.y) ^ 2 :=
        (show (time * direction.x) ^ 2 = (time * direction.x) ^ 2 + 0 by ring1).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
      _ = speed * time ^ 2 := by ring1
      _ ≤ margin ^ 2 := errorBound
  have second : (time * direction.y) ^ 2 ≤ margin ^ 2 := by
    calc
      _ ≤ (time * direction.x) ^ 2 + (time * direction.y) ^ 2 :=
        (show (time * direction.y) ^ 2 = 0 + (time * direction.y) ^ 2 by ring1).trans_le
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
      _ = speed * time ^ 2 := by ring1
      _ ≤ margin ^ 2 := errorBound
  exact ⟨(coordinate direction.x first).1, (coordinate direction.x first).2,
    (coordinate direction.y second).1, (coordinate direction.y second).2⟩

/-- The SAME physical affine ray has its actual original width-coordinate readback at every parameter. -/
theorem diagonalRay_normalize (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (fraction : Rational) (center direction normalized : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points 0) fraction (points 1))
    (normalizedOriginal : normalized = rayDirection box direction) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) : normalize box (ray time) =
      ⟨fraction + time * normalized.x, fraction + time * normalized.y⟩ := by
  have centers : center.x = box.xLower + fraction * box.widthX ∧
      center.y = box.yLower + fraction * box.widthY := by
    rewrite [centerOriginal, pointsOriginal]
    constructor
    · change (1 - fraction) * box.xLower + fraction * box.xUpper =
        box.xLower + fraction * (box.xUpper - box.xLower)
      ring1
    · change (1 - fraction) * box.yLower + fraction * box.yUpper =
        box.yLower + fraction * (box.yUpper - box.yLower)
      ring1
  have first := Fraction.Field.mul_inv_cancel box.widthX (Arithmetic.sub_pos_direct proper.1).ne'
  have second := Fraction.Field.mul_inv_cancel box.widthY (Arithmetic.sub_pos_direct proper.2).ne'
  rewrite [rayOriginal time, normalizedOriginal]
  apply Point.ext
  · change ((center.x + time * direction.x) - box.xLower) * box.widthX⁻¹ =
      fraction + time * (direction.x * box.widthX⁻¹)
    rewrite [centers.1]
    calc
      _ = fraction * (box.widthX * box.widthX⁻¹) + time * (direction.x * box.widthX⁻¹) := by ring1
      _ = _ := by rewrite [first]; ring1
  · change ((center.y + time * direction.y) - box.yLower) * box.widthY⁻¹ =
      fraction + time * (direction.y * box.widthY⁻¹)
    rewrite [centers.2]
    calc
      _ = fraction * (box.widthY * box.widthY⁻¹) + time * (direction.y * box.widthY⁻¹) := by ring1
      _ = _ := by rewrite [second]; ring1

private theorem strict_original_bounds {lower upper point : Rational} (ordered : lower < upper)
    (inside : 0 < (point - lower) / (upper - lower) ∧ (point - lower) / (upper - lower) < 1) :
    lower < point ∧ point < upper := by
  have positive := Arithmetic.sub_pos_direct ordered
  have first := (Field.lt_div_iff_pos positive).mp inside.1
  have last := (Field.div_lt_iff_pos positive).mp inside.2
  constructor
  · exact (Basic.lt_iff_zero_lt_sub lower point).mpr
      ((show (0 : Rational) = 0 * (upper - lower) by ring1).trans_lt first)
  · have difference : point - lower < upper - lower := last.trans_eq (by ring1)
    exact (show point = (point - lower) + lower by ring1).trans_lt
      ((Arithmetic.add_lt_add_right_direct difference lower).trans_eq (by ring1))

/-- Explicit normalized side tests admit the SAME short physical ray to its actual upper and lower parents.

The original rectangle endpoints remain strict at the computed step.
Equal side directions retain both closed parents; zero slopes are allowed.
The statement neither selects a new parent nor assumes their coverage.
-/
theorem diagonalRay_faces (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (fraction : Rational) (positive : 0 < fraction) (below : fraction < 1)
    (center direction normalized : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points 0) fraction (points 1))
    (normalizedOriginal : normalized = rayDirection box direction) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ diagonalRayRadius fraction normalized) :
    box.StrictContains ⟨(ray time).x, (ray time).y⟩ ∧
      (normalized.x ≤ normalized.y → FaceContains points 0 (ray time)) ∧
      (normalized.y ≤ normalized.x → FaceContains points 1 (ray time)) := by
  have bounds := diagonalRay_bounds fraction positive below normalized time nonnegative bounded
  have actual := diagonalRay_normalize box proper pointsOriginal fraction center direction normalized
    centerOriginal normalizedOriginal ray rayOriginal time
  have first := congrArg (fun point : Point Rational => point.x) actual
  have second := congrArg (fun point : Point Rational => point.y) actual
  change (normalize box (ray time)).x = fraction + time * normalized.x at first
  change (normalize box (ray time)).y = fraction + time * normalized.y at second
  have xBounds := strict_original_bounds proper.1 ⟨bounds.1.trans_eq first.symm, first.trans_lt bounds.2.1⟩
  have yBounds := strict_original_bounds proper.2 ⟨bounds.2.2.1.trans_eq second.symm,
    second.trans_lt bounds.2.2.2⟩
  refine ⟨⟨xBounds.1, xBounds.2, yBounds.1, yBounds.2⟩, ?_, ?_⟩
  · intro ordered
    apply (upper_iff box proper pointsOriginal (ray time)).mpr
    refine ⟨(bounds.1.trans_eq first.symm).le, ?_, (second.trans_lt bounds.2.2.2).le⟩
    exact first.trans_le ((show fraction + time * normalized.x = time * normalized.x + fraction by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered nonnegative) fraction).trans_eq (by ring1)))
      |>.trans_eq second.symm
  · intro ordered
    apply (lower_iff box proper pointsOriginal (ray time)).mpr
    refine ⟨(bounds.2.2.1.trans_eq second.symm).le, ?_, (first.trans_lt bounds.2.1).le⟩
    exact second.trans_le ((show fraction + time * normalized.y = time * normalized.y + fraction by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered nonnegative) fraction).trans_eq (by ring1)))
      |>.trans_eq first.symm

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData

/-- The original width coordinates retain the exact values of any supplied physical affine ray. -/
theorem normalize_ray (box : Box) (center direction normalized : Point Rational)
    (normalizedOriginal : normalized = rayDirection box direction) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) : normalize box (ray time) =
      ⟨(normalize box center).x + time * normalized.x, (normalize box center).y + time * normalized.y⟩ := by
  rewrite [rayOriginal time, normalizedOriginal]
  apply Point.ext
  · change ((center.x + time * direction.x) - box.xLower) * box.widthX⁻¹ =
      (center.x - box.xLower) * box.widthX⁻¹ + time * (direction.x * box.widthX⁻¹)
    ring1
  · change ((center.y + time * direction.y) - box.yLower) * box.widthY⁻¹ =
      (center.y - box.yLower) * box.widthY⁻¹ + time * (direction.y * box.widthY⁻¹)
    ring1

/-- The original top-edge interpolation has its exact width coordinates and unchanged upper physical height. -/
theorem top_coordinates (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (fraction : Rational) (center : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points 1) fraction (points 2)) :
    normalize box center = ⟨1 - fraction, 1⟩ ∧ center.y = box.yUpper := by
  have coordinates : center.x = box.xLower + (1 - fraction) * box.widthX ∧ center.y = box.yUpper := by
    rewrite [centerOriginal, pointsOriginal]
    constructor
    · change (1 - fraction) * box.xUpper + fraction * box.xLower =
        box.xLower + (1 - fraction) * (box.xUpper - box.xLower)
      ring1
    · change (1 - fraction) * box.yUpper + fraction * box.yUpper = box.yUpper
      ring1
  refine ⟨?_, coordinates.2⟩
  have first := Fraction.Field.mul_inv_cancel box.widthX (Arithmetic.sub_pos_direct proper.1).ne'
  have last := Fraction.Field.mul_inv_cancel box.widthY (Arithmetic.sub_pos_direct proper.2).ne'
  apply Point.ext
  · change (center.x - box.xLower) * box.widthX⁻¹ = 1 - fraction
    rewrite [coordinates.1]
    calc
      _ = (1 - fraction) * (box.widthX * box.widthX⁻¹) := by ring1
      _ = _ := by rewrite [first]; ring1
  · change (center.y - box.yLower) * box.widthY⁻¹ = 1
    rewrite [coordinates.2]
    exact last

/-- Read the two nonzero top-parent barycentric derivatives from the same saved width direction. -/
def topRayDirection (normalized : Point Rational) : Point Rational :=
  ⟨-normalized.x, normalized.y - normalized.x⟩

/-- The complete boundary direction factory retains both true affine barycentric slopes. -/
theorem topRayDirection_factory (normalized : Point Rational) :
    topRayDirection normalized = ⟨-normalized.x, normalized.y - normalized.x⟩ := by rfl

/-- An inward original physical ray stays in the true top parent at the existing finite edge-fraction step.

The normal physical component is nonpositive. The two originally nonzero
endpoint weights remain positive by the saved step bound; the zero normal
weight becomes nonnegative. Tangent and zero directions are retained.
-/
theorem topRay_domain (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (fraction : Rational) (positive : 0 < fraction) (below : fraction < 1)
    (center direction normalized budgetDirection : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points 1) fraction (points 2))
    (normalizedOriginal : normalized = rayDirection box direction)
    (budgetOriginal : budgetDirection = topRayDirection normalized) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ diagonalRayRadius fraction budgetDirection)
    (inward : direction.y ≤ 0) :
    FaceContains points 0 (ray time) ∧ box.Contains ⟨(ray time).x, (ray time).y⟩ ∧
      (normalize box (ray time)).x < (normalize box (ray time)).y := by
  have bounds := diagonalRay_bounds fraction positive below budgetDirection time nonnegative bounded
  rewrite [budgetOriginal, topRayDirection_factory] at bounds
  have reading := normalize_ray box center direction normalized normalizedOriginal ray rayOriginal time
  rewrite [(top_coordinates box proper pointsOriginal fraction center centerOriginal).1] at reading
  have x := congrArg (fun point : Point Rational => point.x) reading
  have y := congrArg (fun point : Point Rational => point.y) reading
  change (normalize box (ray time)).x = 1 - fraction + time * normalized.x at x
  change (normalize box (ray time)).y = 1 + time * normalized.y at y
  have xPositive : 0 < (normalize box (ray time)).x := by
    have positive := Arithmetic.sub_pos_direct bounds.2.1
    exact positive.trans_eq ((show 1 - (fraction + time * -normalized.x) =
      1 - fraction + time * normalized.x by ring1).trans x.symm)
  have gap : 0 < (normalize box (ray time)).y - (normalize box (ray time)).x :=
    bounds.2.2.1.trans_eq (by rewrite [x, y]; ring1)
  have directionNonpositive : normalized.y ≤ 0 := by
    rewrite [normalizedOriginal]
    change direction.y / box.widthY ≤ 0
    exact (Field.div_le_iff_pos (Arithmetic.sub_pos_direct proper.2)).mpr
      (inward.trans_eq (by ring1))
  have normalNonpositive : time * normalized.y ≤ 0 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct directionNonpositive nonnegative).trans_eq (by ring1)
  have topBound : (normalize box (ray time)).y ≤ 1 := by
    calc
      _ = 1 + time * normalized.y := y
      _ = time * normalized.y + 1 := by ring1
      _ ≤ 0 + 1 := Arithmetic.add_le_add_right_direct normalNonpositive 1
      _ = 1 := by ring1
  have ordered := Arithmetic.le_of_sub_nonneg_direct gap.le
  have member := (upper_iff box proper pointsOriginal (ray time)).mpr ⟨xPositive.le, ordered, topBound⟩
  exact ⟨member, upper_inside box proper pointsOriginal (ray time) member,
    (Basic.lt_iff_zero_lt_sub _ _).mpr gap⟩

/-- A genuine outward physical component gives an explicit top-wall violation at every positive time.

The violated original box inequality rules out both old parent regions.
No coverage result or failed selector is manufactured outside its domain.
-/
theorem topRay_outward (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (fraction : Rational) (center direction : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points 1) fraction (points 2))
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) (positive : 0 < time) (outward : 0 < direction.y) :
    box.yUpper < (ray time).y ∧ ¬ box.Contains ⟨(ray time).x, (ray time).y⟩ ∧
      ¬ FaceContains points 0 (ray time) ∧ ¬ FaceContains points 1 (ray time) := by
  have height := (top_coordinates box proper pointsOriginal fraction center centerOriginal).2
  have violation : box.yUpper < (ray time).y := by
    rewrite [rayOriginal time]
    change box.yUpper < center.y + time * direction.y
    rewrite [height]
    exact (show box.yUpper = box.yUpper + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (Arithmetic.mul_pos_direct positive outward) box.yUpper)
  have outside : ¬ box.Contains ⟨(ray time).x, (ray time).y⟩ := fun inside => violation.2 inside.2.2.2
  exact ⟨violation, outside,
    fun inside => outside (upper_inside box proper pointsOriginal (ray time) inside),
    fun inside => outside (lower_inside box proper pointsOriginal (ray time) inside)⟩

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Fin
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData

/-- Read the two originally positive endpoint weights' slopes in original top, left, bottom, right slot order.

The zero slot adopts the old topRayDirection operation literally. All
other rows are finite linear readings of the SAME saved width direction;
there is no new chart or step-budget family.
-/
def boundaryRayDirection (side : Fin 4) (normalized : Point Rational) : Point Rational :=
  if side.val = 0 then topRayDirection normalized
  else if side.val = 1 then ⟨normalized.x - normalized.y, -normalized.y⟩
  else if side.val = 2 then ⟨normalized.x, normalized.x - normalized.y⟩
  else ⟨normalized.y - normalized.x, normalized.y⟩

/-- The complete four-side factory retains the old top operation and all three actual linear rows. -/
theorem boundaryRayDirection_factory (side : Fin 4) (normalized : Point Rational) :
    boundaryRayDirection side normalized =
      if side.val = 0 then topRayDirection normalized
      else if side.val = 1 then ⟨normalized.x - normalized.y, -normalized.y⟩
      else if side.val = 2 then ⟨normalized.x, normalized.x - normalized.y⟩
      else ⟨normalized.y - normalized.x, normalized.y⟩ := by rfl

/-- The old top direction cache is the exact zero-slot value of the general operation. -/
theorem boundaryRayDirection_top (normalized : Point Rational) :
    boundaryRayDirection 0 normalized = topRayDirection normalized := by rfl

/-- The closed inward half-plane in each original physical boundary-slot orientation. -/
abbrev Inward (side : Fin 4) (direction : Point Rational) : Prop :=
  if side.val = 0 then direction.y ≤ 0 else if side.val = 1 then 0 ≤ direction.x
  else if side.val = 2 then 0 ≤ direction.y else direction.x ≤ 0

/-- The strict outward half-plane in each original physical boundary-slot orientation. -/
abbrev Outward (side : Fin 4) (direction : Point Rational) : Prop :=
  if side.val = 0 then 0 < direction.y else if side.val = 1 then direction.x < 0
  else if side.val = 2 then direction.y < 0 else 0 < direction.x

/-- The selected weak original box-wall inequality, without requiring any other wall. -/
abbrev WallContains (box : Box) (side : Fin 4) (point : Point Rational) : Prop :=
  if side.val = 0 then point.y ≤ box.yUpper else if side.val = 1 then box.xLower ≤ point.x
  else if side.val = 2 then box.yLower ≤ point.y else point.x ≤ box.xUpper

/-- The actual strict violation of the original wall selected by the retained boundary slot. -/
abbrev WallViolation (box : Box) (side : Fin 4) (point : Point Rational) : Prop :=
  if side.val = 0 then box.yUpper < point.y else if side.val = 1 then point.x < box.xLower
  else if side.val = 2 then point.y < box.yLower else box.xUpper < point.x

variable (box : Box) {points : VectorData (Point Rational) 4} (pointsOriginal : points = positions box)
  (side : Fin 4) (corner : Corner Quadrilateral.disk)
  (cornerOriginal : corner = Quadrilateral.surface.incidence.corner (.boundary (Fin.cast
    Quadrilateral.cell_counts.1.symm side)))

include pointsOriginal cornerOriginal in
/-- Every actual boundary corner retains its original physical parent area, including cyclic edge positions. -/
theorem boundary_area : positionDeterminant
    (displacement (points corner.vertex) (points corner.next.vertex))
    (displacement (points corner.vertex) (points corner.previous.vertex)) = box.widthX * box.widthY := by
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [code, pointsOriginal]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change positionDeterminant
      (displacement (⟨box.xUpper, box.yUpper⟩ : Point Rational) ⟨box.xLower, box.yUpper⟩)
      (displacement (⟨box.xUpper, box.yUpper⟩ : Point Rational) ⟨box.xLower, box.yLower⟩) = _
    dsimp only [positionDeterminant, displacement, Box.widthX, Box.widthY]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xLower, box.yUpper⟩ : Point Rational) ⟨box.xLower, box.yLower⟩)
      (displacement (⟨box.xLower, box.yUpper⟩ : Point Rational) ⟨box.xUpper, box.yUpper⟩) = _
    dsimp only [positionDeterminant, displacement, Box.widthX, Box.widthY]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xLower, box.yLower⟩ : Point Rational) ⟨box.xUpper, box.yLower⟩)
      (displacement (⟨box.xLower, box.yLower⟩ : Point Rational) ⟨box.xUpper, box.yUpper⟩) = _
    dsimp only [positionDeterminant, displacement, Box.widthX, Box.widthY]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xUpper, box.yLower⟩ : Point Rational) ⟨box.xUpper, box.yUpper⟩)
      (displacement (⟨box.xUpper, box.yLower⟩ : Point Rational) ⟨box.xLower, box.yLower⟩) = _
    dsimp only [positionDeterminant, displacement, Box.widthX, Box.widthY]
    ring1

include pointsOriginal cornerOriginal in
/-- The same physical direction is reconstructed from its actual original boundary affine-basis coefficients. -/
theorem boundary_direction_value (proper : box.Proper) (direction normalized budget : Point Rational)
    (normalizedOriginal : normalized = rayDirection box direction)
    (budgetOriginal : budget = boundaryRayDirection side normalized) :
    direction =
      ⟨budget.x * ((points corner.previous.vertex).x - (points corner.vertex).x) +
          budget.y * ((points corner.next.vertex).x - (points corner.previous.vertex).x),
        budget.x * ((points corner.previous.vertex).y - (points corner.vertex).y) +
          budget.y * ((points corner.next.vertex).y - (points corner.previous.vertex).y)⟩ := by
  have xScaled : normalized.x * box.widthX = direction.x := by
    rewrite [normalizedOriginal, rayDirection_factory]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct proper.1).ne'
  have yScaled : normalized.y * box.widthY = direction.y := by
    rewrite [normalizedOriginal, rayDirection_factory]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct proper.2).ne'
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [budgetOriginal, boundaryRayDirection_factory, code, pointsOriginal]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · rewrite [topRayDirection_factory]
    apply Point.ext
    · change direction.x = (-normalized.x) * (box.xLower - box.xUpper) +
        (normalized.y - normalized.x) * (box.xLower - box.xLower)
      exact xScaled.symm.trans (by dsimp only [Box.widthX]; ring1)
    · change direction.y = (-normalized.x) * (box.yLower - box.yUpper) +
        (normalized.y - normalized.x) * (box.yUpper - box.yLower)
      exact yScaled.symm.trans (by dsimp only [Box.widthY]; ring1)
  · apply Point.ext
    · change direction.x = (normalized.x - normalized.y) * (box.xUpper - box.xLower) +
        (-normalized.y) * (box.xLower - box.xUpper)
      exact xScaled.symm.trans (by dsimp only [Box.widthX]; ring1)
    · change direction.y = (normalized.x - normalized.y) * (box.yUpper - box.yUpper) +
        (-normalized.y) * (box.yLower - box.yUpper)
      exact yScaled.symm.trans (by dsimp only [Box.widthY]; ring1)
  · apply Point.ext
    · change direction.x = normalized.x * (box.xUpper - box.xLower) +
        (normalized.x - normalized.y) * (box.xUpper - box.xUpper)
      exact xScaled.symm.trans (by dsimp only [Box.widthX]; ring1)
    · change direction.y = normalized.x * (box.yUpper - box.yLower) +
        (normalized.x - normalized.y) * (box.yLower - box.yUpper)
      exact yScaled.symm.trans (by dsimp only [Box.widthY]; ring1)
  · apply Point.ext
    · change direction.x = (normalized.y - normalized.x) * (box.xLower - box.xUpper) +
        normalized.y * (box.xUpper - box.xLower)
      exact xScaled.symm.trans (by dsimp only [Box.widthX]; ring1)
    · change direction.y = (normalized.y - normalized.x) * (box.yLower - box.yLower) +
        normalized.y * (box.yUpper - box.yLower)
      exact yScaled.symm.trans (by dsimp only [Box.widthY]; ring1)

include pointsOriginal cornerOriginal in
/-- The actual physical inward determinant has the original area times its genuine normalized normal slope. -/
theorem boundary_direction_gate (proper : box.Proper) (direction normalized budget : Point Rational)
    (normalizedOriginal : normalized = rayDirection box direction)
    (budgetOriginal : budget = boundaryRayDirection side normalized) :
    positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction =
      (budget.x - budget.y) * (box.widthX * box.widthY) := by
  have actual := boundary_direction_value box pointsOriginal side corner cornerOriginal proper
    direction normalized budget normalizedOriginal budgetOriginal
  have bilinear : positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction =
      (budget.x - budget.y) * positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex))
        (displacement (points corner.vertex) (points corner.previous.vertex)) := by
    rewrite [actual]
    dsimp only [positionDeterminant, displacement]
    ring1
  exact bilinear.trans (congrArg (fun area : Rational => (budget.x - budget.y) * area)
    (boundary_area box pointsOriginal side corner cornerOriginal))

include pointsOriginal cornerOriginal in
/-- The three actual original boundary-parent coefficients read the unchanged physical affine ray exactly. -/
theorem boundaryRay_weights (proper : box.Proper) (fraction : Rational)
    (center direction normalized budget : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points corner.vertex)
      fraction (points corner.next.vertex))
    (normalizedOriginal : normalized = rayDirection box direction)
    (budgetOriginal : budget = boundaryRayDirection side normalized) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) :
    Affine.affineCombinationThree (1 - fraction - time * budget.x) (points corner.vertex)
      (fraction + time * budget.y) (points corner.next.vertex)
      (time * (budget.x - budget.y)) (points corner.previous.vertex) = ray time := by
  have actual := boundary_direction_value box pointsOriginal side corner cornerOriginal proper
    direction normalized budget normalizedOriginal budgetOriginal
  rewrite [rayOriginal time, centerOriginal, actual]
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1

private theorem weak_wall {first last span : Rational} (positive : 0 < span) :
    0 ≤ (first - last) * span ↔ last ≤ first := by
  constructor
  · intro product
    have difference : 0 ≤ first - last := Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * span = 0 by ring1).trans_le product) positive
    exact Arithmetic.le_of_sub_nonneg_direct difference
  · intro ordered
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct ordered) positive.le

private theorem strict_wall {first last span : Rational} (positive : 0 < span) :
    (first - last) * span < 0 ↔ first < last := by
  constructor
  · intro product
    have difference : first - last < 0 := Arithmetic.lt_of_mul_lt_mul_right_direct
      (product.trans_eq (show (0 : Rational) = 0 * span by ring1)) positive
    exact Arithmetic.lt_of_sub_neg_direct difference
  · intro ordered
    exact (Arithmetic.mul_lt_mul_of_pos_right_direct (Arithmetic.sub_neg_direct ordered) positive).trans_eq (by
      ring1)

include pointsOriginal cornerOriginal in
private theorem direction_gate_value (direction : Point Rational) :
    positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction =
      if side.val = 0 then (0 - direction.y) * box.widthX
      else if side.val = 1 then (direction.x - 0) * box.widthY
      else if side.val = 2 then (direction.y - 0) * box.widthX
      else (0 - direction.x) * box.widthY := by
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [code, pointsOriginal]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change positionDeterminant
      (displacement (⟨box.xUpper, box.yUpper⟩ : Point Rational) ⟨box.xLower, box.yUpper⟩) direction =
        (0 - direction.y) * box.widthX
    dsimp only [positionDeterminant, displacement, Box.widthX]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xLower, box.yUpper⟩ : Point Rational) ⟨box.xLower, box.yLower⟩) direction =
        (direction.x - 0) * box.widthY
    dsimp only [positionDeterminant, displacement, Box.widthY]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xLower, box.yLower⟩ : Point Rational) ⟨box.xUpper, box.yLower⟩) direction =
        (direction.y - 0) * box.widthX
    dsimp only [positionDeterminant, displacement, Box.widthX]
    ring1
  · change positionDeterminant
      (displacement (⟨box.xUpper, box.yLower⟩ : Point Rational) ⟨box.xUpper, box.yUpper⟩) direction =
        (0 - direction.x) * box.widthY
    dsimp only [positionDeterminant, displacement, Box.widthY]
    ring1

include pointsOriginal cornerOriginal in
/-- The original weak physical component condition is exactly the actual oriented boundary determinant condition. -/
theorem boundary_inward_gate (proper : box.Proper) (direction : Point Rational) :
    (0 ≤ positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction) ↔
      Inward side direction := by
  rewrite [direction_gate_value box pointsOriginal side corner cornerOriginal direction]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · exact weak_wall (Arithmetic.sub_pos_direct proper.1)
  · exact weak_wall (Arithmetic.sub_pos_direct proper.2)
  · exact weak_wall (Arithmetic.sub_pos_direct proper.1)
  · exact weak_wall (Arithmetic.sub_pos_direct proper.2)

include pointsOriginal cornerOriginal in
/-- The original strict outward component condition is exactly the negative actual boundary determinant. -/
theorem boundary_outward_gate (proper : box.Proper) (direction : Point Rational) :
    (positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction < 0) ↔
      Outward side direction := by
  rewrite [direction_gate_value box pointsOriginal side corner cornerOriginal direction]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · exact strict_wall (Arithmetic.sub_pos_direct proper.1)
  · exact strict_wall (Arithmetic.sub_pos_direct proper.2)
  · exact strict_wall (Arithmetic.sub_pos_direct proper.1)
  · exact strict_wall (Arithmetic.sub_pos_direct proper.2)

include pointsOriginal cornerOriginal in
/-- The actual boundary determinant reads the corresponding original weak box-wall inequality. -/
theorem boundary_wall_gate (proper : box.Proper) (point : Point Rational) :
    (0 ≤ positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex))
      (displacement (points corner.vertex) point)) ↔ WallContains box side point := by
  rewrite [direction_gate_value box pointsOriginal side corner cornerOriginal]
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [code, pointsOriginal]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change (0 ≤ (0 - (point.y - box.yUpper)) * box.widthX) ↔ point.y ≤ box.yUpper
    rewrite [show 0 - (point.y - box.yUpper) = box.yUpper - point.y by ring1]
    exact weak_wall (Arithmetic.sub_pos_direct proper.1)
  · change (0 ≤ ((point.x - box.xLower) - 0) * box.widthY) ↔ box.xLower ≤ point.x
    rewrite [show (point.x - box.xLower) - 0 = point.x - box.xLower by ring1]
    exact weak_wall (Arithmetic.sub_pos_direct proper.2)
  · change (0 ≤ ((point.y - box.yLower) - 0) * box.widthX) ↔ box.yLower ≤ point.y
    rewrite [show (point.y - box.yLower) - 0 = point.y - box.yLower by ring1]
    exact weak_wall (Arithmetic.sub_pos_direct proper.1)
  · change (0 ≤ (0 - (point.x - box.xUpper)) * box.widthY) ↔ point.x ≤ box.xUpper
    rewrite [show 0 - (point.x - box.xUpper) = box.xUpper - point.x by ring1]
    exact weak_wall (Arithmetic.sub_pos_direct proper.2)

include pointsOriginal cornerOriginal in
/-- A negative actual boundary determinant retains the strict violated original physical wall. -/
theorem boundary_wall_violation (proper : box.Proper) (point : Point Rational) :
    (positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex))
      (displacement (points corner.vertex) point) < 0) ↔ WallViolation box side point := by
  rewrite [direction_gate_value box pointsOriginal side corner cornerOriginal]
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [code, pointsOriginal]
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change (0 - (point.y - box.yUpper)) * box.widthX < 0 ↔ box.yUpper < point.y
    rewrite [show 0 - (point.y - box.yUpper) = box.yUpper - point.y by ring1]
    exact strict_wall (Arithmetic.sub_pos_direct proper.1)
  · change ((point.x - box.xLower) - 0) * box.widthY < 0 ↔ point.x < box.xLower
    rewrite [show (point.x - box.xLower) - 0 = point.x - box.xLower by ring1]
    exact strict_wall (Arithmetic.sub_pos_direct proper.2)
  · change ((point.y - box.yLower) - 0) * box.widthX < 0 ↔ point.y < box.yLower
    rewrite [show (point.y - box.yLower) - 0 = point.y - box.yLower by ring1]
    exact strict_wall (Arithmetic.sub_pos_direct proper.1)
  · change (0 - (point.x - box.xUpper)) * box.widthY < 0 ↔ box.xUpper < point.x
    rewrite [show 0 - (point.x - box.xUpper) = box.xUpper - point.x by ring1]
    exact strict_wall (Arithmetic.sub_pos_direct proper.2)

/-- Every retained original box member satisfies the wall selected by the unchanged boundary slot. -/
theorem wall_of_contains (point : Point Rational) (inside : box.Contains ⟨point.x, point.y⟩) :
    WallContains box side point := by
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · exact inside.2.2.2
  · exact inside.1
  · exact inside.2.2.1
  · exact inside.2.1

include pointsOriginal cornerOriginal in
/-- The same retained boundary interpolation has its exact original normalized endpoint coordinates. -/
theorem boundary_coordinates (proper : box.Proper) (fraction : Rational) (center : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points corner.vertex)
      fraction (points corner.next.vertex)) :
    normalize box center = if side.val = 0 then ⟨1 - fraction, 1⟩
      else if side.val = 1 then ⟨0, 1 - fraction⟩ else if side.val = 2 then ⟨fraction, 0⟩
      else ⟨1, fraction⟩ := by
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  rewrite [centerOriginal, code, pointsOriginal]
  have xCancel := Fraction.Field.mul_inv_cancel box.widthX (Arithmetic.sub_pos_direct proper.1).ne'
  have yCancel := Fraction.Field.mul_inv_cancel box.widthY (Arithmetic.sub_pos_direct proper.2).ne'
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · apply Point.ext
    · change (((1 - fraction) * box.xUpper + fraction * box.xLower) - box.xLower) * box.widthX⁻¹ = (1 - fraction)
      calc
        _ = (1 - fraction) * (box.widthX * box.widthX⁻¹) := by dsimp only [Box.widthX]; ring1
        _ = (1 - fraction) := by rewrite [xCancel]; ring1
    · change (((1 - fraction) * box.yUpper + fraction * box.yUpper) - box.yLower) * box.widthY⁻¹ = 1
      calc
        _ = 1 * (box.widthY * box.widthY⁻¹) := by dsimp only [Box.widthY]; ring1
        _ = 1 := by rewrite [yCancel]; ring1
  · apply Point.ext
    · change (((1 - fraction) * box.xLower + fraction * box.xLower) - box.xLower) * box.widthX⁻¹ = 0
      calc
        _ = 0 * (box.widthX * box.widthX⁻¹) := by dsimp only [Box.widthX]; ring1
        _ = 0 := by rewrite [xCancel]; ring1
    · change (((1 - fraction) * box.yUpper + fraction * box.yLower) - box.yLower) * box.widthY⁻¹ = (1 - fraction)
      calc
        _ = (1 - fraction) * (box.widthY * box.widthY⁻¹) := by dsimp only [Box.widthY]; ring1
        _ = (1 - fraction) := by rewrite [yCancel]; ring1
  · apply Point.ext
    · change (((1 - fraction) * box.xLower + fraction * box.xUpper) - box.xLower) * box.widthX⁻¹ = fraction
      calc
        _ = fraction * (box.widthX * box.widthX⁻¹) := by dsimp only [Box.widthX]; ring1
        _ = fraction := by rewrite [xCancel]; ring1
    · change (((1 - fraction) * box.yLower + fraction * box.yLower) - box.yLower) * box.widthY⁻¹ = 0
      calc
        _ = 0 * (box.widthY * box.widthY⁻¹) := by dsimp only [Box.widthY]; ring1
        _ = 0 := by rewrite [yCancel]; ring1
  · apply Point.ext
    · change (((1 - fraction) * box.xUpper + fraction * box.xUpper) - box.xLower) * box.widthX⁻¹ = 1
      calc
        _ = 1 * (box.widthX * box.widthX⁻¹) := by dsimp only [Box.widthX]; ring1
        _ = 1 := by rewrite [xCancel]; ring1
    · change (((1 - fraction) * box.yLower + fraction * box.yUpper) - box.yLower) * box.widthY⁻¹ = fraction
      calc
        _ = fraction * (box.widthY * box.widthY⁻¹) := by dsimp only [Box.widthY]; ring1
        _ = fraction := by rewrite [yCancel]; ring1

include pointsOriginal cornerOriginal in
/-- The same short inward ray belongs to the actual original parent selected by its boundary occurrence.

Both endpoint weights remain strictly positive at the original radius.
The actual inward determinant supplies the third nonnegative weight;
the strict shared-diagonal gap identifies this parent independently of
any coverage selection. Tangent and zero directions are included.
-/
theorem boundaryRay_domain (proper : box.Proper) (fraction : Rational) (positive : 0 < fraction)
    (below : fraction < 1) (center direction normalized budget : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points corner.vertex)
      fraction (points corner.next.vertex))
    (normalizedOriginal : normalized = rayDirection box direction)
    (budgetOriginal : budget = boundaryRayDirection side normalized) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ diagonalRayRadius fraction budget)
    (inward : Inward side direction) :
    FaceContains points corner.face (ray time) ∧ box.Contains ⟨(ray time).x, (ray time).y⟩ ∧
      (if corner.face.val = 0 then (normalize box (ray time)).x < (normalize box (ray time)).y
       else (normalize box (ray time)).y < (normalize box (ray time)).x) := by
  have bounds := diagonalRay_bounds fraction positive below budget time nonnegative bounded
  have first : 0 < 1 - fraction - time * budget.x :=
    (Arithmetic.sub_pos_direct bounds.2.1).trans_eq (by ring1)
  have second : 0 < fraction + time * budget.y := bounds.2.2.1
  have areaPositive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1)
    (Arithmetic.sub_pos_direct proper.2)
  have gate := (boundary_inward_gate box pointsOriginal side corner cornerOriginal proper direction).mpr inward
  rewrite [boundary_direction_gate box pointsOriginal side corner cornerOriginal proper direction normalized
    budget normalizedOriginal budgetOriginal] at gate
  have normal : 0 ≤ budget.x - budget.y := Arithmetic.le_of_mul_le_mul_right_direct
    ((show (0 : Rational) * (box.widthX * box.widthY) = 0 by ring1).trans_le gate) areaPositive
  have cyclic : LiesOnTriangle (ray time) (points corner.vertex) (points corner.next.vertex)
      (points corner.previous.vertex) :=
    LiesOnTriangle.ofWeights _ _ _ _ (1 - fraction - time * budget.x) (fraction + time * budget.y)
      (time * (budget.x - budget.y)) first.le second.le
      (Arithmetic.mul_nonneg_direct nonnegative normal) (by ring1)
      (boundaryRay_weights box pointsOriginal side corner cornerOriginal proper fraction center direction
        normalized budget centerOriginal normalizedOriginal budgetOriginal ray rayOriginal time)
  have code := cornerOriginal.trans (Quadrilateral.boundary_corner side)
  have member : FaceContains points corner.face (ray time) := by
    rewrite [code] at cyclic ⊢
    rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
    · exact cyclic.rotate.rotate
    · exact cyclic.rotate
    · exact cyclic
    · exact cyclic.rotate.rotate
  have inside : box.Contains ⟨(ray time).x, (ray time).y⟩ := by
    rewrite [code] at member
    rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
    · exact upper_inside box proper pointsOriginal _ member
    · exact upper_inside box proper pointsOriginal _ member
    · exact lower_inside box proper pointsOriginal _ member
    · exact lower_inside box proper pointsOriginal _ member
  refine ⟨member, inside, ?_⟩
  have reading := normalize_ray box center direction normalized normalizedOriginal ray rayOriginal time
  rewrite [boundary_coordinates box pointsOriginal side corner cornerOriginal proper fraction center
    centerOriginal] at reading
  have x := congrArg (fun point : Point Rational => point.x) reading
  have y := congrArg (fun point : Point Rational => point.y) reading
  rewrite [code]
  rewrite [budgetOriginal, boundaryRayDirection_factory] at first second
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · change (normalize box (ray time)).x < (normalize box (ray time)).y
    change 0 < fraction + time * (normalized.y - normalized.x) at second
    change (normalize box (ray time)).x = 1 - fraction + time * normalized.x at x
    change (normalize box (ray time)).y = 1 + time * normalized.y at y
    apply Arithmetic.lt_of_sub_pos_direct
    exact second.trans_eq (by rewrite [x, y]; ring1)
  · change (normalize box (ray time)).x < (normalize box (ray time)).y
    change 0 < 1 - fraction - time * (normalized.x - normalized.y) at first
    change (normalize box (ray time)).x = 0 + time * normalized.x at x
    change (normalize box (ray time)).y = 1 - fraction + time * normalized.y at y
    apply Arithmetic.lt_of_sub_pos_direct
    exact first.trans_eq (by rewrite [x, y]; ring1)
  · change (normalize box (ray time)).y < (normalize box (ray time)).x
    change 0 < fraction + time * (normalized.x - normalized.y) at second
    change (normalize box (ray time)).x = fraction + time * normalized.x at x
    change (normalize box (ray time)).y = 0 + time * normalized.y at y
    apply Arithmetic.lt_of_sub_pos_direct
    exact second.trans_eq (by rewrite [x, y]; ring1)
  · change (normalize box (ray time)).y < (normalize box (ray time)).x
    change 0 < 1 - fraction - time * (normalized.y - normalized.x) at first
    change (normalize box (ray time)).x = 1 + time * normalized.x at x
    change (normalize box (ray time)).y = fraction + time * normalized.y at y
    apply Arithmetic.lt_of_sub_pos_direct
    exact first.trans_eq (by rewrite [x, y]; ring1)

/-- The original boundary ray's signed wall value is its actual direction gate times the same parameter. -/
theorem boundaryRay_gate (fraction : Rational) (center direction : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points corner.vertex)
      fraction (points corner.next.vertex)) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) :
    positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex))
      (displacement (points corner.vertex) (ray time)) =
        time * positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex)) direction := by
  rewrite [rayOriginal time, centerOriginal]
  dsimp only [positionDeterminant, displacement, Affine.affineCombination]
  ring1

include pointsOriginal cornerOriginal in
/-- Every positive-time outward ray violates its original wall and both physical parent regions.

This is an obstruction to the physical and native region, separate from
the globally defined affine rational map's denominator domain.
-/
theorem boundaryRay_outward (proper : box.Proper) (fraction : Rational) (center direction : Point Rational)
    (centerOriginal : center = Affine.affineCombination (1 - fraction) (points corner.vertex)
      fraction (points corner.next.vertex)) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨center.x + time * direction.x, center.y + time * direction.y⟩)
    (time : Rational) (positive : 0 < time) (outward : Outward side direction) :
    WallViolation box side (ray time) ∧ ¬ box.Contains ⟨(ray time).x, (ray time).y⟩ ∧
      ¬ FaceContains points 0 (ray time) ∧ ¬ FaceContains points 1 (ray time) := by
  have gate := (boundary_outward_gate box pointsOriginal side corner cornerOriginal proper direction).mpr outward
  have violation : positionDeterminant (displacement (points corner.vertex) (points corner.next.vertex))
      (displacement (points corner.vertex) (ray time)) < 0 := by
    rewrite [boundaryRay_gate corner fraction center direction centerOriginal
      ray rayOriginal time]
    exact (Arithmetic.mul_lt_mul_of_pos_left_direct positive gate).trans_eq (by ring1)
  have outside : ¬ box.Contains ⟨(ray time).x, (ray time).y⟩ := by
    intro inside
    have wall := wall_of_contains box side (ray time) inside
    exact violation.2 ((boundary_wall_gate box pointsOriginal side corner cornerOriginal proper (ray time)).mpr wall)
  exact ⟨(boundary_wall_violation box pointsOriginal side corner cornerOriginal proper (ray time)).mp violation,
    outside, fun inside => outside (upper_inside box proper pointsOriginal _ inside),
    fun inside => outside (lower_inside box proper pointsOriginal _ inside)⟩

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Data renaming Vector → VectorData

/-- The original diagonal's physical determinant is the positive width product times its saved direction difference.

The original rectangle vertices and normalized direction are retained
through their constructor equations. Both actual nonzero widths pay the
coordinate divisions; no region, tangent-cone or sign premise is supplied.
-/
theorem diagonalRay_determinant (box : Box) (proper : box.Proper) {points : VectorData (Point Rational) 4}
    (pointsOriginal : points = positions box) (direction normalized : Point Rational)
    (normalizedOriginal : normalized = rayDirection box direction) :
    positionDeterminant (displacement (points 0) (points 1)) direction =
      (box.widthX * box.widthY) * (normalized.y - normalized.x) := by
  have original := normalizedOriginal.trans (rayDirection_factory box direction)
  have x := congrArg Point.x original
  have y := congrArg Point.y original
  have xRestored : normalized.x * box.widthX = direction.x :=
    (congrArg (fun value : Rational => value * box.widthX) x).trans
      (Fraction.Field.div_mul_cancel_of_ne direction.x box.widthX (Arithmetic.sub_pos_direct proper.1).ne')
  have yRestored : normalized.y * box.widthY = direction.y :=
    (congrArg (fun value : Rational => value * box.widthY) y).trans
      (Fraction.Field.div_mul_cancel_of_ne direction.y box.widthY (Arithmetic.sub_pos_direct proper.2).ne')
  have axis : positionDeterminant (displacement (points 0) (points 1)) direction =
      box.widthX * direction.y - box.widthY * direction.x := by
    rewrite [pointsOriginal]
    change (box.xUpper - box.xLower) * direction.y - direction.x * (box.yUpper - box.yLower) = _
    change box.widthX * direction.y - direction.x * box.widthY = _
    ring1
  rewrite [axis, ← xRestored, ← yRestored]
  ring1

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle

end
