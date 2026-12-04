module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
public import Purelib.Geometry.Rational.Box.Basic

/-! # Axis witnesses in rectangular leaves

A coordinate crossing in an original closed rational box supplies an exact
axis point, and the original boundary grid retains a square containing it.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)

set_option genInjectivity false in
/-- An axis point in an original box, together with its original cached grid cell. -/
structure AxisLeaf (box : Box) (quarter : Quadrant) {n : Nat} (grid : BoundaryGrid n) where
  /-- The rational point on the original box and axis. -/
  point : Point Rational
  /-- The point remains in the original box. -/
  inside : box.Contains ⟨point.x, point.y⟩
  /-- Its inverse-rotated first coordinate is in the unit interval. -/
  first : 0 ≤ (Quadrant.unrotate quarter point).x ∧ (Quadrant.unrotate quarter point).x ≤ 1
  /-- Its inverse-rotated second coordinate is in the unit interval. -/
  second : 0 ≤ (Quadrant.unrotate quarter point).y ∧ (Quadrant.unrotate quarter point).y ≤ 1
  /-- The point lies on an original coordinate axis. -/
  axis : point.x = 0 ∨ point.y = 0
  /-- The selected index belongs to the original cached axis-cell table. -/
  cell_mem : quadrantSquareContaining grid.positive quarter point ∈ grid.axisCells

constructive_injectivity AxisLeaf

/-- Construct a cached axis-cell witness from a point already known to lie on an axis. -/
def AxisLeaf.ofPoint (box : Box) (quarter : Quadrant) {n : Nat} (grid : BoundaryGrid n)
    (point : Point Rational) (inside : box.Contains ⟨point.x, point.y⟩)
    (first : 0 ≤ (Quadrant.unrotate quarter point).x ∧ (Quadrant.unrotate quarter point).x ≤ 1)
    (second : 0 ≤ (Quadrant.unrotate quarter point).y ∧ (Quadrant.unrotate quarter point).y ≤ 1)
    (axis : point.x = 0 ∨ point.y = 0) : AxisLeaf box quarter grid :=
  ⟨point, inside, first, second, axis,
    grid.quadrant_axis_mem quarter _ point
      (quadrantSquareContaining_contains grid.positive quarter point first second) axis⟩

/-- The retained original cached cell contains the same axis point. -/
theorem AxisLeaf.cell_contains {box : Box} {quarter : Quadrant} {n : Nat}
    {grid : BoundaryGrid n} (witness : AxisLeaf box quarter grid) :
    QuadrantContains quarter (quadrantSquareContaining grid.positive quarter witness.point) witness.point :=
  quadrantSquareContaining_contains grid.positive quarter witness.point witness.first witness.second

/-- Clipping the first original coordinate preserves box membership when it straddles zero. -/
private theorem clip_x (box : Box) (inside outside : Point Rational)
    (insideBox : box.Contains ⟨inside.x, inside.y⟩)
    (outsideBox : box.Contains ⟨outside.x, outside.y⟩)
    (cross : outside.x ≤ 0 ∧ 0 ≤ inside.x ∨ inside.x ≤ 0 ∧ 0 ≤ outside.x) :
    box.Contains ⟨0, inside.y⟩ := by
  rcases cross with ⟨low, high⟩ | ⟨low, high⟩
  · exact ⟨outsideBox.1.trans low, high.trans insideBox.2.1, insideBox.2.2⟩
  · exact ⟨insideBox.1.trans low, high.trans outsideBox.2.1, insideBox.2.2⟩

/-- Clipping the second original coordinate preserves box membership when it straddles zero. -/
private theorem clip_y (box : Box) (inside outside : Point Rational)
    (insideBox : box.Contains ⟨inside.x, inside.y⟩)
    (outsideBox : box.Contains ⟨outside.x, outside.y⟩)
    (cross : outside.y ≤ 0 ∧ 0 ≤ inside.y ∨ inside.y ≤ 0 ∧ 0 ≤ outside.y) :
    box.Contains ⟨inside.x, 0⟩ := by
  rcases cross with ⟨low, high⟩ | ⟨low, high⟩
  · exact ⟨insideBox.1, insideBox.2.1, outsideBox.2.2.1.trans low, high.trans insideBox.2.2.2⟩
  · exact ⟨insideBox.1, insideBox.2.1, insideBox.2.2.1.trans low, high.trans outsideBox.2.2.2⟩

/-- Clip one inverse-rotated coordinate to zero, retaining the other interior coordinate. -/
@[expose] def axisClip (quarter : Quadrant) (point : Point Rational) (first : Bool) : Point Rational :=
  if first then Quadrant.rotate quarter ⟨0, (Quadrant.unrotate quarter point).y⟩
  else Quadrant.rotate quarter ⟨(Quadrant.unrotate quarter point).x, 0⟩

/-- Crossing the selected inverse coordinate puts its clipped point in the original box. -/
private theorem axisClip_inside (box : Box) (quarter : Quadrant) (inside outside : Point Rational)
    (insideBox : box.Contains ⟨inside.x, inside.y⟩)
    (outsideBox : box.Contains ⟨outside.x, outside.y⟩) (first : Bool)
    (positive : 0 ≤ if first then (Quadrant.unrotate quarter inside).x
      else (Quadrant.unrotate quarter inside).y)
    (negative : (if first then (Quadrant.unrotate quarter outside).x
      else (Quadrant.unrotate quarter outside).y) ≤ 0) :
    box.Contains ⟨(axisClip quarter inside first).x, (axisClip quarter inside first).y⟩ := by
  have positiveNeg := Arithmetic.neg_le_neg_direct positive
  have negativeNeg := Arithmetic.neg_le_neg_direct negative
  have quarters : ∀ q : Quadrant, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases quarters quarter with rfl | rfl | rfl | rfl <;> cases first <;>
    simp only [-eq_self, -iff_self, axisClip, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true),
      Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three,
      Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two, Quadrant.unrotate_three,
      neg_zero, neg_neg] at positive negative positiveNeg negativeNeg ⊢ <;>
    (first | apply clip_x box inside outside insideBox outsideBox
           | apply clip_y box inside outside insideBox outsideBox) <;>
    (first | exact Or.inl ⟨negative, positive⟩
           | exact Or.inr ⟨positiveNeg, negativeNeg⟩)

/-- The clipped point lies on an original axis. -/
private theorem axisClip_axis (quarter : Quadrant) (inside : Point Rational) (first : Bool) :
    (axisClip quarter inside first).x = 0 ∨ (axisClip quarter inside first).y = 0 := by
  have quarters : ∀ q : Quadrant, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases quarters quarter with rfl | rfl | rfl | rfl <;> cases first <;>
    simp only [-eq_self, -iff_self, axisClip, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true),
      Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three,
      neg_zero] <;>
    (first | exact Or.inl rfl | exact Or.inr rfl)

/-- Select an original cached axis cell from an actual mixed-quadrant box.

The outside point need only fail closed quadrant membership. An axis-aligned
clip of the inside point stays in the same box and its rotated unit square;
the grid index is selected from the original grid and retained axis table.
-/
def AxisLeaf.ofMixed (box : Box) (quarter : Quadrant) {n : Nat} (grid : BoundaryGrid n)
    (inside outside : Point Rational)
    (insideBox : box.Contains ⟨inside.x, inside.y⟩)
    (outsideBox : box.Contains ⟨outside.x, outside.y⟩)
    (first : 0 ≤ (Quadrant.unrotate quarter inside).x ∧ (Quadrant.unrotate quarter inside).x ≤ 1)
    (second : 0 ≤ (Quadrant.unrotate quarter inside).y ∧ (Quadrant.unrotate quarter inside).y ≤ 1)
    (outsideQuadrant : ¬ Quadrant.Contains quarter outside) : AxisLeaf box quarter grid := by
  let selected := decide (¬ 0 ≤ (Quadrant.unrotate quarter outside).x)
  have negative : (if selected then (Quadrant.unrotate quarter outside).x
      else (Quadrant.unrotate quarter outside).y) ≤ 0 := by
    by_cases missing : 0 ≤ (Quadrant.unrotate quarter outside).x
    · have other : ¬ 0 ≤ (Quadrant.unrotate quarter outside).y := fun h => outsideQuadrant ⟨missing, h⟩
      have notMissing : ¬ ¬ 0 ≤ (Quadrant.unrotate quarter outside).x := fun h => h missing
      change (if decide (¬ 0 ≤ (Quadrant.unrotate quarter outside).x) then _ else _) ≤ 0
      rw [decide_eq_false notMissing]
      exact (Arithmetic.lt_of_not_ge_direct other).le
    · change (if decide (¬ 0 ≤ (Quadrant.unrotate quarter outside).x) then _ else _) ≤ 0
      rw [decide_eq_true missing]
      exact (Arithmetic.lt_of_not_ge_direct missing).le
  have positive : 0 ≤ if selected then (Quadrant.unrotate quarter inside).x
      else (Quadrant.unrotate quarter inside).y := by
    cases selected
    · exact second.1
    · exact first.1
  have pointBox := axisClip_inside box quarter inside outside insideBox outsideBox selected positive negative
  have bounds : 0 ≤ (Quadrant.unrotate quarter (axisClip quarter inside selected)).x ∧
      (Quadrant.unrotate quarter (axisClip quarter inside selected)).x ≤ 1 ∧
      0 ≤ (Quadrant.unrotate quarter (axisClip quarter inside selected)).y ∧
      (Quadrant.unrotate quarter (axisClip quarter inside selected)).y ≤ 1 := by
    cases selected <;> simp only [-eq_self, -iff_self, axisClip, ite_eq_left rfl,
      ite_eq_right (by decide : false ≠ true), Quadrant.unrotate_rotate]
    · exact ⟨first.1, first.2, by decide, by decide⟩
    · exact ⟨by decide, by decide, second.1, second.2⟩
  exact AxisLeaf.ofPoint box quarter grid (axisClip quarter inside selected) pointBox
    ⟨bounds.1, bounds.2.1⟩ ⟨bounds.2.2.1, bounds.2.2.2⟩ (axisClip_axis quarter inside selected)

/-- The mixed witness retains the explicitly clipped original inside point. -/
theorem AxisLeaf.ofMixed_point (box : Box) (quarter : Quadrant) {n : Nat} (grid : BoundaryGrid n)
    (inside outside : Point Rational)
    (insideBox : box.Contains ⟨inside.x, inside.y⟩)
    (outsideBox : box.Contains ⟨outside.x, outside.y⟩)
    (first : 0 ≤ (Quadrant.unrotate quarter inside).x ∧ (Quadrant.unrotate quarter inside).x ≤ 1)
    (second : 0 ≤ (Quadrant.unrotate quarter inside).y ∧ (Quadrant.unrotate quarter inside).y ≤ 1)
    (outsideQuadrant : ¬ Quadrant.Contains quarter outside) :
    (AxisLeaf.ofMixed box quarter grid inside outside insideBox outsideBox first second outsideQuadrant).point =
      axisClip quarter inside (decide (¬ 0 ≤ (Quadrant.unrotate quarter outside).x)) := (rfl)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
