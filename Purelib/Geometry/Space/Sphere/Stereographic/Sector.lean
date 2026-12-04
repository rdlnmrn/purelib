module

public import Purelib.Geometry.Space.Sphere.Stereographic.Coverage
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original closed stereographic disk sectors

Four actual closed coordinate quadrants restrict the original chart disk.
The retained sector selector, common axes and scalar homotopy law use the same
original chart point and squared-radius expression. No polar inverse or
zero-excluding winding premise is part of this region construction.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)

/-- An original closed chart sector retains the original disk condition and its actual quadrant comparisons. -/
@[expose] def Contains (index : Quadrant) (point : Point Rational) : Prop :=
  InDisk point ∧ Quadrant.Contains index point

/-- Decide the same original disk and quadrant conditions by exact rational comparison. -/
instance containsDecidable (index : Quadrant) (point : Point Rational) : Decidable (Contains index point) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Select an actual original closed sector for the supplied original chart-disk point. -/
@[expose] def select (point : Point Rational) (disk : InDisk point) : { index : Quadrant // Contains index point } :=
  let selected := Quadrant.select point
  ⟨selected.val, disk, selected.property⟩

/-- The actual original chart center belongs to each of its four closed disk sectors. -/
theorem contains_origin (index : Quadrant) : Contains index (⟨0, 0⟩ : Point Rational) := by
  constructor
  · change radiusSquared.eval (Point.environment (⟨0, 0⟩ : Point Rational)) ≤ 1
    rewrite [radiusSquared_eval]
    decide
  · exact Quadrant.contains_origin index

/-- Both inverse-rotated coordinates of an original closed sector point lie in the unit interval.

The original disk bound supplies the upper bounds through its squared radius,
and the original quadrant membership supplies the lower bounds. This includes
the common axes and all four quadrant indices.
-/
theorem unrotate_unit_bounds (index : Quadrant) (point : Point Rational) (inside : Contains index point) :
    0 ≤ (Quadrant.unrotate index point).x ∧ (Quadrant.unrotate index point).x ≤ 1 ∧
      0 ≤ (Quadrant.unrotate index point).y ∧ (Quadrant.unrotate index point).y ≤ 1 := by
  let rotated := Quadrant.unrotate index point
  have disk : rotated.x * rotated.x + rotated.y * rotated.y ≤ 1 := by
    dsimp only [rotated]
    rewrite [Quadrant.unrotate_radius]
    have original := inside.1
    rewrite [InDisk, radiusSquared_eval] at original
    exact original
  have first := Arithmetic.sq_nonneg_direct rotated.x
  have second := Arithmetic.sq_nonneg_direct rotated.y
  rewrite [pow_two] at first second
  have boundFirst := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (rotated.x * rotated.x)) second
  have boundSecond := Arithmetic.add_le_add_direct first (Fraction.Order.Basic.le_refl (rotated.y * rotated.y))
  have firstZero : rotated.x * rotated.x + 0 = rotated.x * rotated.x := by ring1
  have secondZero : (0 : Rational) + rotated.y * rotated.y = rotated.y * rotated.y := by ring1
  rewrite [firstZero] at boundFirst
  rewrite [secondZero] at boundSecond
  have upperFirst : rotated.x ≤ 1 := by
    apply Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1)
    rewrite [pow_two, pow_two, Fraction.Field.one_mul]
    exact boundFirst.trans disk
  have upperSecond : rotated.y ≤ 1 := by
    apply Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1)
    rewrite [pow_two, pow_two, Fraction.Field.one_mul]
    exact boundSecond.trans disk
  exact ⟨inside.2.1, upperFirst, inside.2.2, upperSecond⟩

/-- Scalar contraction through the original chart center preserves the same actual closed disk sector.

The coordinate signs follow their original quadrant law. The actual squared
radius scales by the supplied scalar square, which is at most one on the
retained interval. The center and terminal point are included, without a
radial-coordinate inverse or winding certificate.
-/
theorem contains_scale (index : Quadrant) (point : Point Rational) (contains : Contains index point)
    (factor : Rational) (lower : 0 ≤ factor) (upper : factor ≤ 1) :
    Contains index (Point.Vector.scale factor point) := by
  constructor
  · have disk := contains.1
    change radiusSquared.eval (Point.environment point) ≤ 1 at disk
    rewrite [radiusSquared_eval] at disk
    have first := Arithmetic.sq_nonneg_direct point.x
    have second := Arithmetic.sq_nonneg_direct point.y
    rewrite [pow_two] at first second
    have nonnegative : 0 ≤ point.x * point.x + point.y * point.y := by
      have added := Arithmetic.add_le_add_direct first second
      have zero : (0 : Rational) + 0 = 0 := by ring1
      rewrite [zero] at added
      exact added
    have square : factor * factor ≤ 1 := by
      have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct upper lower
      have one : (1 : Rational) * factor = factor := by ring1
      rewrite [one] at multiplied
      exact multiplied.trans upper
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct square nonnegative
    have one : (1 : Rational) * (point.x * point.x + point.y * point.y) =
        point.x * point.x + point.y * point.y := by ring1
    rewrite [one] at scaled
    change radiusSquared.eval (Point.environment (Point.Vector.scale factor point)) ≤ 1
    rewrite [radiusSquared_eval]
    dsimp only [Point.Vector.scale]
    have radius : (factor * point.x) * (factor * point.x) + (factor * point.y) * (factor * point.y) =
        (factor * factor) * (point.x * point.x + point.y * point.y) := by ring1
    rewrite [radius]
    exact scaled.trans disk
  · exact Quadrant.contains_scale index point contains.2 factor lower

/-- The original chart homotopy has its actual center and original-point endpoint readings. -/
theorem scale_endpoints (point : Point Rational) :
    Point.Vector.scale 0 point = ⟨0, 0⟩ ∧ Point.Vector.scale 1 point = point :=
  ⟨Point.Vector.scale_zero point, Point.Vector.scale_one point⟩

/-- Distinct actual closed chart-disk sectors intersect only on the original coordinate axes. -/
theorem intersection_axes (first second : Quadrant) (point : Point Rational) (different : first ≠ second)
    (firstContains : Contains first point) (secondContains : Contains second point) : point.x = 0 ∨ point.y = 0 :=
  Quadrant.intersection_axes first second point different firstContains.2 secondContains.2

/-- The original sector boundary consists of its actual radial axes and original unit-circle reading. -/
@[expose] def OnBoundary (index : Quadrant) (point : Point Rational) : Prop :=
  Contains index point ∧ (point.x = 0 ∨ point.y = 0 ∨ radiusSquared.eval (Point.environment point) = 1)

/-- Actual intersections of distinct original sectors retain their shared radial boundary membership. -/
theorem intersection_boundary (first second : Quadrant) (point : Point Rational) (different : first ≠ second)
    (firstContains : Contains first point) (secondContains : Contains second point) :
    OnBoundary first point ∧ OnBoundary second point := by
  have axes := intersection_axes first second point different firstContains secondContains
  have boundary : point.x = 0 ∨ point.y = 0 ∨ radiusSquared.eval (Point.environment point) = 1 := by
    rcases axes with first | second
    · exact Or.inl first
    · exact Or.inr (Or.inl second)
  exact ⟨⟨firstContains, boundary⟩, ⟨secondContains, boundary⟩⟩

/-- Every original primary sector point has the actual lower-hemisphere chart position. -/
theorem lower_position (index : Quadrant) (point : Point Rational) (contains : Contains index point) :
    (Stereographic.position point).s ≤ 0 := (disk_iff_lower point).mp contains.1

/-- Every original opposite sector point has the actual upper-hemisphere chart position. -/
theorem upper_position (index : Quadrant) (point : Point Rational) (contains : Contains index point) :
    0 ≤ (Opposite.position point).s := (Opposite.disk_iff_upper point).mp contains.1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)

/-- A strict original spherical sector has strict native disk and both strict quadrant coordinates. -/
abbrev StrictContains (index : Quadrant) (point : Point Rational) : Prop :=
  radiusSquared.eval (Point.environment point) < 1 ∧
    0 < (Quadrant.unrotate index point).x ∧ 0 < (Quadrant.unrotate index point).y

/-- Every genuine strict original sector point retains its same original closed membership. -/
theorem contains_of_strict (index : Quadrant) (point : Point Rational) (inside : StrictContains index point) :
    Contains index point := ⟨inside.1.le, inside.2.1.le, inside.2.2.le⟩

/-- Strict original sector membership excludes both original coordinate axes. -/
private theorem strict_not_axes (index : Quadrant) (point : Point Rational) (inside : StrictContains index point) :
    ¬ (point.x = 0 ∨ point.y = 0) := by
  intro axes
  rcases (Quadrant.unrotate_axes index point).mpr axes with first | last
  · exact inside.2.1.ne' first
  · exact inside.2.2.ne' last

/-- Distinct original spherical sector interiors are disjoint by their true native quadrant inequalities. -/
theorem strict_disjoint (first last : Quadrant) (point : Point Rational) (different : first ≠ last) :
    ¬ (StrictContains first point ∧ StrictContains last point) := by
  intro overlap
  have actual := Quadrant.intersection_axes first last point different
    (contains_of_strict first point overlap.1).2 (contains_of_strict last point overlap.2).2
  exact strict_not_axes first point overlap.1 actual

end Purelib.Geometry.Space.Sphere.Stereographic.Sector

end
