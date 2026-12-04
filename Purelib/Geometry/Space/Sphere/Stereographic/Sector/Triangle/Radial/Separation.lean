module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
public import Purelib.Geometry.Rational.Box.Separation

/-!
# Separation of original radial triangle images

The retained rational inverse identifies noncollapsed parameters of the
original triangle contraction. Interior-separated parameter boxes therefore
cannot have a common image of two strict interior points away from the center.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)

/-- Equal original triangle images with nonzero scales have equal parameters.

Both coordinates are read through the original retained rational inverse;
the collapsed center is excluded by the supplied scale evidence.
-/
theorem parameterize_injective_nonzero (index : Quadrant) (firstScale firstTime lastScale lastTime : Rational)
    (firstNonzero : firstScale ≠ 0) (lastNonzero : lastScale ≠ 0)
    (same : parameterize index firstScale firstTime = parameterize index lastScale lastTime) :
    firstScale = lastScale ∧ firstTime = lastTime := by
  have parameters := congrArg (coordinates index) same
  rw [coordinates_parameterize index firstScale firstTime firstNonzero,
    coordinates_parameterize index lastScale lastTime lastNonzero] at parameters
  exact ⟨congrArg Point.x parameters, congrArg Point.y parameters⟩

/-- Strict points of interior-separated boxes have distinct noncollapsed original triangle images.

The supplied parameters remain in their original boxes. The conclusion
allows shared box boundaries and makes no assertion at the collapsed center.
-/
theorem strict_images_ne (index : Quadrant) (first last : Box) (separated : first.InteriorSeparated last)
    (firstPoint lastPoint : Canonical) (firstInside : first.StrictContains firstPoint)
    (lastInside : last.StrictContains lastPoint) (firstNonzero : firstPoint.re ≠ 0)
    (lastNonzero : lastPoint.re ≠ 0) :
    parameterize index firstPoint.re firstPoint.im ≠ parameterize index lastPoint.re lastPoint.im := by
  intro same
  have coordinates := parameterize_injective_nonzero index _ _ _ _ firstNonzero lastNonzero same
  rcases separated with left | right | below | above
  · exact (not_le_of_gt (firstInside.2.1.trans_le left)) (lastInside.1.le.trans_eq coordinates.1.symm)
  · exact (not_le_of_gt (lastInside.2.1.trans_le right)) (firstInside.1.le.trans_eq coordinates.1)
  · exact (not_le_of_gt (firstInside.2.2.2.trans_le below)) (lastInside.2.2.1.le.trans_eq coordinates.2.symm)
  · exact (not_le_of_gt (lastInside.2.2.2.trans_le above)) (firstInside.2.2.1.le.trans_eq coordinates.2)

/-- Separated unit-box refinements have disjoint images of their strict parameter interiors.

Strict interior points have positive scale because the original boxes refine
the unit box. This derives the noncollapsed condition from the box geometry.
-/
theorem strict_images_ne_of_unit (index : Quadrant) (first last : Box)
    (firstUnit : first.Refines Box.unit) (lastUnit : last.Refines Box.unit)
    (separated : first.InteriorSeparated last) (firstPoint lastPoint : Canonical)
    (firstInside : first.StrictContains firstPoint) (lastInside : last.StrictContains lastPoint) :
    parameterize index firstPoint.re firstPoint.im ≠ parameterize index lastPoint.re lastPoint.im := by
  have firstPositive : 0 < firstPoint.re := firstUnit.1.trans_lt firstInside.1
  have lastPositive : 0 < lastPoint.re := lastUnit.1.trans_lt lastInside.1
  exact strict_images_ne index first last separated firstPoint lastPoint firstInside lastInside
    firstPositive.ne' lastPositive.ne'

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
