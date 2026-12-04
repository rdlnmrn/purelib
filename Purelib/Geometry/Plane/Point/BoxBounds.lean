module

public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Interval.Bounds

/-!
# Box and quadrance bounds for the indexed coordinates of a Cartesian point

The existing point environment selects the same real or imaginary
coordinate used by a closed rational box and its Gaussian quadrance.
-/

public section

namespace Purelib.Geometry.Plane.Point

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Geometry.Rational (Box)

/-- A point's original indexed coordinate is bounded by its box's endpoint square bound. -/
theorem environment_sq_le_coordinateSqBound (point : Point Rational) (box : Box)
    (inside : box.Contains ⟨point.x, point.y⟩) (axis : Fin 2) :
    point.environment axis ^ 2 ≤ box.coordinateSqBound := by
  change (if axis.val = 0 then point.x else point.y) ^ 2 ≤ _
  rewrite [box.coordinateSqBound_eq_original]
  by_cases first : axis.val = 0
  · rewrite [ite_eq_left first]
    exact (Box.sq_le_endpoint_max inside.1 inside.2.1).trans (Basic.le_max_left _ _)
  · rewrite [ite_eq_right first]
    exact (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2).trans (Basic.le_max_right _ _)

/-- The same indexed coordinate difference is bounded by the full squared point displacement. -/
theorem environment_sub_sq_le_normSq (first last : Point Rational) (axis : Fin 2) :
    (first.environment axis - last.environment axis) ^ 2 ≤
      Basic.normSq ((⟨first.x, first.y⟩ : Canonical) - ⟨last.x, last.y⟩) := by
  change ((if axis.val = 0 then first.x else first.y) -
    (if axis.val = 0 then last.x else last.y)) ^ 2 ≤ _
  by_cases horizontal : axis.val = 0
  · rewrite [ite_eq_left horizontal, ite_eq_left horizontal]
    exact Coordinates.re_sub_sq_le_basic_normSq ⟨first.x, first.y⟩ ⟨last.x, last.y⟩
  · rewrite [ite_eq_right horizontal, ite_eq_right horizontal]
    exact Coordinates.im_sub_sq_le_basic_normSq ⟨first.x, first.y⟩ ⟨last.x, last.y⟩

end Purelib.Geometry.Plane.Point
