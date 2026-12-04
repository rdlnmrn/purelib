module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
import Purelib.Tactic.Ring

/-!
# Original sector dissection interiors

The radial triangle and prepared cap meet on their common chord. A strict
triangle scale excludes that chord; collapsed parameter edges remain outside
the strict-interior claim.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Curve.RationalCurve

/-- The original triangle below its chord is disjoint from the original prepared cap.

Both parameters lie in their closed unit boxes; only the triangle scale must
be strictly below one. The preparation is the cap map's original owner.
-/
theorem interiors_disjoint {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (first last : Point Rational) (firstInside : Box.unit.Contains ⟨first.x, first.y⟩)
    (lastInside : Box.unit.Contains ⟨last.x, last.y⟩) (upper : first.x < 1) :
    (Triangle.Radial.Map.ofQuadrant index).eval first ≠ (Cap.Map.ofPrepared prepared).eval last := by
  intro same
  have triangle := Triangle.Radial.Map.contains index first
    firstInside.1 firstInside.2.1 firstInside.2.2.1 firstInside.2.2.2
  have cap := Cap.Map.contains prepared last
    lastInside.1 lastInside.2.1 lastInside.2.2.1 lastInside.2.2.2
  rewrite [← same] at cap
  have chord := Cap.intersection _ _ triangle cap
  have total : (Quadrant.unrotate index ((Triangle.Radial.Map.ofQuadrant index).eval first)).x +
      (Quadrant.unrotate index ((Triangle.Radial.Map.ofQuadrant index).eval first)).y = first.x := by
    rewrite [Triangle.Radial.Map.eval, Triangle.Radial.unrotate_parameterize]
    change first.x * (1 - first.y) + first.x * first.y = first.x
    ring1
  exact upper.ne (total.symm.trans chord)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
