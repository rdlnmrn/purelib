module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Vector.Basic

/-!
# Original quarter-circle and radial sector boundaries

The supplied finite curve bank retains its original entries. Its actual
arc coordinates, inverse parameter, closed-sector domain and meeting laws
include radial chart-center endpoints without a winding certificate.
-/

namespace TestPurelib.Geometry.SphereSectorBoundaries

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical

/-- The original finite twelve-curve bank constructs its retained line and circle coefficients once. -/
private def original : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- The adoption retains the same original finite coefficient vector. -/
private def adopted : Sector.Boundaries := Sector.Boundaries.ofCurves original.val original.property

/-- A supplied original bank keeps its literal stored curve occurrence on adoption. -/
example (index : Quadrant) (side : Fin 3) : adopted.curve index side = original.curve index side := rfl

/-- The original middle occurrence is the same actual circle coefficient owner. -/
example (index : Quadrant) : adopted.curve index 1 = Circle.circle (Sector.base index) := adopted.arc_curve index

/-- The actual quarter arc joins the same original initial and terminal axes. -/
example (index : Quadrant) : adopted.point index 1 0 = Quadrant.axis index ∧
    adopted.point index 1 1 = Quadrant.axis (Quadrant.next index) := adopted.arc_endpoints index

/-- The first actual quarter arc has its exact non-axis rational point at the original half parameter. -/
example : adopted.point 0 1 (1 / 2) = (⟨3 / 5, 4 / 5⟩ : Point Rational) := by
  rewrite [adopted.arc_coordinates, Quadrant.rotate_zero]
  apply Point.ext <;> decide

/-- That same non-axis point belongs to the actual original circle boundary of the first closed sector. -/
example : Sector.OnBoundary 0 (adopted.point 0 1 (1 / 2)) := adopted.arc_boundary 0 _ (by decide) (by decide)

/-- The actual inverse coordinate computes the original half parameter from that original circle point. -/
example : Sector.Boundaries.arcParameter 0 (⟨3 / 5, 4 / 5⟩ : Point Rational) = 1 / 2 := by decide

/-- Every original unit-circle point in its quadrant is covered by the same stored quarter arc. -/
example (index : Quadrant) (point : Point Rational)
    (radius : radiusSquared.eval (Point.environment point) = 1) (quadrant : Quadrant.Contains index point) :
    0 ≤ Sector.Boundaries.arcParameter index point ∧ Sector.Boundaries.arcParameter index point ≤ 1 ∧
      adopted.point index 1 (Sector.Boundaries.arcParameter index point) = point :=
  adopted.arc_covers index point radius quadrant

/-- The retained radial curve remains defined at the actual chart center. -/
example (index : Quadrant) : (adopted.curve index 0).denominatorAt 0 ≠ 0 := adopted.defined index 0 0

/-- Both stored radial occurrences keep their actual center and original unit-axis endpoints. -/
example (index : Quadrant) :
    (adopted.point index 0 0 = ⟨0, 0⟩ ∧ adopted.point index 0 1 = Quadrant.axis index) ∧
      (adopted.point index 2 0 = Quadrant.axis (Quadrant.next index) ∧ adopted.point index 2 1 = ⟨0, 0⟩) :=
  adopted.radial_endpoints index

/-- Adjacent same-chart sectors identify their actual stored radial points in reversed parameter order. -/
example (index : Quadrant) (parameter : Rational) :
    adopted.point index 2 parameter = adopted.point (Quadrant.next index) 0 (1 - parameter) :=
  adopted.radial_seam index parameter

/-- Every original outward radial point stays in the actual sector throughout the closed parameter interval. -/
example (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Sector.Contains index (adopted.point index 0 parameter) := adopted.radial_out_contains index parameter lower upper

/-- Every original returning radial point stays in that same actual sector throughout the closed interval. -/
example (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Sector.Contains index (adopted.point index 2 parameter) := adopted.radial_in_contains index parameter lower upper

/-- The actual rational quarter reversal takes the original half parameter to one third. -/
example : Circle.reverseQuarter (1 / 2) = 1 / 3 := by decide

/-- Reversing the actual rational quarter parameter twice recovers its same original value. -/
example (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Circle.reverseQuarter (Circle.reverseQuarter parameter) = parameter :=
  Circle.reverseQuarter_involutive parameter lower upper

/-- The actual reversed parameter belongs to the same closed quarter interval. -/
example (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    0 ≤ Circle.reverseQuarter parameter ∧ Circle.reverseQuarter parameter ≤ 1 :=
  Circle.reverseQuarter_bounds parameter lower upper

/-- The original rational sphere overlap reads precisely the reflected stored quarter arc. -/
example (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) :
    Transition.map.eval (adopted.point index 1 parameter) =
      adopted.point (Quadrant.reflected index) 1 (Circle.reverseQuarter parameter) :=
  adopted.arc_transition index parameter lower

/-- The same stored upper and lower quarter arcs agree at every actual ambient equatorial point. -/
example (index : Quadrant) (parameter : Rational) (lower : 0 ≤ parameter) :
    Opposite.position (adopted.point index 1 parameter) =
      position (adopted.point (Quadrant.reflected index) 1 (Circle.reverseQuarter parameter)) :=
  adopted.arc_equatorial_seam index parameter lower

end TestPurelib.Geometry.SphereSectorBoundaries
