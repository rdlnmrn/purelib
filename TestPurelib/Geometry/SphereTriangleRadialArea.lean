module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Area

/-! # Original triangle contraction area regression -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

namespace TestPurelib.Geometry.SphereTriangleRadialArea

/-- The arbitrary rectangle law retains all four actual quadrant maps. -/
example (quarter : Quadrant) (a b c d : Rational) :
    Basic.polygonDoubleSignedArea (rectangleVertices quarter a b c d) = (a + b) * (b - a) * (d - c) :=
  rectangle_double_signed_area quarter a b c d

/-- The same law includes a collapsed center edge. -/
example (quarter : Quadrant) :
    Basic.polygonDoubleSignedArea (rectangleVertices quarter 0 1 0 1) = 1 := by
  rw [rectangle_double_signed_area]
  decide

/-- A lower-endpoint tag retains its nonzero area discrepancy. -/
example (quarter : Quadrant) :
    Basic.polygonSignedArea (rectangleVertices quarter 0 1 0 1) - (0 : Rational) * (1 - 0) * (1 - 0) =
      1 / 2 := by
  rw [rectangle_area_tag_discrepancy]
  decide

end TestPurelib.Geometry.SphereTriangleRadialArea
