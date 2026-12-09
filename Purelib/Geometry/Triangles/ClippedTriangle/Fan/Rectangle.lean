module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
import Purelib.Geometry.Triangles.SignedArea

/-! # Signed area of four closed axis cuts

The rectangle owns the two perpendicular interval selections. Its signed
reading uses the actual ordered fan from the original triangle.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The four closed axis selections defining the original box. -/
@[expose] def boxCuts (box : Box) : List (ClippedTriangle.Axis × Rational × Bool) :=
  [(.x, box.xLower, false), (.x, box.xUpper, true),
    (.y, box.yLower, false), (.y, box.yUpper, true)]

/-- The signed area of the actual four-cut continuation of one original triangle. -/
@[expose] def cellArea (box : Box) (triangle : CoordinateTriangle) : Rational :=
  CoordinateFan.areaSum (continueCuts (boxCuts box) [triangle])

/-- A zero-area original triangle has zero area after the four actual cuts.

This includes repeated and collinear original vertices, without replacing the
input occurrence or its generated cut fans.
-/
theorem cellArea_zero_triangle (box : Box) (triangle : CoordinateTriangle)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    cellArea box triangle = 0 := by
  apply continueCuts_zero_area
  intro item member
  cases member with
  | head => exact zero
  | tail _ impossible => nomatch impossible

/-- A box collapsed in its first coordinate gives zero actual cut area. -/
theorem cellArea_x_collapsed (box : Box) (triangle : CoordinateTriangle)
    (collapsed : box.xLower = box.xUpper) : cellArea box triangle = 0 := by
  change CoordinateFan.areaSum (continueCuts
    ((.x, box.xUpper, true) :: [(.y, box.yLower, false), (.y, box.yUpper, true)])
    (selectedTriangles false (cutAll .x box.xLower [triangle]))) = 0
  apply ordered_nestedDiscard_zero
  change box.xUpper ≤ box.xLower
  rw [collapsed]

/-- A box collapsed in its second coordinate gives zero actual cut area. -/
theorem cellArea_y_collapsed (box : Box) (triangle : CoordinateTriangle)
    (collapsed : box.yLower = box.yUpper) : cellArea box triangle = 0 := by
  change CoordinateFan.areaSum (continueCuts
    ((.y, box.yUpper, true) :: [])
    (selectedTriangles false (cutAll .y box.yLower
      (selectedTriangles true (cutAll .x box.xUpper
        (selectedTriangles false (cutAll .x box.xLower [triangle]))))))) = 0
  apply ordered_nestedDiscard_zero
  change box.yUpper ≤ box.yLower
  rw [collapsed]

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
