module

public import Purelib.Geometry.Polygons.SignedArea.Fan
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Ordered coordinate fans

The fan retains every supplied polygon occurrence, including the closing edge,
as an oriented coordinate triangle. Its signed area is the original shoelace
area even for repeated or degenerate vertices.
-/

@[expose] public section

namespace Purelib.Geometry.Polygons.SignedArea.CoordinateFan

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- Retain a Cartesian point as the same ordered rational coordinates. -/
def coordinate (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- Form the oriented coordinate triangle from the three original points. -/
def triangle (center first last : Point Rational) : CoordinateTriangle :=
  ⟨coordinate center, coordinate first, coordinate last⟩

/-- Traverse successive occurrences and close the last edge back to `first`. -/
def trianglesAux (center first current : Point Rational) : List (Point Rational) → List CoordinateTriangle
  | [] => [triangle center current first]
  | next :: rest => triangle center current next :: trianglesAux center first next rest

/-- The ordered cyclic coordinate fan of the supplied polygon and center. -/
def triangles (center : Point Rational) : List (Point Rational) → List CoordinateTriangle
  | [] => []
  | first :: rest => trianglesAux center first first rest

/-- Read the empty polygon's fan. -/
theorem triangles_nil (center : Point Rational) : triangles center [] = [] := rfl

/-- Read the first occurrence and the remaining cyclic traversal. -/
theorem triangles_cons (center first : Point Rational) (rest : List (Point Rational)) :
    triangles center (first :: rest) = trianglesAux center first first rest := rfl

/-- The closing edge retains its last and first occurrences. -/
theorem trianglesAux_nil (center first current : Point Rational) :
    trianglesAux center first current [] = [triangle center current first] := rfl

/-- A successor edge retains the consecutive occurrences and the unchanged tail. -/
theorem trianglesAux_cons (center first current next : Point Rational) (rest : List (Point Rational)) :
    trianglesAux center first current (next :: rest) =
      triangle center current next :: trianglesAux center first next rest := rfl

/-- Sum the signed coordinate areas in their retained order. -/
def areaSum : List CoordinateTriangle → Rational
  | [] => 0
  | t :: rest => coordinateTriangleArea t.first t.second t.third + areaSum rest

/-- Each retained triangle has the signed area of its three source points. -/
theorem triangle_area (a b c : Point Rational) :
    coordinateTriangleArea (triangle a b c).first (triangle a b c).second (triangle a b c).third =
      Triangles.SignedArea.triangleDoubleSignedArea a b c / 2 := by
  dsimp only [triangle, coordinate, coordinateTriangleArea,
    Triangles.SignedArea.triangleDoubleSignedArea, Plane.Point.Determinant.positionDeterminant]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The ordered coordinate fold agrees with the scalar fan traversal. -/
theorem areaSum_aux (center first current : Point Rational) (rest : List (Point Rational)) :
    areaSum (trianglesAux center first current rest) =
      Fan.fanDoubleSignedAreaAux center first current rest / 2 := by
  induction rest generalizing current with
  | nil =>
      change coordinateTriangleArea (triangle center current first).first
        (triangle center current first).second (triangle center current first).third + 0 = _
      rw [triangle_area]
      simp only [add_zero]
      rfl
  | cons next rest ih =>
      change coordinateTriangleArea (triangle center current next).first
        (triangle center current next).second (triangle center current next).third +
        areaSum (trianglesAux center first next rest) = _
      rw [triangle_area, ih]
      change _ = (Triangles.SignedArea.triangleDoubleSignedArea center current next +
        Fan.fanDoubleSignedAreaAux center first next rest) / 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The sum over exactly the retained cyclic triangles is the original polygon's signed area.

The result applies to every finite list, including empty, repeated and degenerate
polygons, and preserves the sign determined by the supplied ordering. -/
theorem signed_area (center : Point Rational) (vertices : List (Point Rational)) :
    areaSum (triangles center vertices) = Basic.polygonSignedArea vertices := by
  calc
    areaSum (triangles center vertices) = Fan.fanSignedArea center vertices := by
      cases vertices with
      | nil =>
          change (0 : Rational) = 0 / 2
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
      | cons first rest => exact areaSum_aux center first first rest
    _ = Basic.polygonSignedArea vertices := Fan.signed_area center vertices

end Purelib.Geometry.Polygons.SignedArea.CoordinateFan

end
