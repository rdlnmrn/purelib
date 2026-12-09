module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideArea
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FaceCut
import Purelib.Data.List.Map
import Purelib.Geometry.Triangles.SignedArea

/-! # Clipped area with original boundary occurrences

A clipped cell can retain sides of the original triangle on the box boundary.
The original boundary contribution and the exposed side banks both enter its area.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The cell area is the original boundary fold plus the four exposed side folds.

The same filtered incidence supplies both terms and their original corner indices.
No boundary-avoidance or nondegeneracy condition is imposed on the triangle.
-/
theorem FilteredIncidence.cellArea_eq_boundary_add_sideArea {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    cellArea box original =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
        (work.boundarySides.map (edge cornerIndex)) + work.sideArea := by
  have area := work.cellArea_eq_boundary proper
  rw [Map.map_append, CoordinateBoundary.edgeSum_append, work.exposed_eq_sideArea proper] at area
  exact area

/-- The original corner cut has the signed fold of both surviving occurrence banks.

All four original box corners must lie on the original face. The fold retains
boundary and exposed occurrences in their original order, including ties and
zero-area leaves; the two implications distinguish the original orientations.
-/
theorem FilteredIncidence.contained_original_signed_cut {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (boundary : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar boundary (cornerSidePoint box boundary (boxLineSequence box face).leaves)
    (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box boundary cut (work.boundarySides ++ work.exposedSides) =
        if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box boundary cut (work.boundarySides ++ work.exposedSides) =
        if boundary.val = 0 ∨ boundary.val = 1 then -1 else 1) := by
  have signed := (work.original_signed_cut proper corners boundary accuracy positive).2.2.2
  have full := work.faceSides_supportedScalarCut boundary
    (sideScalar boundary (cornerSidePoint box boundary (boxLineSequence box face).leaves))
  rw [work.faceSides_eq_nonzero_cut boundary] at full
  rw [full] at signed
  exact signed

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
