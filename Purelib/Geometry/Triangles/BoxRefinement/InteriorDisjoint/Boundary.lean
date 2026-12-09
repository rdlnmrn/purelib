module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
import Purelib.Geometry.Triangles.InteriorPoint.Overlap
import Purelib.Geometry.Triangles.SignedArea

/-! # Closed and strict points in refinement occurrences -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea coordinateTriangleArea_cyclic)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A closed point in one nonzero occurrence and a strict point in another identify their indices.

The two occurrences belong to the same retained refinement and have nonzero
original signed areas. The closed membership is reconstructed into weights at
its actual vertices; a shared strict point then applies the given occurrence
uniqueness, including at edges and vertices and for cyclic presentations.
-/
theorem Refinement.closed_strict_unique {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (unique : work.StrictInteriorUnique)
    (closedIndex strictIndex : Fin faces.length) (query : Point Rational)
    (closed : LiesOnTriangle query (point (faces.get closedIndex).first)
      (point (faces.get closedIndex).second) (point (faces.get closedIndex).third))
    (inside : FaceInterior (faces.get strictIndex)) (same : inside.point = query)
    (closedNonzero : coordinateTriangleArea (faces.get closedIndex).first
      (faces.get closedIndex).second (faces.get closedIndex).third ≠ 0)
    (strictNonzero : coordinateTriangleArea (faces.get strictIndex).first
      (faces.get strictIndex).second (faces.get strictIndex).third ≠ 0) :
    closedIndex = strictIndex := by
  have determinantNonzero : positionDeterminant
      (displacement (point (faces.get strictIndex).third) (point (faces.get strictIndex).first))
      (displacement (point (faces.get strictIndex).third) (point (faces.get strictIndex).second)) ≠ 0 := by
    intro zero
    apply strictNonzero
    rw [coordinateTriangleArea_cyclic (faces.get strictIndex).third
      (faces.get strictIndex).first (faces.get strictIndex).second]
    rw [signed_determinant, zero, Purelib.Data.Rat.Fraction.Field.zero_div_direct]
  let overlap := InteriorPoint.sharedPoint (StrictOverlap.memberWeights closed) inside same determinantNonzero
  exact unique closedIndex strictIndex overlap.first overlap.second closedNonzero strictNonzero overlap.pointsEqual

end Purelib.Geometry.Triangles.BoxRefinement
