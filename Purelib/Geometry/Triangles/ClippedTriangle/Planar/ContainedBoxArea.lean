module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideDisplacement
import Purelib.Data.List.Map
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Signed area of a contained box

The original clipped face area is assembled from its retained boundary and
exposed occurrences, with the orientation of the original face. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A contained box has positive signed area for a positively oriented face.

The proper box, original face and its actual corner containment witnesses select
exactly the original work's ordered boundary and exposed occurrences. The
accuracy controls the finite strict-cut construction used for their displacements. -/
theorem FilteredIncidence.contained_cellArea_positive {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : 0 < coordinateTriangleArea face.first face.second face.third) :
    cellArea box face = (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
  let banks := work.containedBoundaryBanks proper corners nonzero
  have displacement := work.contained_positive_side_displacements proper corners nonzero
    accuracy accuracyPositive orientation
  apply banks.cellArea_positive proper
  · unfold boundaryHorizontal
    rw [Map.map_map]
    exact displacement.1
  · unfold boundaryVertical
    rw [Map.map_map]
    exact displacement.2.1
  · unfold boundaryHorizontal
    rw [Map.map_map]
    calc
      _ = box.xLower - box.xUpper := displacement.2.2.1
      _ = _ := by ring1
  · unfold boundaryVertical
    rw [Map.map_map]
    calc
      _ = box.yLower - box.yUpper := displacement.2.2.2
      _ = _ := by ring1

/-- A contained box has negative signed area for a negatively oriented face.

The same original face, proper box, corner witnesses and occurrence banks are
used throughout; accuracy controls the finite strict-cut construction. -/
theorem FilteredIncidence.contained_cellArea_reversed {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : coordinateTriangleArea face.first face.second face.third < 0) :
    cellArea box face = -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) := by
  let banks := work.containedBoundaryBanks proper corners nonzero
  have displacement := work.contained_negative_side_displacements proper corners nonzero
    accuracy accuracyPositive orientation
  apply banks.cellArea_reversed proper
  · unfold boundaryHorizontal
    rw [Map.map_map]
    calc
      _ = box.xLower - box.xUpper := displacement.1
      _ = _ := by ring1
  · unfold boundaryVertical
    rw [Map.map_map]
    calc
      _ = box.yLower - box.yUpper := displacement.2.1
      _ = _ := by ring1
  · unfold boundaryHorizontal
    rw [Map.map_map]
    exact displacement.2.2.1
  · unfold boundaryVertical
    rw [Map.map_map]
    exact displacement.2.2.2

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
