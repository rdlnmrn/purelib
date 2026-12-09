module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Insertion
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for actual bounded edge insertion occurrences. -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorEdge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The original triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- An interior point of the original triangle. -/
private def center : Canonical := ⟨1 / 4, 1 / 4⟩
/-- Strict coordinates of the original interior point. -/
private def centerWitness : InteriorPoint (point triangle.first) (point triangle.second) (point triangle.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)
/-- The first actual refinement. -/
private def firstStar : Refinement triangle (starFaces triangle center) :=
  .insert [] [] triangle center (.interior centerWitness (by decide)) .original
/-- The middle occurrence, with a retained face on each side. -/
private def parent : CoordinateTriangle := ⟨triangle.second, triangle.third, center⟩
/-- Midpoint of the selected occurrence's first edge. -/
private def midpoint : Canonical := ⟨1 / 2, 1 / 2⟩
/-- Actual midpoint split with surrounding original occurrences. -/
private def midpointRefinement : Refinement triangle
    ([⟨triangle.first, triangle.second, center⟩] ++
      (children parent midpoint (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) ++
        [⟨triangle.third, triangle.first, center⟩])) :=
  .insert [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    parent midpoint (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) firstStar

/-- The actual insertion retains its original prefix and suffix. -/
example : Refinement triangle
    ([⟨triangle.first, triangle.second, center⟩] ++
      (children parent midpoint (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) ++
        [⟨triangle.third, triangle.first, center⟩])) := midpointRefinement

/-- The literal midpoint children retain their occurrence order and both surrounding faces. -/
example : ((⟨triangle.first, triangle.second, center⟩ : CoordinateTriangle) ::
    children parent midpoint (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) ++
    [(⟨triangle.third, triangle.first, center⟩ : CoordinateTriangle)]).length = 4 := by decide

/-- An endpoint split is also an actual insertion at the same surrounded occurrence. -/
example : Refinement triangle
    ([⟨triangle.first, triangle.second, center⟩] ++
      (children parent parent.first (.firstSecond 0 (by decide) (by decide) (by decide)) ++
        [⟨triangle.third, triangle.first, center⟩])) :=
  .insert [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    parent parent.first (.firstSecond 0 (by decide) (by decide) (by decide)) firstStar

/-- The endpoint's collapsed occurrence has zero area while its sibling survives. -/
example : coordinateTriangleArea parent.first parent.first parent.third = 0 ∧
    coordinateTriangleArea parent.first parent.second parent.third ≠ 0 := by
  constructor <;> decide

/-- Both midpoint child occurrences transport their exact points to the selected parent. -/
example (index : Fin 2) (child : edgeChildInterior parent.first parent.second parent.third midpoint index)
    (nonzero : coordinateTriangleArea ((edgeFaces parent.first parent.second parent.third midpoint).get index).first
      ((edgeFaces parent.first parent.second parent.third midpoint).get index).second
      ((edgeFaces parent.first parent.second parent.third midpoint).get index).third ≠ 0) :
    ∃ result : FaceInterior parent, result.point = child.point :=
  firstSecond_child_strictInterior parent midpoint (1 / 2) (by decide) (by decide) (by decide) index child nonzero

/-- Equal points at nonzero midpoint children select the same child occurrence. -/
example (i j : Fin 2) (first : edgeChildInterior parent.first parent.second parent.third midpoint i)
    (last : edgeChildInterior parent.first parent.second parent.third midpoint j)
    (firstNonzero : coordinateTriangleArea ((edgeFaces parent.first parent.second parent.third midpoint).get i).first
      ((edgeFaces parent.first parent.second parent.third midpoint).get i).second
      ((edgeFaces parent.first parent.second parent.third midpoint).get i).third ≠ 0)
    (lastNonzero : coordinateTriangleArea ((edgeFaces parent.first parent.second parent.third midpoint).get j).first
      ((edgeFaces parent.first parent.second parent.third midpoint).get j).second
      ((edgeFaces parent.first parent.second parent.third midpoint).get j).third ≠ 0)
    (same : first.point = last.point) : i = j :=
  edge_children_unique parent.first parent.second parent.third midpoint (1 / 2) (by decide) (by decide)
    (by decide) i j first last firstNonzero lastNonzero same

/-- At the first endpoint the surviving second child retains its strict point. -/
example (child : edgeChildInterior parent.first parent.second parent.third parent.first 1) :
    ∃ result : FaceInterior parent, result.point = child.point :=
  firstSecond_child_strictInterior parent parent.first 0 (by decide) (by decide) (by decide) 1 child (by decide)

/-- The second-to-third presentation transports either nonzero actual child. -/
example (index : Fin 2) (child : edgeChildInterior triangle.second triangle.third triangle.first triangle.second index)
    (nonzero : coordinateTriangleArea
      ((edgeFaces triangle.second triangle.third triangle.first triangle.second).get index).first
      ((edgeFaces triangle.second triangle.third triangle.first triangle.second).get index).second
      ((edgeFaces triangle.second triangle.third triangle.first triangle.second).get index).third ≠ 0) :
    ∃ result : FaceInterior triangle, result.point = child.point :=
  secondThird_child_strictInterior triangle triangle.second 0 (by decide) (by decide) (by decide) index child nonzero

/-- The third-to-first presentation also includes the final endpoint. -/
example (child : edgeChildInterior triangle.third triangle.first triangle.second triangle.first 0) :
    ∃ result : FaceInterior triangle, result.point = child.point :=
  thirdFirst_child_strictInterior triangle triangle.first 1 (by decide) (by decide) (by decide) 0 child (by decide)

/-- The surrounded star has occurrence uniqueness from the actual first insertion. -/
private theorem firstStarUnique : firstStar.StrictInteriorUnique :=
  Refinement.insert_interior_strictInteriorUnique [] [] triangle center centerWitness (by decide)
    .original (Refinement.original_strictInteriorUnique triangle)

/-- The midpoint insertion preserves uniqueness with both surrounding occurrences. -/
example : midpointRefinement.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique _ _ parent midpoint (1 / 2)
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The firstSecond presentation preserves the surrounded occurrence at endpoint 0. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.first
    (.firstSecond 0 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique _ _ parent parent.first 0
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The firstSecond presentation preserves the surrounded occurrence at endpoint 1. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.second
    (.firstSecond 1 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique _ _ parent parent.second 1
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The secondThird presentation preserves the surrounded occurrence at endpoint 0. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.second
    (.secondThird 0 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique _ _ parent parent.second 0
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The secondThird presentation preserves the surrounded occurrence at endpoint 1. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.third
    (.secondThird 1 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique _ _ parent parent.third 1
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The thirdFirst presentation preserves the surrounded occurrence at endpoint 0. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.third
    (.thirdFirst 0 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique _ _ parent parent.third 0
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- The thirdFirst presentation preserves the surrounded occurrence at endpoint 1. -/
example : (Refinement.insert [⟨triangle.first, triangle.second, center⟩]
    [⟨triangle.third, triangle.first, center⟩] parent parent.first
    (.thirdFirst 1 (by decide) (by decide) (by decide)) firstStar).StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique _ _ parent parent.first 1
    (by decide) (by decide) (by decide) firstStar firstStarUnique

/-- A zero-area parent whose two edge children are equal as face values. -/
private def repeated : CoordinateTriangle := ⟨triangle.first, triangle.first, triangle.first⟩

/-- Repeated face values are still distinct occurrences in the actual insertion. -/
private def repeatedRefinement : Refinement repeated
    (children repeated repeated.first (.firstSecond 0 (by decide) (by decide) (by decide))) :=
  .insert [] [] repeated repeated.first (.firstSecond 0 (by decide) (by decide) (by decide)) .original

/-- The two ordered occurrences read the same degenerate face. -/
example : (children repeated repeated.first (.firstSecond 0 (by decide) (by decide) (by decide))).get ⟨0, by decide⟩ =
    (children repeated repeated.first (.firstSecond 0 (by decide) (by decide) (by decide))).get ⟨1, by decide⟩ := rfl

/-- Uniqueness follows from occurrence evidence even when the face values coincide. -/
example : repeatedRefinement.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [] repeated repeated.first 0
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique repeated)

end TestPurelib.Geometry.TriangleRefinementInteriorEdge
