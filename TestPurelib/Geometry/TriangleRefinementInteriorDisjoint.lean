module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint

/-! # Strict interiors of original refinement occurrences -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorDisjoint

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A client can transport arbitrary strict coordinates to an original cyclic face. -/
example {face : CoordinateTriangle} {a b c : Canonical} (cycle : CyclicFace face a b c)
    (witness : InteriorPoint (point a) (point b) (point c)) :
    ∃ result : FaceInterior face, result.point = witness.point :=
  cycle.fromStrictInterior witness

/-- The original unit coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- The actual interior insertion coordinate. -/
private def center : Canonical := ⟨1 / 4, 1 / 4⟩
/-- Positive original barycentric weights for the inserted coordinate. -/
private def centerWitness : InteriorPoint (point triangle.first) (point triangle.second) (point triangle.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)
/-- The retained positive weights compute the inserted coordinate. -/
private theorem centerReading : centerWitness.point = point center := by decide
/-- The actual interior insertion retains the computed coordinate. -/
private def centerPosition : Insertion (point center) (point triangle.first) (point triangle.second)
    (point triangle.third) := .interior centerWitness centerReading

/-- An actual refinement keeps all three ordered original-coordinate star faces. -/
private def star : Refinement triangle (starFaces triangle center) :=
  .insert [] [] triangle center centerPosition .original

/-- The original and the actual star refinement satisfy the indexed property. -/
example : (Refinement.original : Refinement triangle [triangle]).StrictInteriorUnique :=
  Refinement.original_strictInteriorUnique triangle

example : star.StrictInteriorUnique :=
  Refinement.interior_strictInteriorUnique triangle center centerWitness centerReading (by decide)

/-- Distinct actual star indices cannot retain the same strict point. -/
example (first last : Fin 3) (firstPoint : starChildInterior triangle center first)
    (lastPoint : starChildInterior triangle center last) (same : firstPoint.point = lastPoint.point) :
    first = last :=
  star_children_unique triangle center centerWitness centerReading (by decide) first last firstPoint lastPoint same

/-- Rotate the middle occurrence of the actual three-face refinement. -/
private def cycledStar : Refinement triangle
    [⟨triangle.first, triangle.second, center⟩,
      ⟨triangle.third, center, triangle.second⟩,
      ⟨triangle.third, triangle.first, center⟩] :=
  .cyclic [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    triangle.second triangle.third center
    ⟨triangle.second, triangle.third, center⟩ ⟨triangle.third, center, triangle.second⟩
    (.inl rfl) (.inr (.inl rfl)) star

/-- The middle cyclic replacement preserves indexed strict-interior uniqueness. -/
example : cycledStar.StrictInteriorUnique :=
  Refinement.cyclic_strictInteriorUnique
    [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    triangle.second triangle.third center
    ⟨triangle.second, triangle.third, center⟩ ⟨triangle.third, center, triangle.second⟩
    (.inl rfl) (.inr (.inl rfl)) star
    (Refinement.interior_strictInteriorUnique triangle center centerWitness centerReading (by decide))

/-- Splitting at the endpoint keeps its degenerate face occurrence. -/
private def endpointPosition : Insertion (point triangle.first) (point triangle.first) (point triangle.second)
    (point triangle.third) := .firstSecond 0 (by decide) (by decide) (by decide)

/-- The actual endpoint insertion keeps both ordered occurrences. -/
private def endpoint : Refinement triangle
    [⟨triangle.first, triangle.first, triangle.third⟩,
      ⟨triangle.first, triangle.second, triangle.third⟩] :=
  .insert [] [] triangle triangle.first endpointPosition .original

/-- Even a zero-area occurrence can carry positive barycentric weights. -/
example : FaceInterior ⟨triangle.first, triangle.first, triangle.third⟩ :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Its first literal occurrence has zero determinant and is not a nondegenerate star child. -/
example : positionDeterminant (displacement (point triangle.first) (point triangle.first))
    (displacement (point triangle.first) (point triangle.third)) = 0 := by decide

end TestPurelib.Geometry.TriangleRefinementInteriorDisjoint
