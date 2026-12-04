module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Boundary

/-! # Closed and strict points at actual refinement occurrences -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- The inserted interior coordinate. -/
private def center : Canonical := ⟨1 / 4, 1 / 4⟩
/-- Strict original coordinates for the insertion. -/
private def centerWitness : InteriorPoint (point triangle.first) (point triangle.second) (point triangle.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)
/-- The inserted coordinate is the retained strict point. -/
private theorem centerReading : centerWitness.point = point center := by decide
/-- The actual three-face refinement. -/
private def star : Refinement triangle (starFaces triangle center) :=
  .insert [] [] triangle center (.interior centerWitness centerReading) .original
/-- The actual star has strict occurrence uniqueness. -/
private theorem starUnique : star.StrictInteriorUnique :=
  Refinement.interior_strictInteriorUnique triangle center centerWitness centerReading (by decide)

/-- The original vertex belongs to the first actual star face. -/
private theorem vertexMember : LiesOnTriangle (point triangle.first)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).first)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).second)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).third) :=
  LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A vertex of the first actual occurrence cannot be strict in the second. -/
example (inside : FaceInterior ((starFaces triangle center).get ⟨1, by decide⟩))
    (same : inside.point = point triangle.first) : False := by
  have equal := star.closed_strict_unique starUnique ⟨0, by decide⟩ ⟨1, by decide⟩ (point triangle.first)
    vertexMember inside same (by decide) (by decide)
  exact (by decide : (0 : Fin 3) ≠ 1) equal

/-- The midpoint of the original first edge belongs to the first actual face. -/
private theorem edgeMember : LiesOnTriangle (point (⟨1 / 2, 0⟩ : Canonical))
    (point ((starFaces triangle center).get ⟨0, by decide⟩).first)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).second)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).third) :=
  LiesOnTriangle.ofWeights _ _ _ _ (1 / 2) (1 / 2) 0
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The edge point cannot be strict in the third actual occurrence. -/
example (inside : FaceInterior ((starFaces triangle center).get ⟨2, by decide⟩))
    (same : inside.point = point (⟨1 / 2, 0⟩ : Canonical)) : False := by
  have equal := star.closed_strict_unique starUnique ⟨0, by decide⟩ ⟨2, by decide⟩
    _ edgeMember inside same (by decide) (by decide)
  exact (by decide : (0 : Fin 3) ≠ 2) equal

/-- A genuine strict witness also gives closed membership at the same occurrence. -/
private def firstInside : FaceInterior ((starFaces triangle center).get ⟨0, by decide⟩) :=
  InteriorPoint.ofWeights _ _ _ (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)

/-- The same strict point has closed coordinates in that occurrence. -/
private theorem firstMember : LiesOnTriangle firstInside.point
    (point ((starFaces triangle center).get ⟨0, by decide⟩).first)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).second)
    (point ((starFaces triangle center).get ⟨0, by decide⟩).third) :=
  LiesOnTriangle.ofWeights _ _ _ _ (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide) firstInside.point_eq.symm

/-- The same actual occurrence is accepted by the conditional law. -/
example : (0 : Fin 3) = 0 :=
  star.closed_strict_unique starUnique ⟨0, by decide⟩ ⟨0, by decide⟩
    firstInside.point firstMember firstInside rfl (by decide) (by decide)

/-- Rotate the middle actual star face without changing its occurrence index. -/
private def cycledStar : Refinement triangle
    [⟨triangle.first, triangle.second, center⟩,
      ⟨triangle.third, center, triangle.second⟩,
      ⟨triangle.third, triangle.first, center⟩] :=
  .cyclic [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    triangle.second triangle.third center
    ⟨triangle.second, triangle.third, center⟩ ⟨triangle.third, center, triangle.second⟩
    (.inl rfl) (.inr (.inl rfl)) star

/-- A closed vertex cannot be strict at the cyclically presented second occurrence. -/
example (inside : FaceInterior
    (([⟨triangle.first, triangle.second, center⟩,
      ⟨triangle.third, center, triangle.second⟩,
      ⟨triangle.third, triangle.first, center⟩] : List CoordinateTriangle).get ⟨1, by decide⟩))
    (same : inside.point = point triangle.first) : False := by
  have unique := Refinement.cyclic_strictInteriorUnique
    [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    triangle.second triangle.third center
    ⟨triangle.second, triangle.third, center⟩ ⟨triangle.third, center, triangle.second⟩
    (.inl rfl) (.inr (.inl rfl)) star starUnique
  have equal := cycledStar.closed_strict_unique unique 0 1 _ vertexMember inside same (by decide) (by decide)
  exact (by decide : (0 : Fin 3) ≠ 1) equal

/-- Repeated face values still denote distinct actual occurrences. -/
example (work : Refinement triangle [triangle, triangle]) (unique : work.StrictInteriorUnique) : False := by
  have member : LiesOnTriangle centerWitness.point (point triangle.first)
      (point triangle.second) (point triangle.third) :=
    LiesOnTriangle.ofWeights _ _ _ _ (1 / 2) (1 / 4) (1 / 4)
      (by decide) (by decide) (by decide) (by decide) centerWitness.point_eq.symm
  have equal := work.closed_strict_unique unique 0 1 centerWitness.point member centerWitness rfl
    (by decide) (by decide)
  exact (by decide : (0 : Fin 2) ≠ 1) equal

end TestPurelib.Geometry.TriangleRefinementInteriorBoundary
