module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.FlipLocal
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for strict interiors of actual flipped faces. -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorFlipLocal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- First endpoint of the first diagonal. -/
private def a : Canonical := ⟨0, 0⟩
/-- First endpoint of the second diagonal. -/
private def b : Canonical := ⟨1, -1⟩
/-- Second endpoint of the first diagonal. -/
private def c : Canonical := ⟨2, 0⟩
/-- Second endpoint of the second diagonal. -/
private def d : Canonical := ⟨1, 1⟩

/-- The original diagonals cross at their literal rational midpoint. -/
private def middleCrossing : DiagonalCrossing a b c d :=
  ⟨⟨1, 0⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

/-- The two nonzero replacements separate arbitrary retained strict points. -/
example (first : InteriorPoint (point a) (point b) (point d))
    (second : InteriorPoint (point b) (point c) (point d)) : first.point ≠ second.point :=
  middleCrossing.newFaces_disjoint first second (by decide)

/-- The literal centroid witnesses use rational positive weights. -/
example : (InteriorPoint.ofWeights (point a) (point b) (point d) (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)).point ≠
    (InteriorPoint.ofWeights (point b) (point c) (point d) (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)).point :=
  middleCrossing.newFaces_disjoint _ _ (by decide)

/-- Reversing the second diagonal gives negative signed replacement areas. -/
private def reverseCrossing : DiagonalCrossing a d c b :=
  ⟨⟨1, 0⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

example : coordinateTriangleArea a d b < 0 ∧ coordinateTriangleArea d c b < 0 := by
  constructor <;> decide

example (first : FaceInterior ⟨a, d, b⟩) (second : FaceInterior ⟨d, c, b⟩) :
    first.point ≠ second.point := reverseCrossing.newFaces_disjoint first second (by decide)

/-- Two differently rotated replacement faces are covered by the same crossing. -/
example (first : FaceInterior ⟨b, d, a⟩) (second : FaceInterior ⟨d, b, c⟩) :
    first.point ≠ second.point :=
  middleCrossing.cyclic_newFaces_disjoint (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    first second (by decide) (by decide)

/-- A diagonal endpoint at the common crossing. -/
private def endpointB : Canonical := ⟨1, 0⟩

/-- The crossing can be an endpoint of the second diagonal while both new areas are nonzero. -/
private def endpointCrossing : DiagonalCrossing a endpointB c d :=
  ⟨endpointB, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨0, by decide, by decide, by decide⟩⟩

example : coordinateTriangleArea a endpointB d ≠ 0 ∧ coordinateTriangleArea endpointB c d ≠ 0 := by
  constructor <;> decide

example (first : FaceInterior ⟨d, a, endpointB⟩) (second : FaceInterior ⟨c, d, endpointB⟩) :
    first.point ≠ second.point :=
  endpointCrossing.cyclic_newFaces_disjoint (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    first second (by decide) (by decide)

/-- The same endpoint is also permitted as the second endpoint of the reversed diagonal. -/
private def finalEndpointCrossing : DiagonalCrossing a d c endpointB :=
  ⟨endpointB, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1, by decide, by decide, by decide⟩⟩

example (first : FaceInterior ⟨a, d, endpointB⟩) (second : FaceInterior ⟨d, c, endpointB⟩) :
    first.point ≠ second.point := finalEndpointCrossing.newFaces_disjoint first second (by decide)

/-- At an endpoint of the first diagonal one of the actual new areas vanishes. -/
example (crossing : DiagonalCrossing a b c d) (endpoint : crossing.firstTime = 0) :
    coordinateTriangleArea a b d = 0 := by
  have factor := crossing.new_factors |>.1
  rw [endpoint] at factor
  exact factor.trans (by decide)

/-- At the other first-diagonal endpoint the other new face collapses. -/
example (crossing : DiagonalCrossing a b c d) (endpoint : crossing.firstTime = 1) :
    coordinateTriangleArea b c d = 0 := by
  have factor := crossing.new_factors |>.2
  rw [endpoint] at factor
  exact factor.trans (by decide)

/-- The replacement triangles occur in the actual flip constructor. -/
example {original : CoordinateTriangle} (before between after : List CoordinateTriangle)
    (previous : Refinement original (before ++ (⟨a, b, c⟩ :: (between ++ ⟨a, c, d⟩ :: after)))) :
    Refinement original (before ++ (⟨b, d, a⟩ :: (between ++ ⟨d, b, c⟩ :: after))) :=
  .flip before between after ⟨a, b, c⟩ ⟨a, c, d⟩ ⟨b, d, a⟩ ⟨d, b, c⟩
    ⟨a, b, c, d, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), middleCrossing⟩ previous

end TestPurelib.Geometry.TriangleRefinementInteriorFlipLocal
