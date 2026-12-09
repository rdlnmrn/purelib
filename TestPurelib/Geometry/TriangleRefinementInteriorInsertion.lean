module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Insertion
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Triangles.SignedArea

/-! # Interior points of a star within an actual refinement -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorInsertion

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The original coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- The first inserted point. -/
private def center : Canonical := ⟨1 / 4, 1 / 4⟩
/-- Positive coordinates of the first inserted point. -/
private def centerWitness : InteriorPoint (point triangle.first) (point triangle.second) (point triangle.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)
/-- The first insertion reads the retained point. -/
private theorem centerReading : centerWitness.point = point center := by decide
/-- The three ordered faces of the first actual insertion. -/
private def firstStar : Refinement triangle (starFaces triangle center) :=
  .insert [] [] triangle center (.interior centerWitness centerReading) .original
/-- The middle original occurrence of the first star. -/
private def middle : CoordinateTriangle := ⟨triangle.second, triangle.third, center⟩
/-- A point strictly inside the middle occurrence. -/
private def next : Canonical := ⟨5 / 12, 5 / 12⟩
/-- Positive coordinates of the second inserted point. -/
private def nextWitness : InteriorPoint (point middle.first) (point middle.second) (point middle.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)
/-- The second insertion reads the retained point. -/
private theorem nextReading : nextWitness.point = point next := by decide
/-- Actual insertion with one retained face occurrence on each side. -/
private def refined : Refinement triangle
    ([⟨triangle.first, triangle.second, center⟩] ++
      (starFaces middle next ++ [⟨triangle.third, triangle.first, center⟩])) :=
  .insert [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    middle next (.interior nextWitness nextReading) firstStar

/-- The selected parent and its surrounding original occurrences retain their positions. -/
example :
    ([triangle] ++ middle :: [triangle]).get
        ⟨1, parentIndex_bound [triangle] [triangle] middle⟩ = middle ∧
      (∃ old : Fin ([triangle] ++ middle :: [triangle]).length,
        old.val = 0 ∧ ([triangle] ++ middle :: [triangle]).get old = triangle) ∧
      (∃ old : Fin ([triangle] ++ middle :: [triangle]).length,
        old.val = 2 ∧ ([triangle] ++ middle :: [triangle]).get old = triangle) := by
  refine ⟨parentIndex_read [triangle] [triangle] middle, ?_, ?_⟩
  · exact previous_prefix_occurrence [triangle] [triangle] middle ⟨0, by decide⟩
  · exact previous_suffix_occurrence [triangle] [triangle] middle ⟨0, by decide⟩

/-- Each strict child witness retains its point in the selected original middle face. -/
example (index : Fin 3) (witness : starChildInterior middle next index) :
    ∃ parent : FaceInterior middle, parent.point = witness.point :=
  star_child_strictInterior middle next nextWitness nextReading index witness

/-- A nonzero child of the second actual insertion certifies its selected parent's area. -/
example : coordinateTriangleArea middle.first middle.second middle.third ≠ 0 := by
  apply child_parent_nonzero middle next (.interior nextWitness nextReading)
    ⟨middle.first, middle.second, next⟩
  · exact List.Mem.head _
  · decide

/-- A nonzero child of the actual second star supplies its parent determinant. -/
example : Purelib.Geometry.Plane.Point.Determinant.positionDeterminant
    (Purelib.Geometry.Plane.Point.Vector.displacement (point middle.first) (point middle.second))
    (Purelib.Geometry.Plane.Point.Vector.displacement (point middle.first) (point middle.third)) ≠ 0 := by
  apply star_child_parent_determinant_nonzero middle next nextWitness nextReading 0
  decide

/-- The first actual child cannot share a strict point with a differently indexed star child. -/
example (other : Fin 3) (first : starChildInterior middle next 0)
    (last : starChildInterior middle next other) (same : first.point = last.point) : 0 = other := by
  apply star_children_unique_of_nonzero middle next nextWitness nextReading 0 other first last
  · decide
  · exact same

/-- The previous actual refinement has occurrence-indexed strict uniqueness. -/
private theorem firstStarUnique : firstStar.StrictInteriorUnique := by
  apply Refinement.interior_strictInteriorUnique triangle center centerWitness centerReading
  decide

/-- The first retained occurrence is distinct from a nonzero child of the middle occurrence. -/
example (child : starChildInterior middle next 0)
    (other : FaceInterior ⟨triangle.first, triangle.second, center⟩) : child.point ≠ other.point := by
  exact Refinement.star_child_disjoint_previous
    [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    middle next nextWitness nextReading firstStar firstStarUnique 0 child (by decide) ⟨0, by decide⟩ other
    (by decide) (by decide)

/-- The final retained occurrence keeps its original index after the selected parent. -/
example (child : starChildInterior middle next 0)
    (other : FaceInterior ⟨triangle.third, triangle.first, center⟩) : child.point ≠ other.point := by
  exact Refinement.star_child_disjoint_previous
    [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    middle next nextWitness nextReading firstStar firstStarUnique 0 child (by decide) ⟨2, by decide⟩ other
    (by decide) (by decide)

/-- Output position three is the third child, with its exact face readback. -/
example : ∃ localIndex : Fin 3, localIndex.val = 2 ∧
    (starFaces middle next).get ⟨localIndex.val, localIndex.isLt⟩ =
      ([(⟨triangle.first, triangle.second, center⟩ : CoordinateTriangle)] ++
        (starFaces middle next ++ [(⟨triangle.third, triangle.first, center⟩ : CoordinateTriangle)])).get
          ⟨3, by decide⟩ := by
  rcases Refinement.insert_occurrence_cases
      [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
      middle next (.interior nextWitness nextReading) firstStar ⟨3, by decide⟩ with
    ⟨localIndex, offset, _⟩ | ⟨localIndex, offset, reading⟩ | ⟨localIndex, offset, _⟩
  · have bound := localIndex.isLt
    change localIndex.val < 1 at bound
    change 3 = localIndex.val at offset
    omega0
  · change Fin 3 at localIndex
    have coordinate : localIndex.val = 2 := by
      change 3 = 1 + localIndex.val at offset
      omega0
    exact ⟨localIndex, coordinate, reading.symm⟩
  · change 3 = 1 + 3 + localIndex.val at offset
    omega0

/-- The actual second insertion preserves uniqueness with both surrounding occurrences. -/
private theorem refinedUnique : refined.StrictInteriorUnique :=
  Refinement.insert_interior_strictInteriorUnique
    [⟨triangle.first, triangle.second, center⟩] [⟨triangle.third, triangle.first, center⟩]
    middle next nextWitness nextReading firstStar firstStarUnique

/-- The first and last retained output positions cannot share a strict point. -/
example (first : FaceInterior ⟨triangle.first, triangle.second, center⟩)
    (last : FaceInterior ⟨triangle.third, triangle.first, center⟩) : first.point ≠ last.point := by
  intro same
  have equal := refinedUnique ⟨0, by decide⟩ ⟨4, by decide⟩ first last (by decide) (by decide) same
  have values := congrArg Fin.val equal
  change (0 : Nat) = 4 at values
  omega0

/-- A retained prefix and a new child cannot share a strict point. -/
example (first : FaceInterior ⟨triangle.first, triangle.second, center⟩)
    (child : starChildInterior middle next 2) : first.point ≠ child.point := by
  intro same
  have equal := refinedUnique ⟨0, by decide⟩ ⟨3, by decide⟩ first child (by decide) (by decide) same
  have values := congrArg Fin.val equal
  change (0 : Nat) = 3 at values
  omega0

/-- A degenerate face whose three vertices coincide. -/
private def collapsed : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The common vertex of the degenerate face. -/
private def collapsedPoint : Canonical := ⟨0, 0⟩

/-- Positive barycentric coordinates still witness the common vertex. -/
private def collapsedWitness : InteriorPoint (point collapsed.first) (point collapsed.second) (point collapsed.third) :=
  InteriorPoint.ofWeights _ _ _ (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)

/-- The collapsed barycentric point is the retained coordinate. -/
private theorem collapsedReading : collapsedWitness.point = point collapsedPoint := by decide

/-- The first insertion produces three equal zero-area occurrences. -/
private def collapsedStar : Refinement collapsed (starFaces collapsed collapsedPoint) :=
  .insert [] [] collapsed collapsedPoint (.interior collapsedWitness collapsedReading) .original

/-- No occurrence in the collapsed star has nonzero area. -/
private theorem collapsedStarUnique : collapsedStar.StrictInteriorUnique := by
  intro first _ _ _ firstNonzero _ _
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) first with
    rfl | rfl | rfl <;> exact False.elim (firstNonzero (by decide))

/-- Insert again between equal retained occurrences, keeping their distinct indices. -/
private def collapsedRefined : Refinement collapsed
    ([collapsed] ++ (starFaces collapsed collapsedPoint ++ [collapsed])) :=
  .insert [collapsed] [collapsed] collapsed collapsedPoint (.interior collapsedWitness collapsedReading) collapsedStar

/-- The insertion theorem applies despite the duplicate zero-area face values. -/
example : collapsedRefined.StrictInteriorUnique :=
  Refinement.insert_interior_strictInteriorUnique [collapsed] [collapsed] collapsed collapsedPoint
    collapsedWitness collapsedReading collapsedStar collapsedStarUnique

/-- The surrounding faces coincide as values while occupying different positions. -/
example : ([collapsed] ++ (starFaces collapsed collapsedPoint ++ [collapsed])).get ⟨0, by decide⟩ =
    ([collapsed] ++ (starFaces collapsed collapsedPoint ++ [collapsed])).get ⟨4, by decide⟩ := rfl

end TestPurelib.Geometry.TriangleRefinementInteriorInsertion
