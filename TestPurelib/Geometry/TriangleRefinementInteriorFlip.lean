module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Flip
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for flip occurrence geometry. -/

namespace TestPurelib.Geometry.TriangleRefinementInteriorFlip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- A bounded crossing whose second diagonal begins on the first. -/
private def endpointCrossing : DiagonalCrossing ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ :=
  ⟨⟨1, 0⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨0, by decide, by decide, by decide⟩⟩

/-- The old first face collapses while both replacement faces have nonzero area. -/
example : coordinateTriangleArea ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ = 0 ∧
    coordinateTriangleArea ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ ≠ 0 ∧
    coordinateTriangleArea ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ ≠ 0 := by
  constructor
  · decide
  · constructor <;> decide

/-- The nonzero replacement identifies a nonzero old face even at an endpoint. -/
example : coordinateTriangleArea ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ≠ 0 ∨
    coordinateTriangleArea ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩ ≠ 0 :=
  endpointCrossing.old_area_nonzero_of_new (Or.inl (by decide))

/-- A crossing at the second diagonal's endpoint permits a collapsed old face. -/
example {original : CoordinateTriangle}
    (previous : Refinement original [⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩, ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩])
    (unique : previous.StrictInteriorUnique) :
    (Refinement.flip [] [] []
      ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩ ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩
      ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩ ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩
      ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, .inl rfl, .inl rfl, .inl rfl, .inl rfl, endpointCrossing⟩
      previous).StrictInteriorUnique :=
  Refinement.flip_strictInteriorUnique [] [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩ ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩
    ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩ ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩
    (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl) endpointCrossing previous unique

/-- Both cyclic old occurrences retain an endpoint of their diagonal. -/
example : LiesOnTriangle (point (⟨0, 0⟩ : Canonical))
      (point (⟨1, 0⟩ : Canonical)) (point (⟨2, 0⟩ : Canonical)) (point (⟨0, 0⟩ : Canonical)) ∧
    LiesOnTriangle (point (⟨0, 0⟩ : Canonical))
      (point (⟨1, 1⟩ : Canonical)) (point (⟨0, 0⟩ : Canonical)) (point (⟨2, 0⟩ : Canonical)) :=
  diagonal_mem_old_faces ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩ ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) _ 0 (by decide) (by decide) (by decide)

/-- Corners and edge midpoints of a concrete triangle. -/
private def a : Canonical := ⟨0, 0⟩
/-- Second corner. -/
private def b : Canonical := ⟨4, 0⟩
/-- Third corner. -/
private def c : Canonical := ⟨0, 4⟩
/-- Midpoint of the first edge. -/
private def m : Canonical := ⟨2, 0⟩
/-- Midpoint of the third edge. -/
private def n : Canonical := ⟨0, 2⟩
/-- The original triangle. -/
private def triangle : CoordinateTriangle := ⟨a, b, c⟩

/-- Split the first edge of the original triangle at its midpoint. -/
private def firstSplit : Refinement triangle [⟨a, m, c⟩, ⟨m, b, c⟩] :=
  .insert [] [] triangle m (.firstSecond (1 / 2) (by decide) (by decide) (by decide)) .original

/-- The first split preserves original occurrence uniqueness. -/
private theorem firstSplitUnique : firstSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [] triangle m (1 / 2)
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique triangle)

/-- Split the first occurrence again, retaining the second original child. -/
private def secondSplit : Refinement triangle [⟨c, n, m⟩, ⟨n, a, m⟩, ⟨m, b, c⟩] :=
  .insert [] [⟨m, b, c⟩] ⟨a, m, c⟩ n
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) firstSplit

/-- The second split also preserves original occurrence uniqueness. -/
private theorem secondSplitUnique : secondSplit.StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique [] [⟨m, b, c⟩] ⟨a, m, c⟩ n (1 / 2)
    (by decide) (by decide) (by decide) firstSplit firstSplitUnique

/-- The two selected old diagonals meet at their retained rational fractions. -/
private def crossing : DiagonalCrossing c n m b :=
  ⟨⟨4 / 3, 4 / 3⟩, ⟨2 / 3, by decide, by decide, by decide⟩, ⟨1 / 3, by decide, by decide, by decide⟩⟩

/-- A real two-insertion refinement supports a flip across a retained middle occurrence. -/
example : (Refinement.flip [] [⟨n, a, m⟩] []
    ⟨c, n, m⟩ ⟨m, b, c⟩ ⟨c, n, b⟩ ⟨n, m, b⟩
    ⟨c, n, m, b, .inl rfl, .inr (.inl rfl), .inl rfl, .inl rfl, crossing⟩
    secondSplit).StrictInteriorUnique :=
  Refinement.flip_strictInteriorUnique [] [⟨n, a, m⟩] [] c n m b
    ⟨c, n, m⟩ ⟨m, b, c⟩ ⟨c, n, b⟩ ⟨n, m, b⟩
    (.inl rfl) (.inr (.inl rfl)) (.inl rfl) (.inl rfl) crossing secondSplit secondSplitUnique

/-- An endpoint split retains a collapsed occurrence and the original triangle. -/
private def endpointSplit : Refinement triangle [⟨a, a, c⟩, triangle] :=
  .insert [] [] triangle a (.firstSecond 0 (by decide) (by decide) (by decide)) .original

/-- The endpoint split preserves occurrence uniqueness. -/
private theorem endpointSplitUnique : endpointSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [] triangle a 0
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique triangle)

/-- Splitting the collapsed occurrence produces two equal, separately indexed faces. -/
private def repeatedSplit : Refinement triangle [⟨a, a, c⟩, ⟨a, a, c⟩, triangle] :=
  .insert [] [triangle] ⟨a, a, c⟩ a (.firstSecond 0 (by decide) (by decide) (by decide)) endpointSplit

/-- Both repeated occurrences retain their original positions. -/
private theorem repeatedSplitUnique : repeatedSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [triangle] ⟨a, a, c⟩ a 0
    (by decide) (by decide) (by decide) endpointSplit endpointSplitUnique

/-- Both diagonals meet at an endpoint, with one diagonal collapsed. -/
private def repeatedCrossing : DiagonalCrossing a a c a :=
  ⟨a, ⟨0, by decide, by decide, by decide⟩, ⟨0, by decide, by decide, by decide⟩⟩

/-- The two equal actual old occurrences can be flipped without identifying their indices. -/
example : (Refinement.flip [] [] [triangle]
    ⟨a, a, c⟩ ⟨a, a, c⟩ ⟨a, a, a⟩ ⟨a, c, a⟩
    ⟨a, a, c, a, .inl rfl, .inr (.inr rfl), .inl rfl, .inl rfl, repeatedCrossing⟩
    repeatedSplit).StrictInteriorUnique :=
  Refinement.flip_strictInteriorUnique [] [] [triangle] a a c a
    ⟨a, a, c⟩ ⟨a, a, c⟩ ⟨a, a, a⟩ ⟨a, c, a⟩
    (.inl rfl) (.inr (.inr rfl)) (.inl rfl) (.inl rfl) repeatedCrossing repeatedSplit repeatedSplitUnique

/-- A repeated collapsed face can also surround both selected occurrences. -/
example {original : CoordinateTriangle}
    (previous : Refinement original [⟨a, a, c⟩, ⟨c, n, m⟩, ⟨a, a, c⟩, ⟨m, b, c⟩, ⟨a, a, c⟩])
    (unique : previous.StrictInteriorUnique) :
    (Refinement.flip [⟨a, a, c⟩] [⟨a, a, c⟩] [⟨a, a, c⟩]
      ⟨c, n, m⟩ ⟨m, b, c⟩ ⟨c, n, b⟩ ⟨n, m, b⟩
      ⟨c, n, m, b, .inl rfl, .inr (.inl rfl), .inl rfl, .inl rfl, crossing⟩
      previous).StrictInteriorUnique :=
  Refinement.flip_strictInteriorUnique [⟨a, a, c⟩] [⟨a, a, c⟩] [⟨a, a, c⟩] c n m b
    ⟨c, n, m⟩ ⟨m, b, c⟩ ⟨c, n, b⟩ ⟨n, m, b⟩
    (.inl rfl) (.inr (.inl rfl)) (.inl rfl) (.inl rfl) crossing previous unique

/-- Reversing the second diagonal also reverses the signed replacement areas. -/
private def reversedCrossing : DiagonalCrossing c b m n :=
  ⟨⟨4 / 3, 4 / 3⟩, ⟨2 / 3, by decide, by decide, by decide⟩, ⟨2 / 3, by decide, by decide, by decide⟩⟩

example : coordinateTriangleArea c b n < 0 ∧ coordinateTriangleArea b m n < 0 := by
  constructor <;> decide

/-- Negative orientation is accepted with the actual ordered face presentations. -/
example {original : CoordinateTriangle} (previous : Refinement original [⟨c, b, m⟩, ⟨c, m, n⟩])
    (unique : previous.StrictInteriorUnique) :
    (Refinement.flip [] [] [] ⟨c, b, m⟩ ⟨c, m, n⟩ ⟨c, b, n⟩ ⟨b, m, n⟩
      ⟨c, b, m, n, .inl rfl, .inl rfl, .inl rfl, .inl rfl, reversedCrossing⟩
      previous).StrictInteriorUnique :=
  Refinement.flip_strictInteriorUnique [] [] [] c b m n ⟨c, b, m⟩ ⟨c, m, n⟩ ⟨c, b, n⟩ ⟨b, m, n⟩
    (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl) reversedCrossing previous unique

end TestPurelib.Geometry.TriangleRefinementInteriorFlip
