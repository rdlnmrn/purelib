module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.LineCuts
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import clients for uniqueness through retained line cuts. -/

namespace TestPurelib.Geometry.TriangleCutInteriorUnique

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The actual box sequence starts from the original occurrence. -/
example (box : Box) (triangle : CoordinateTriangle) :
    ((boxLineSequence box triangle).refine [] [] .original).StrictInteriorUnique :=
  boxLineSequence_strictInteriorUnique box triangle

/-- The actual cached line sequence preserves any supplied previous refinement. -/
example {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) {original : CoordinateTriangle}
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after)) (unique : previous.StrictInteriorUnique) :
    (work.refine before after previous).StrictInteriorUnique :=
  work.refine_strictInteriorUnique before after previous unique

/-- First original vertex. -/
private def a : Canonical := ⟨0, 0⟩
/-- Second original vertex. -/
private def b : Canonical := ⟨1, 0⟩
/-- Third original vertex. -/
private def c : Canonical := ⟨0, 1⟩
/-- Original coordinate triangle. -/
private def triangle : CoordinateTriangle := ⟨a, b, c⟩

/-- Split at an endpoint, retaining the collapsed child. -/
private def endpointSplit : Refinement triangle [⟨a, a, c⟩, triangle] :=
  .insert [] [] triangle a (.firstSecond 0 (by decide) (by decide) (by decide)) .original

/-- Splitting the collapsed occurrence retains two equal indexed children. -/
private def repeatedSplit : Refinement triangle [⟨a, a, c⟩, ⟨a, a, c⟩, triangle] :=
  .insert [] [triangle] ⟨a, a, c⟩ a (.firstSecond 0 (by decide) (by decide) (by decide)) endpointSplit

/-- Both endpoint insertions preserve uniqueness at the actual indices. -/
private theorem repeatedUnique : repeatedSplit.StrictInteriorUnique :=
  Refinement.insert_firstSecond_strictInteriorUnique [] [triangle] ⟨a, a, c⟩ a 0
    (by decide) (by decide) (by decide) endpointSplit
    (Refinement.insert_firstSecond_strictInteriorUnique [] [] triangle a 0
      (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique triangle))

/-- A computed sequence preserves duplicate collapsed occurrences in its input. -/
example : ((LineSequence.build [(a, b), (b, c)] [⟨a, a, c⟩, ⟨a, a, c⟩, triangle]).refine
    [] [] repeatedSplit).StrictInteriorUnique :=
  (LineSequence.build [(a, b), (b, c)] [⟨a, a, c⟩, ⟨a, a, c⟩, triangle]).refine_strictInteriorUnique
    [] [] repeatedSplit repeatedUnique

end TestPurelib.Geometry.TriangleCutInteriorUnique
