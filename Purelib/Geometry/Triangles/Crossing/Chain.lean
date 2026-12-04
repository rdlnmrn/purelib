module

public import Purelib.Geometry.Triangles.Crossing
public import Purelib.Topology.Mesh.CoordinateTriangulation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Crossings of an ordered triangle chain

A nonzero signed sum selects an occurrence in the original ordered list.
The selected triangle keeps its original corners and barycentric witness.
-/

public section

namespace Purelib.Geometry.Triangles.Crossing.Chain

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read a retained coordinate as its rational plane point. -/
@[expose] def point (value : Canonical) : Point Rational := ⟨value.re, value.im⟩

/-- The crossing of the actual three corners of a coordinate triangle. -/
@[expose] def reading (query : Point Rational) (face : CoordinateTriangle) : Int :=
  triangle query (point face.first) (point face.second) (point face.third)

/-- Add the signed crossings in the original list order. -/
@[expose] def sum (query : Point Rational) : List CoordinateTriangle → Int
  | [] => 0
  | face :: rest => reading query face + sum query rest

set_option genInjectivity false in
/-- An original list position with its nonzero crossing and its actual barycentric containment. -/
structure Selection (query : Point Rational) (faces : List CoordinateTriangle) where
  /-- Position in the original ordered list, including repeated occurrences. -/
  index : Fin faces.length
  /-- The crossing of the face at that position is nonzero. -/
  nonzero : reading query (faces[index.val]'index.isLt) ≠ 0
  /-- The query has nonnegative barycentric weights at those same original corners. -/
  contains : LiesOnTriangle query (point (faces[index.val]'index.isLt).first)
    (point (faces[index.val]'index.isLt).second) (point (faces[index.val]'index.isLt).third)

constructive_injectivity Selection

/-- Select the first nonzero crossing from a chain with nonzero total.

The recursion follows the supplied list and carries the exact original index.
The triangle crossing theorem supplies the nonnegative barycentric witness.
-/
@[expose] def select (query : Point Rational) : (faces : List CoordinateTriangle) →
    sum query faces ≠ 0 → Selection query faces
  | [], nonzero => (nonzero rfl).elim
  | face :: rest, nonzero =>
      if head : reading query face ≠ 0 then
        ⟨⟨0, Nat.zero_lt_succ _⟩, head, contains_of_crossing _ _ _ _ head⟩
      else
        let tailNonzero : sum query rest ≠ 0 := by
          intro zero
          apply nonzero
          change reading query face + sum query rest = 0
          have headZero : reading query face = 0 := Decidable.not_not.mp head
          rw [headZero, zero]
          rfl
        let chosen := select query rest tailNonzero
        ⟨chosen.index.succ, chosen.nonzero, chosen.contains⟩

end Purelib.Geometry.Triangles.Crossing.Chain
