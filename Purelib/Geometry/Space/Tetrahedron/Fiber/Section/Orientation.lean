module

public import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Tactic.Ring

/-!
# Oriented determinants of tetrahedral section triangles

Orient the vertices of each linear section triangle by the order of the
original tetrahedral basis. The signed determinant at an original
reference vertex factors into that basis determinant and the actual
affine edge clocks of the section corners.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Displacement from the original edge start transports through the same affine parameter. -/
private theorem edgePoint_displacement (first last : Vector3 Rational) (time : Rational) :
    Vector3.displacement first (edgePoint first last time) =
      Vector3.scale time (Vector3.displacement first last) := by
  apply Vector3.ext <;> unfold edgePoint Vector3.displacement Vector3.add Vector3.scale <;> ring1

/-- The original reference displacement distributes over the two actual edge endpoints. -/
private theorem edgePoint_from_reference (reference first last : Vector3 Rational) (time : Rational) :
    Vector3.displacement reference (edgePoint first last time) =
      Vector3.add (Vector3.scale (1 - time) (Vector3.displacement reference first))
        (Vector3.scale time (Vector3.displacement reference last)) := by
  apply Vector3.ext <;> unfold edgePoint Vector3.displacement Vector3.add Vector3.scale <;> ring1

/-- The three edges issuing from one vertex give the triangle's orientation factor. -/
public theorem cone_triangle_determinant (apex first second third : Vector3 Rational)
    (firstTime secondTime thirdTime : Rational) :
    referenceDeterminant apex (edgePoint apex first firstTime) (edgePoint apex second secondTime)
        (edgePoint apex third thirdTime) =
      (firstTime * secondTime * thirdTime) * referenceDeterminant apex first second third := by
  unfold referenceDeterminant
  rewrite [edgePoint_displacement, edgePoint_displacement, edgePoint_displacement]
  unfold Vector3.determinant Vector3.scale
  ring1

/-- The first triangle of the fixed quadrilateral diagonal has the same original orientation factor. -/
public theorem quadrilateral_first_determinant (a b c d : Vector3 Rational)
    (ac ad bd : Rational) :
    referenceDeterminant a (edgePoint a c ac) (edgePoint a d ad) (edgePoint b d bd) =
      (ac * ad * (1 - bd)) * referenceDeterminant a b c d := by
  unfold referenceDeterminant
  rewrite [edgePoint_displacement, edgePoint_displacement, edgePoint_from_reference]
  unfold Vector3.determinant Vector3.add Vector3.scale
  ring1

/-- The second triangle of the same quadrilateral diagonal has a positive clock factor. -/
public theorem quadrilateral_second_determinant (a b c d : Vector3 Rational)
    (ac bd bc : Rational) :
    referenceDeterminant a (edgePoint a c ac) (edgePoint b d bd) (edgePoint b c bc) =
      (ac * bd * (1 - bc)) * referenceDeterminant a b c d := by
  unfold referenceDeterminant
  rewrite [edgePoint_displacement, edgePoint_from_reference, edgePoint_from_reference]
  unfold Vector3.determinant Vector3.add Vector3.scale
  ring1

end Purelib.Geometry.Space.Tetrahedron
