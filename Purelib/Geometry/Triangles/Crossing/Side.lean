module

public import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.Ring

/-! # Signed sides of rational triangle edges -/

public section

namespace Purelib.Geometry.Triangles.Crossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- The signed determinant of the original edge and the ray origin. -/
@[expose] def side (point first last : Point Rational) : Rational :=
  positionDeterminant (displacement first last) (displacement first point)

/-- Reversing an original edge reverses its signed determinant. -/
theorem side_reverse (point first last : Point Rational) :
    side point last first = -side point first last := by
  dsimp only [side, positionDeterminant, displacement]
  ring1

end Purelib.Geometry.Triangles.Crossing
