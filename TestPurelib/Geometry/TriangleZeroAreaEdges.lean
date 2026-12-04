module

import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.Crossing

namespace TestPurelib.Geometry.TriangleZeroAreaEdges

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles

/-- An arbitrary zero-area member has a parameter on one of its original edges. -/
example (point first second third : Point Rational)
    (zero : Crossing.side third first second = 0)
    (member : LiesOnTriangle point first second third) :
    ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - t) first t second = point ∨
       Affine.affineCombination (1 - t) second t third = point ∨
       Affine.affineCombination (1 - t) third t first = point) :=
  LiesOnTriangle.zero_area_edge zero member

end TestPurelib.Geometry.TriangleZeroAreaEdges
