module

import Purelib.Geometry.Triangles.Quadrance.Rational.Bounds
import Purelib.Tactic.Ring

/-! Ordinary-import clients of the closed-triangle quadrance bound. -/

namespace TestPurelib.Geometry.TriangleBarycentricQuadrance

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Quadrance.Rational.Bounds

/-- Arbitrary data use the actual original three quadrances. -/
example (tag point a b c : Point Rational) (bound : Rational)
    (inside : LiesOnTriangle point a b c)
    (ha : Quadrance.quadrance tag a ≤ bound)
    (hb : Quadrance.quadrance tag b ≤ bound)
    (hc : Quadrance.quadrance tag c ≤ bound) : Quadrance.quadrance tag point ≤ bound :=
  quadrance_le_of_liesOnTriangle tag point a b c bound inside ha hb hc

/-- The reversed scalar differences used by distance clients have the same bound. -/
example (tag point a b c : Point Rational) (bound : Rational)
    (inside : LiesOnTriangle point a b c)
    (ha : (tag.x - a.x) ^ 2 + (tag.y - a.y) ^ 2 ≤ bound)
    (hb : (tag.x - b.x) ^ 2 + (tag.y - b.y) ^ 2 ≤ bound)
    (hc : (tag.x - c.x) ^ 2 + (tag.y - c.y) ^ 2 ≤ bound) :
    (tag.x - point.x) ^ 2 + (tag.y - point.y) ^ 2 ≤ bound := by
  have orientation (p : Point Rational) : Quadrance.quadrance tag p =
      (tag.x - p.x) ^ 2 + (tag.y - p.y) ^ 2 := by
    unfold Quadrance.quadrance
    ring1
  have result := quadrance_le_of_liesOnTriangle tag point a b c bound inside
    ((orientation a).trans_le ha) ((orientation b).trans_le hb) ((orientation c).trans_le hc)
  exact (orientation point).symm ▸ result

/-- Zero weights allow a vertex of a collinear triangle. -/
example : Quadrance.quadrance (⟨1, 0⟩ : Point Rational) ⟨1, 0⟩ ≤ 1 := by
  apply quadrance_le_of_liesOnTriangle _ _ ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ 1
  · exact LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · decide
  · decide
  · decide

/-- Coincident vertices are allowed, with zero barycentric weights. -/
example (tag vertex : Point Rational) (bound : Rational)
    (h : Quadrance.quadrance tag vertex ≤ bound) : Quadrance.quadrance tag vertex ≤ bound := by
  apply quadrance_le_of_liesOnTriangle tag vertex vertex vertex vertex bound
  · apply LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide)
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · exact h
  · exact h
  · exact h

end TestPurelib.Geometry.TriangleBarycentricQuadrance
