module

import Purelib.Geometry.Triangles.InteriorPoint.Overlap
meta import Purelib.Geometry.Triangles.InteriorPoint.Overlap
meta import Purelib.Data.Rat.Fraction

/-! Ordinary-import regressions for shared strict rational triangle points. -/

namespace TestPurelib.Geometry.TriangleInteriorOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.InteriorPoint

/-- Arbitrary points retain the original triangle's coordinate factory inputs. -/
example (point a b c : Point Rational) :
    affineCoordinates point a b c =
      LiesOnTriangle.cornerCoordinates (displacement c a) (displacement c b)
        (displacement c point) (positionDeterminant (displacement c a) (displacement c b)) :=
  affineCoordinates_factory point a b c

private def a : Point Rational := ⟨0, 0⟩
private def b : Point Rational := ⟨12, 0⟩
private def c : Point Rational := ⟨0, 12⟩
private def d : Point Rational := ⟨-3, -3⟩
private def e : Point Rational := ⟨6, -3⟩
private def f : Point Rational := ⟨-3, 6⟩
private def midpoint : Point Rational := ⟨3 / 2, 0⟩

/-- The supplied original vertex, with its actual closed coordinates. -/
private def vertex : LiesOnTriangle.Weights a a b c :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

/-- A genuine point on the original first edge, including its exact weights. -/
private def edge : LiesOnTriangle.Weights midpoint a b c :=
  ⟨⟨7 / 8, by decide⟩, ⟨1 / 8, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

/-- The vertex has positive coordinates in the second original triangle. -/
private def vertexInside : InteriorPoint d e f :=
  ofWeights d e f (1 / 3) (1 / 3) (1 / 3) (by decide) (by decide) (by decide) (by decide)

/-- The edge point has positive coordinates in the second original triangle. -/
private def edgeInside : InteriorPoint d e f :=
  ofWeights d e f (1 / 6) (1 / 2) (1 / 3) (by decide) (by decide) (by decide) (by decide)

/-- The same edge point with the opposite orientation of the second triangle. -/
private def reverseInside : InteriorPoint d f e :=
  ofWeights d f e (1 / 6) (1 / 3) (1 / 2) (by decide) (by decide) (by decide) (by decide)

private def vertexOverlap := sharedPoint vertex vertexInside (by decide) (by decide)
private def edgeOverlap := sharedPoint edge edgeInside (by decide) (by decide)
private def reverseOverlap := sharedPoint edge reverseInside (by decide) (by decide)

/-- The same supplied edge point is the final endpoint of another original edge. -/
private def endVertex : LiesOnTriangle.Weights midpoint a midpoint c :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

private def endOverlap := sharedPoint endVertex edgeInside (by decide) (by decide)

/-- Strict barycentric weights alone allow a triangle with zero determinant. -/
private def collapsed : InteriorPoint d d d :=
  ofWeights d d d (1 / 3) (1 / 3) (1 / 3) (by decide) (by decide) (by decide) (by decide)

/-- A collapsed triangle has a strict-weight witness but zero original area. -/
example : 0 < collapsed.firstWeight ∧
    Purelib.Geometry.Plane.Point.Determinant.positionDeterminant
      (Purelib.Geometry.Plane.Point.Vector.displacement d d)
      (Purelib.Geometry.Plane.Point.Vector.displacement d d) = 0 :=
  ⟨collapsed.firstPositive, by decide⟩

/-- The construction really retains both equal strict points in either orientation. -/
example : vertexOverlap.first.point = vertexOverlap.second.point ∧
    edgeOverlap.first.point = edgeOverlap.second.point ∧
    reverseOverlap.first.point = reverseOverlap.second.point ∧
    endOverlap.first.point = endOverlap.second.point :=
  ⟨vertexOverlap.pointsEqual, edgeOverlap.pointsEqual, reverseOverlap.pointsEqual, endOverlap.pointsEqual⟩

/-- The original centroid is rejected by the second triangle's certified decision. -/
private def centroidOutside : Bool :=
  match LiesOnTriangle.decideMembership ⟨4, 4⟩ d e f with
  | .inside _ => false
  | .outside _ => true

/-- info: [true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval [centroidOutside, decide (0 < vertexOverlap.step), decide (vertexOverlap.step < 1),
  decide (vertexOverlap.first.point.x > 0), decide (vertexOverlap.first.point.y > 0),
  decide (0 < edgeOverlap.step), decide (edgeOverlap.step < 1), decide (edgeOverlap.first.point.y > 0),
  reverseOverlap.step == edgeOverlap.step,
  reverseOverlap.first.point == edgeOverlap.first.point, decide (endOverlap.first.point.y > 0)]

end TestPurelib.Geometry.TriangleInteriorOverlap
