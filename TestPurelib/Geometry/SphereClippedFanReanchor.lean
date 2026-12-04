module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Orientation
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea

/-! # Clipped fan reanchoring clients -/

namespace TestPurelib.Geometry.SphereClippedFanReanchor

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- Arbitrary original coordinates reverse their actual clipped reading. -/
private theorem reverse (box : Box) (a b c : Canonical) :
    cellArea box ⟨a, c, b⟩ = -cellArea box ⟨a, b, c⟩ :=
  cellArea_reverse box a b c

/-- A closed-triangle anchor supplies the three actual ordered readings. -/
private theorem member (box : Box) (o a b c : Canonical)
    (inside : LiesOnTriangle (ClippedTriangle.toPoint o) (ClippedTriangle.toPoint a)
      (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ :=
  cellArea_reanchor_of_member box o a b c inside

/-- A repeated original vertex is included in the independent reversal law. -/
private theorem coincident (box : Box) (a b : Canonical) :
    cellArea box ⟨a, a, b⟩ = -cellArea box ⟨a, b, a⟩ :=
  cellArea_reverse box a b a

/-- A crossing of the second original pairing gives the same ordered fan reading. -/
private theorem other_crossing (box : Box) (o a b c : Canonical)
    (crossing : BoxRefinement.DiagonalCrossing o a c b) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ :=
  cellArea_reanchor_of_four_point_alternative box o a b c
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨crossing⟩))))))

/-- Arbitrary coordinates require no containment or crossing premise. -/
private theorem arbitrary (box : Box) (o a b c : Canonical) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ :=
  cellArea_reanchor box o a b c

/-- Reversed and coincident coordinates retain their original ordered occurrences. -/
private theorem reversed_coincident (box : Box) (o a b : Canonical) :
    cellArea box ⟨o, b, a⟩ + cellArea box ⟨o, a, a⟩ + cellArea box ⟨o, a, b⟩ =
      cellArea box ⟨b, a, a⟩ :=
  cellArea_reanchor box o b a a

/-- Arbitrary native ordered vertices retain their actual four cut occurrences. -/
private theorem four_vertices (box : Box) (o a b c d : Point Rational) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (CoordinateFan.triangles o [a, b, c, d])) =
      cellArea box (CoordinateFan.triangle a b c) + cellArea box (CoordinateFan.triangle a c d) :=
  cellArea_four_vertex_fan box o a b c d

/-- Reversed traversal with a repeated endpoint retains that repeated occurrence. -/
private theorem reversed_repeated (box : Box) (o a c d : Point Rational) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (CoordinateFan.triangles o [a, d, c, a])) =
      cellArea box (CoordinateFan.triangle a d c) + cellArea box (CoordinateFan.triangle a c a) :=
  cellArea_four_vertex_fan box o a d c a

end TestPurelib.Geometry.SphereClippedFanReanchor
