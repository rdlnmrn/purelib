module

import Purelib.Geometry.Triangles.BoxSeparation.Diagonal

/-! Ordinary-import clients classify points on both sides of the original diagonal and on it. -/

namespace TestPurelib.Geometry.TriangleBoxDiagonalInterior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxSeparation
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- A strict point below the diagonal. -/
private def belowPoint : Point Rational := ⟨3 / 4, 1 / 4⟩
/-- A strict point above the diagonal. -/
private def abovePoint : Point Rational := ⟨1 / 4, 3 / 4⟩
/-- A strict box point on the diagonal. -/
private def tiePoint : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- The unit box is proper. -/
private theorem proper : Box.unit.Proper := ⟨by decide, by decide⟩
/-- The lower point lies strictly inside the box. -/
private theorem belowInside : Box.unit.StrictContains ⟨belowPoint.x, belowPoint.y⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The upper point lies strictly inside the box. -/
private theorem aboveInside : Box.unit.StrictContains ⟨abovePoint.x, abovePoint.y⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The diagonal point lies strictly inside the box. -/
private theorem tieInside : Box.unit.StrictContains ⟨tiePoint.x, tiePoint.y⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The lower strict point selects the lower original corner triple and retains the point. -/
theorem below :
    match classifyDiagonal Box.unit proper belowPoint belowInside with
    | .below _ interior _ => interior.point = belowPoint
    | .above .. => False
    | .tie .. => False := by
  cases classifyDiagonal Box.unit proper belowPoint belowInside with
  | below negative interior same => exact same
  | above positive interior same =>
      exact (by decide : ¬ 0 < side belowPoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit))) positive
  | tie zero =>
      exact (by decide : side belowPoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit)) ≠ 0) zero

/-- The upper strict point selects the upper original corner triple and retains the point. -/
theorem above :
    match classifyDiagonal Box.unit proper abovePoint aboveInside with
    | .below .. => False
    | .above _ interior _ => interior.point = abovePoint
    | .tie .. => False := by
  cases classifyDiagonal Box.unit proper abovePoint aboveInside with
  | below negative interior same =>
      exact (by decide : ¬ side abovePoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit)) < 0) negative
  | above positive interior same => exact same
  | tie zero =>
      exact (by decide : side abovePoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit)) ≠ 0) zero

/-- The diagonal point selects the separate equality outcome. -/
theorem tie :
    match classifyDiagonal Box.unit proper tiePoint tieInside with
    | .below .. => False
    | .above .. => False
    | .tie _ => side tiePoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit)) = 0 := by
  cases classifyDiagonal Box.unit proper tiePoint tieInside with
  | below negative interior same =>
      exact (by decide : ¬ side tiePoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit)) < 0) negative
  | above positive interior same =>
      exact (by decide : ¬ 0 < side tiePoint (point (Corners.lowerLeft Box.unit))
        (point (Corners.upperRight Box.unit))) positive
  | tie zero => exact zero

end TestPurelib.Geometry.TriangleBoxDiagonalInterior
