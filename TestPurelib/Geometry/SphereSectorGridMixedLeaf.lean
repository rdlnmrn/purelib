module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.MixedLeaf
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.MixedLeaf
meta import Purelib.Data.Rat.Fraction

/-! Ordinary-import regression for an original mixed leaf and closed grid ties. -/

namespace TestPurelib.Geometry.SphereSectorGridMixedLeaf

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

private def originalTag : Tagged Box.unit := ⟨⟨0, 1 / 2⟩, by decide⟩

private def originalLeaf : Tagged.Mesh Box.unit := .leaf originalTag

/-- The original cut tree retains the actual tagged leaf. -/
example : originalLeaf = .leaf originalTag := rfl

private def first : Point Rational := ⟨0, 1 / 2⟩
private def middle : Point Rational := ⟨1 / 2, 1 / 2⟩
private def last : Point Rational := ⟨1, 1⟩

/-- The actual leaf's first and last points disagree on disk membership. -/
example : Box.unit.Contains ⟨first.x, first.y⟩ ∧ Box.unit.Contains ⟨last.x, last.y⟩ ∧
    InDisk first ∧ ¬ InDisk last := by decide

private def path : Grid.CellPath (n := 2) 0 Box.unit first [middle, last] :=
  .cons ⟨(0, 0), by decide, by decide, by decide, by decide⟩
    (.cons ⟨(1, 1), by decide, by decide, by decide, by decide⟩ (.nil last (by decide)))

private def grid : Grid.BoundaryGrid 2 := Grid.BoundaryGrid.build 2 (by decide)

private def mixed : Grid.MixedCell grid 0 Box.unit :=
  grid.mixedOfCellPath 0 Box.unit path (by decide) (by decide)

/-- The selected original circle-cell index retains both mixed points in the original leaf. -/
example : Box.unit.Contains ⟨mixed.insidePoint.x, mixed.insidePoint.y⟩ ∧
    Box.unit.Contains ⟨mixed.outsidePoint.x, mixed.outsidePoint.y⟩ ∧
    Grid.QuadrantContains 0 mixed.index mixed.insidePoint ∧
    Grid.QuadrantContains 0 mixed.index mixed.outsidePoint ∧
    InDisk mixed.insidePoint ∧ ¬ InDisk mixed.outsidePoint ∧ mixed.index ∈ grid.circleCells :=
  ⟨mixed.insideBox, mixed.outsideBox, mixed.insideSquare, mixed.outsideSquare,
    mixed.disk, mixed.outside, mixed.circle⟩

/-- The actual unit-box leaf lies in the original unrotated unit quadrant. -/
private theorem unitLeaf_inQuadrant (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    (0 ≤ (Quadrant.unrotate 0 point).x ∧
      (Quadrant.unrotate 0 point).x ≤ 1) ∧
    (0 ≤ (Quadrant.unrotate 0 point).y ∧
      (Quadrant.unrotate 0 point).y ≤ 1) :=
  ⟨⟨inside.1, inside.2.1⟩, ⟨inside.2.2.1, inside.2.2.2⟩⟩

/-- Run the complete finite construction on the original mixed unit leaf. -/
private def unitMixed : Grid.MixedCell grid 0 Box.unit :=
  grid.mixedOfLeaf 0 Box.unit unitLeaf_inQuadrant first last (by decide) (by decide) (by decide) (by decide)

/-- Both returned points belong to the actual original leaf and original circle cell. -/
example : Box.unit.Contains ⟨unitMixed.insidePoint.x, unitMixed.insidePoint.y⟩ ∧
    Box.unit.Contains ⟨unitMixed.outsidePoint.x, unitMixed.outsidePoint.y⟩ ∧
    Grid.QuadrantContains 0 unitMixed.index unitMixed.insidePoint ∧
    Grid.QuadrantContains 0 unitMixed.index unitMixed.outsidePoint ∧
    InDisk unitMixed.insidePoint ∧ ¬ InDisk unitMixed.outsidePoint ∧ unitMixed.index ∈ grid.circleCells :=
  ⟨unitMixed.insideBox, unitMixed.outsideBox, unitMixed.insideSquare, unitMixed.outsideSquare,
    unitMixed.disk, unitMixed.outside, unitMixed.circle⟩

/-- info: (1, 0, true, true, true, true) -/
#guard_msgs in
#eval (unitMixed.index.1.val, unitMixed.index.2.val,
  unitMixed.insidePoint.x == (1 / 2 : Rational), unitMixed.insidePoint.y == (1 / 2 : Rational),
  unitMixed.outsidePoint.x == (1 : Rational), unitMixed.outsidePoint.y == (1 / 2 : Rational))

private def rotatedLeafBox : Box := ⟨-1, 0, 1, 1, by decide, by decide⟩
private def rotatedTag : Tagged rotatedLeafBox := ⟨⟨0, 1⟩, by decide⟩
private def rotatedLeaf : Tagged.Mesh rotatedLeafBox := .leaf rotatedTag

/-- The second original mesh has zero height and retains its actual tag. -/
example : rotatedLeaf = .leaf rotatedTag ∧ rotatedLeafBox.yLower = rotatedLeafBox.yUpper := ⟨rfl, rfl⟩

/-- The degenerate original leaf lies in its first-quarter rotated unit quadrant. -/
private theorem rotatedLeaf_inQuadrant (point : Point Rational)
    (inside : rotatedLeafBox.Contains ⟨point.x, point.y⟩) :
    (0 ≤ (Quadrant.unrotate 1 point).x ∧
      (Quadrant.unrotate 1 point).x ≤ 1) ∧
    (0 ≤ (Quadrant.unrotate 1 point).y ∧
      (Quadrant.unrotate 1 point).y ≤ 1) := by
  have low := Arithmetic.neg_le_neg_direct inside.2.1
  have high := Arithmetic.neg_le_neg_direct inside.1
  change -(0 : Rational) ≤ -point.x at low
  change -point.x ≤ -(-1 : Rational) at high
  have zero : -(0 : Rational) = 0 := by decide
  have one : -(-1 : Rational) = 1 := by decide
  rewrite [zero] at low
  rewrite [one] at high
  exact ⟨⟨(by decide : (0 : Rational) ≤ 1).trans inside.2.2.1, inside.2.2.2⟩, low, high⟩

private def rotatedMixed : Grid.MixedCell grid 1 rotatedLeafBox :=
  grid.mixedOfLeaf 1 rotatedLeafBox rotatedLeaf_inQuadrant ⟨0, 1⟩ ⟨-1 / 2, 1⟩
    (by decide) (by decide) (by decide) (by decide)

/-- The original circle point and outside point generate a cell in the rotated zero-width leaf. -/
example : rotatedLeafBox.Contains ⟨rotatedMixed.insidePoint.x, rotatedMixed.insidePoint.y⟩ ∧
    rotatedLeafBox.Contains ⟨rotatedMixed.outsidePoint.x, rotatedMixed.outsidePoint.y⟩ ∧
    rotatedMixed.index ∈ grid.circleCells :=
  ⟨rotatedMixed.insideBox, rotatedMixed.outsideBox, rotatedMixed.circle⟩

/-- info: (1, 0, true, true, true, true) -/
#guard_msgs in
#eval (rotatedMixed.index.1.val, rotatedMixed.index.2.val,
  rotatedMixed.insidePoint.x == (0 : Rational), rotatedMixed.insidePoint.y == (1 : Rational),
  rotatedMixed.outsidePoint.x == (-1 / 2 : Rational), rotatedMixed.outsidePoint.y == (1 : Rational))

end TestPurelib.Geometry.SphereSectorGridMixedLeaf
