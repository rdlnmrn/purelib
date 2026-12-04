module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

/-! Ordinary-import clients for original disk-sector grids. -/

namespace TestPurelib.Geometry.SphereSectorGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- A unit grid has its single square as a circle candidate. -/
example : (Sector.Grid.crossings 1).length = 1 := by decide

/-- The two by two grid retains three candidates. -/
example : (Sector.Grid.crossings 2).length = 3 := by decide

/-- The three by three grid retains five candidates. -/
example : (Sector.Grid.crossings 3).length = 5 := by decide

/-- The four by four grid retains seven candidates. -/
example : (Sector.Grid.crossings 4).length = 7 := by decide

/-- The circle tangent at the unit-axis endpoint is retained. -/
example : Sector.Grid.Crossing ((1, 0) : Sector.Grid.Index 2) := by decide

/-- A square wholly near the origin is not a circle candidate. -/
example : ¬ Sector.Grid.Crossing ((0, 0) : Sector.Grid.Index 3) := by decide

/-- The original shared-axis point remains in both adjacent closed sectors. -/
example : Sector.Contains 0 (⟨1, 0⟩ : Point Rational) ∧
    Sector.Contains 3 (⟨1, 0⟩ : Point Rational) := by decide

/-- A square is read through the original inverse quarter rotation. -/
example : Sector.Grid.QuadrantContains 1 ((0, 0) : Sector.Grid.Index 2)
    (⟨-1 / 2, 1 / 2⟩ : Point Rational) := by decide

/-- Both remaining original quadrants retain their actual rotated interior points. -/
example : Sector.Contains 2 (⟨-1 / 2, -1 / 2⟩ : Point Rational) ∧
    Sector.Contains 3 (⟨1 / 2, -1 / 2⟩ : Point Rational) := by decide

/-- Every grid square has the area of its actual rational endpoints. -/
example {n : Nat} (index : Sector.Grid.Index n) :
    (Sector.Grid.upper index.1 - Sector.Grid.lower index.1) *
      (Sector.Grid.upper index.2 - Sector.Grid.lower index.2) = Sector.Grid.area n :=
  Sector.Grid.area_eq_widths index

/-- The original finite selector covers an off-boundary rational point. -/
example : Sector.Grid.Contains
    (Sector.Grid.squareContaining (n := 4) (by decide) (⟨1 / 3, 2 / 3⟩ : Point Rational))
    (⟨1 / 3, 2 / 3⟩ : Point Rational) :=
  Sector.Grid.squareContaining_contains (by decide) _ (by decide) (by decide)

/-- Closed unit-square endpoints are covered by their original grid squares. -/
example : Sector.Grid.Contains
    (Sector.Grid.squareContaining (n := 2) (by decide) (⟨1, 1⟩ : Point Rational))
    (⟨1, 1⟩ : Point Rational) :=
  Sector.Grid.squareContaining_contains (by decide) _ (by decide) (by decide)

/-- The original half-turned chart point is covered by its own quadrant-grid selector. -/
example : Sector.Grid.QuadrantContains 2
    (Sector.Grid.quadrantSquareContaining (n := 2) (by decide) 2 (⟨-1 / 2, -1 / 2⟩ : Point Rational))
    (⟨-1 / 2, -1 / 2⟩ : Point Rational) :=
  Sector.Grid.quadrantSquareContaining_contains (by decide) 2 _ (by decide) (by decide)

/-- Every mixed original square is retained for any positive grid size and quadrant. -/
example {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Sector.Grid.Index n)
    (inside outside : Point Rational)
    (insideSquare : Sector.Grid.QuadrantContains quarter index inside)
    (outsideSquare : Sector.Grid.QuadrantContains quarter index outside)
    (sector : Sector.Contains quarter inside) (outsideDisk : ¬ InDisk outside) :
    index ∈ Sector.Grid.crossings n :=
  (Sector.Grid.mem_crossings index).mpr
    (Sector.Grid.quadrant_crossing_of_mixed positive quarter index inside outside
      insideSquare outsideSquare sector.1 outsideDisk)

/-- The actual candidate square area satisfies the uniform bound at every positive grid size. -/
example {n : Nat} (positive : 0 < n) :
    Sector.Grid.crossingArea n ≤ (4 : Rational) / (n : Rational) :=
  Sector.Grid.crossingArea_le positive

/-- The original shared-axis point is retained by the separately enumerated strip. -/
example : ((1, 0) : Sector.Grid.Index 2) ∈ Sector.Grid.axisSquares 2 := by decide

/-- A square containing an original axis point lies in the retained strip in every quadrant. -/
example {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Sector.Grid.Index n)
    (point : Point Rational) (inside : Sector.Grid.QuadrantContains quarter index point)
    (axis : point.x = 0 ∨ point.y = 0) : index ∈ Sector.Grid.axisSquares n :=
  (Sector.Grid.mem_axisSquares index).mpr
    (Sector.Grid.quadrant_axisStrip_of_square positive quarter index point inside axis)

/-- The two original axis strips have a separate uniform area payment. -/
example {n : Nat} (positive : 0 < n) :
    Sector.Grid.axisArea n ≤ (2 : Rational) / (n : Rational) := Sector.Grid.axisArea_le positive

/-- The concrete retained grid computes the same three original circle candidates. -/
example : ((Sector.Grid.BoundaryGrid.build 2 (by decide)).circleCells).length = 3 := by decide

/-- Both payments are read from the same retained grid and its two cached lists. -/
example {n : Nat} (grid : Sector.Grid.BoundaryGrid n) :
    grid.circleArea ≤ (4 : Rational) / (n : Rational) ∧
      grid.axisArea ≤ (2 : Rational) / (n : Rational) :=
  ⟨grid.circleArea_le, grid.axisArea_le⟩

end TestPurelib.Geometry.SphereSectorGrid
