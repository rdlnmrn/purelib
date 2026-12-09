module

public import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Polynomial.Geometry.Grid.CellBoundary

/-! Original grid memberships make exact endpoint readings identify the
complete retained cell, including its original line-clearance payloads.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell

open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.CellBoundary.Cell (intervals_mem)
open Purelib.Geometry.Rational

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {first second : Cell polynomial ambient}

/-- Two cells of the same clear grid with equal lower-left coordinates are equal. -/
theorem eq_of_lower (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells)
    (horizontal : first.box.xLower = second.box.xLower) (vertical : first.box.yLower = second.box.yLower) :
    first = second :=
  congrArg₂ Cell.mk
    (AxisNeighbors.eq_of_lower grid.vertical_ordered (intervals_mem first firstMember).1
      (intervals_mem second secondMember).1 horizontal)
    (AxisNeighbors.eq_of_lower grid.horizontal_ordered (intervals_mem first firstMember).2
      (intervals_mem second secondMember).2 vertical)

/-- Two cells of the same clear grid with equal left and top coordinates are equal. -/
theorem eq_of_left_top (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells)
    (horizontal : first.box.xLower = second.box.xLower) (vertical : first.box.yUpper = second.box.yUpper) :
    first = second :=
  congrArg₂ Cell.mk
    (AxisNeighbors.eq_of_lower grid.vertical_ordered (intervals_mem first firstMember).1
      (intervals_mem second secondMember).1 horizontal)
    (AxisNeighbors.eq_of_upper grid.horizontal_ordered (intervals_mem first firstMember).2
      (intervals_mem second secondMember).2 vertical)

/-- Two cells of the same clear grid with equal right and bottom coordinates are equal. -/
theorem eq_of_right_bottom (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells)
    (horizontal : first.box.xUpper = second.box.xUpper) (vertical : first.box.yLower = second.box.yLower) :
    first = second :=
  congrArg₂ Cell.mk
    (AxisNeighbors.eq_of_upper grid.vertical_ordered (intervals_mem first firstMember).1
      (intervals_mem second secondMember).1 horizontal)
    (AxisNeighbors.eq_of_lower grid.horizontal_ordered (intervals_mem first firstMember).2
      (intervals_mem second secondMember).2 vertical)

/-- Decide equality of two retained cells using their exact lower-left coordinates and same grid memberships. -/
@[expose] def decideEq (first second : Cell polynomial ambient)
    (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells) : Decidable (first = second) :=
  if horizontal : first.box.xLower = second.box.xLower then
    if vertical : first.box.yLower = second.box.yLower then
      .isTrue (eq_of_lower firstMember secondMember horizontal vertical)
    else .isFalse (fun equal => vertical (congrArg (fun cell => cell.box.yLower) equal))
  else .isFalse (fun equal => horizontal (congrArg (fun cell => cell.box.xLower) equal))

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
