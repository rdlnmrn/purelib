module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceSum

import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Independent original cap-source enclosures

The original cap-cell ranges compare on common dyadic children and contain
the ordered tag total from the same supplied reading.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Box.Cell (boxIntegrationCells)
open Purelib.Integration.Box.Common (Entry entries)

/-- Cap source ranges from two original squares overlap at each common child.

The child retains both indexed grid owners. Its lower corner belongs to both
closed parent squares, including when the child has zero content; each source
bound uses the cache of its own original reading.
-/
theorem Reading.commonCapCell_ranges {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth)
    (entry : Entry (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))) :
    let leftCell := Cell.build quarter (Grid.leftIndex left.grid.positive entry)
    let rightCell := Cell.build quarter (Grid.rightIndex right.grid.positive entry)
    (left.capCell leftCell).lower ≤ (right.capCell rightCell).upper ∧
      (right.capCell rightCell).lower ≤ (left.capCell leftCell).upper := by
  let point : Canonical := ⟨entry.box.xLower, entry.box.yLower⟩
  have inside : entry.box.Contains point := ⟨le_rfl, entry.box.x_valid, le_rfl, entry.box.y_valid⟩
  have leftParent := entry.refines_left.contains inside
  have rightParent := entry.refines_right.contains inside
  have leftParents := Grid.left_parents left.grid.positive entry
  have rightParents := Grid.right_parents right.grid.positive entry
  change entry.horizontal.val.leftOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.leftOwner.parent.finish ∧
    entry.vertical.val.leftOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.leftOwner.parent.finish at leftParent
  change entry.horizontal.val.rightOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.rightOwner.parent.finish ∧
    entry.vertical.val.rightOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.rightOwner.parent.finish at rightParent
  rw [leftParents.1, leftParents.2] at leftParent
  rw [rightParents.1, rightParents.2] at rightParent
  have leftSource := left.capCell_source (Cell.build quarter (Grid.leftIndex left.grid.positive entry)) point
    ((left.squareBox_contains _ point).mpr leftParent)
  have rightSource := right.capCell_source (Cell.build quarter (Grid.rightIndex right.grid.positive entry)) point
    ((right.squareBox_contains _ point).mpr rightParent)
  exact ⟨leftSource.1.trans rightSource.2, rightSource.1.trans leftSource.2⟩

/-- The saved original tag lies in the cap source range of its original square. -/
theorem Reading.capCell_tag {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (cell : Cell quarter (2 ^ depth)) :
    (reading.capCell cell).lower ≤ capReading quarter (reading.pieceTag cell) ∧
      capReading quarter (reading.pieceTag cell) ≤ (reading.capCell cell).upper := by
  apply reading.capCell_source cell
  rw [reading.pieceTag_eq]
  exact (reading.squareBox_contains _ _).mpr (corner_contains reading.grid.positive cell.index)

/-- The cap lower endpoint is the ordered sum of the original square bounds. -/
private theorem Reading.capBound_lower_eq {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.capBound.lower = ((Grid.squares (2 ^ depth)).map (fun index =>
      Grid.area (2 ^ depth) * (reading.capCell (Cell.build quarter index)).lower)).sum := by
  have fold : ∀ indices : List (Grid.Index (2 ^ depth)),
      Purelib.Integration.lowerIntegral (boxIntegrationCells ((indices.map (Cell.build quarter)).map reading.capCell)) =
        (indices.map (fun index => Grid.area (2 ^ depth) *
          (reading.capCell (Cell.build quarter index)).lower)).sum := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change Box.Content.boxContent (reading.capCell (Cell.build quarter index)).box *
            (reading.capCell (Cell.build quarter index)).lower +
          Purelib.Integration.lowerIntegral
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.capCell)) = _
        rw [reading.capCell_box, reading.squareBox_content, ih]
        rfl
  change Purelib.Integration.lowerIntegral (boxIntegrationCells (reading.cells.map reading.capCell)) = _
  rw [reading.cells_eq, reading.grid.cells_eq]
  exact fold _

/-- The cap upper endpoint is the ordered sum of the original square bounds. -/
private theorem Reading.capBound_upper_eq {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.capBound.upper = ((Grid.squares (2 ^ depth)).map (fun index =>
      Grid.area (2 ^ depth) * (reading.capCell (Cell.build quarter index)).upper)).sum := by
  have fold : ∀ indices : List (Grid.Index (2 ^ depth)),
      Purelib.Integration.upperIntegral (boxIntegrationCells ((indices.map (Cell.build quarter)).map reading.capCell)) =
        (indices.map (fun index => Grid.area (2 ^ depth) *
          (reading.capCell (Cell.build quarter index)).upper)).sum := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change Box.Content.boxContent (reading.capCell (Cell.build quarter index)).box *
            (reading.capCell (Cell.build quarter index)).upper +
          Purelib.Integration.upperIntegral
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.capCell)) = _
        rw [reading.capCell_box, reading.squareBox_content, ih]
        rfl
  change Purelib.Integration.upperIntegral (boxIntegrationCells (reading.cells.map reading.capCell)) = _
  rw [reading.cells_eq, reading.grid.cells_eq]
  exact fold _

/-- The lower endpoint of one original enclosure is below the other's upper endpoint.

The original square sums are regrouped over the same ordered common children.
Each child's nonnegative content pays the two source-valid parent ranges.
-/
theorem Reading.capBound_lower_le_upper {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth) :
    left.capBound.lower ≤ right.capBound.upper := by
  let tagged : Tagged quarter rightDepth := ⟨right, corner, corner_contains right.grid.positive⟩
  let lower (entry : Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))) : Rational :=
    Box.Content.boxContent entry.box *
      (left.capCell (Cell.build quarter (Grid.leftIndex left.grid.positive entry))).lower
  let upper (entry : Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))) : Rational :=
    Box.Content.boxContent entry.box *
      (right.capCell (Cell.build quarter (Grid.rightIndex right.grid.positive entry))).upper
  have compare : ∀ children : List (Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))), (children.map lower).sum ≤ (children.map upper).sum := by
    intro children
    induction children with
    | nil => exact le_rfl
    | cons head tail ih =>
        change lower head + (tail.map lower).sum ≤ upper head + (tail.map upper).sum
        exact Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (left.commonCapCell_ranges right head).1
            (Box.Content.boxContent_nonneg head.box)) ih
  have leftSplit := leftGridEntries_index_weighted (parentDepth := leftDepth) tagged
    (fun index => (left.capCell (Cell.build quarter index)).lower)
  have rightSplit := rightGridEntries_index_weighted (parentDepth := leftDepth) tagged
    (fun index => (right.capCell (Cell.build quarter index)).upper)
  change ((entries (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))).map lower).sum = _
    at leftSplit
  change ((entries (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))).map upper).sum = _
    at rightSplit
  rw [left.capBound_lower_eq, right.capBound_upper_eq, ← leftSplit, ← rightSplit]
  exact compare _

/-- Independently retained cap enclosures of the same quadrant overlap.

Both inequalities use the original finite source cells and their common
Cartesian children, without identifying either reading or assuming an integral.
-/
theorem Reading.capBounds_overlap {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth) :
    left.capBound.lower ≤ right.capBound.upper ∧ right.capBound.lower ≤ left.capBound.upper :=
  ⟨left.capBound_lower_le_upper right, right.capBound_lower_le_upper left⟩

/-- Finite weighted cap bounds preserve the original ordered tag fold. -/
private theorem Reading.capCells_fold_bounds {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cells : List (Cell quarter (2 ^ depth))) :
    Purelib.Integration.lowerIntegral
        (boxIntegrationCells (cells.map reading.capCell)) ≤
      cells.foldr (fun cell total => capReading quarter (reading.pieceTag cell) + total) 0 * Grid.area (2 ^ depth) ∧
    cells.foldr (fun cell total => capReading quarter (reading.pieceTag cell) + total) 0 * Grid.area (2 ^ depth) ≤
      Purelib.Integration.upperIntegral
        (boxIntegrationCells (cells.map reading.capCell)) := by
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := by
    have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
    exact Arithmetic.mul_nonneg_direct mesh mesh
  induction cells with
  | nil =>
      change (0 : Rational) ≤ 0 * Grid.area (2 ^ depth) ∧
        0 * Grid.area (2 ^ depth) ≤ 0
      have zero : (0 : Rational) * Grid.area (2 ^ depth) = 0 := by ring1
      rw [zero]
      exact ⟨le_rfl, le_rfl⟩
  | cons cell tail ih =>
      have box := reading.capCell_box cell
      have content : Box.Content.boxContent (reading.capCell cell).box = Grid.area (2 ^ depth) := by
        rw [box, reading.squareBox_content]
      have bounds := reading.capCell_tag cell
      have low := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.1 area
      have high := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 area
      change Box.Content.boxContent (reading.capCell cell).box * (reading.capCell cell).lower +
          Purelib.Integration.lowerIntegral
            (boxIntegrationCells (tail.map reading.capCell)) ≤ _ ∧
        _ ≤ Box.Content.boxContent (reading.capCell cell).box * (reading.capCell cell).upper +
          Purelib.Integration.upperIntegral
            (boxIntegrationCells (tail.map reading.capCell))
      rw [content]
      constructor
      · have step := Arithmetic.add_le_add_direct low ih.1
        have identity : Grid.area (2 ^ depth) * capReading quarter (reading.pieceTag cell) +
            tail.foldr (fun candidate total => capReading quarter (reading.pieceTag candidate) + total) 0 *
              Grid.area (2 ^ depth) =
            (capReading quarter (reading.pieceTag cell) +
              tail.foldr (fun candidate total => capReading quarter (reading.pieceTag candidate) + total) 0) *
                Grid.area (2 ^ depth) := by ring1
        exact step.trans_eq identity
      · have step := Arithmetic.add_le_add_direct high ih.2
        have identity : (capReading quarter (reading.pieceTag cell) +
            tail.foldr (fun candidate total => capReading quarter (reading.pieceTag candidate) + total) 0) *
              Grid.area (2 ^ depth) = Grid.area (2 ^ depth) * capReading quarter (reading.pieceTag cell) +
            tail.foldr (fun candidate total => capReading quarter (reading.pieceTag candidate) + total) 0 *
              Grid.area (2 ^ depth) := by ring1
        exact identity.le.trans step

/-- The supplied reading's ordered cap tags belong to its own cap enclosure. -/
theorem Reading.capTagTotal_mem_capBound {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) : reading.capBound.Contains reading.capTagTotal := by
  exact reading.capCells_fold_bounds reading.cells

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
