module

import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Increasing
import Purelib.Examples.RationalFunctions.ReversingChart

/-! Increasing-coordinate images of actual recursive quadrant cells. -/

namespace TestPurelib.Integration.Partition.IncreasingMap

open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
open Purelib.Geometry.Rational.Box
open Purelib.Examples.RationalFunctions.ReversingChart

/-- The first original lower half-box and its adjacent lower half-box. -/
private def left := child box false false
private def right := child box true false

/-- Identity images retain each actual source cell and its order. -/
private theorem identity_alignment (boxes : List Box) :
    List.Forall₂ (fun first last : Box =>
      last.xLower = id first.xLower ∧ last.xUpper = id first.xUpper ∧
        last.yLower = id first.yLower ∧ last.yUpper = id first.yUpper) boxes boxes := by
  induction boxes with
  | nil => exact .nil
  | cons first rest inductionHypothesis =>
      exact .cons ⟨rfl, rfl, rfl, rfl⟩ inductionHypothesis

/-- Both original half-boxes have their exact rational endpoints. -/
example : left.xLower = 0 ∧ left.xUpper = 1 / 2 ∧ left.yLower = 0 ∧ left.yUpper = 1 ∧
    right.xLower = 1 / 2 ∧ right.xUpper = 1 ∧ right.yLower = 0 ∧ right.yUpper = 1 := by
  decide +kernel

/-- The supplied image word is the actual recursive word with identity ordinate. -/
example (root : Box) :
    sumCells Content.boxContent (cells 1 root) = Content.boxContent root :=
  mapped_cells_increasing_content 1 root root id id (cells 1 root) (cells 1 root) rfl
    (identity_alignment _) ⟨rfl, rfl, rfl, rfl⟩

/-- The original two half-box roots each retain their exact content after recursive subdivision. -/
example : sumCells Content.boxContent (cells 1 left) = 1 / 2 ∧
    sumCells Content.boxContent (cells 1 right) = 1 / 2 := by
  constructor
  · exact (mapped_cells_increasing_content 1 left left id id (cells 1 left) (cells 1 left) rfl
      (identity_alignment _) ⟨rfl, rfl, rfl, rfl⟩).trans (by decide +kernel)
  · exact (mapped_cells_increasing_content 1 right right id id (cells 1 right) (cells 1 right) rfl
      (identity_alignment _) ⟨rfl, rfl, rfl, rfl⟩).trans (by decide +kernel)

end TestPurelib.Integration.Partition.IncreasingMap
