module

public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
public import Purelib.Geometry.Rational.Affine.Segment.Directions
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Fold
import Purelib.Data.List.Rat.Linear
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-! # Exact total width of the original outer grid sides -/

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame

open Purelib.Data.List
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (Edge horizontalEdges verticalEdges reverseEdges)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

universe u

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- The nonnegative length coordinate of an original retained cell side. -/
public def sideWidth (entry : ClearGrid.Cell polynomial ambient × GridSide) : Rational :=
  match entry.2 with
  | .bottom | .top => entry.1.box.xUpper - entry.1.box.xLower
  | .left | .right => entry.1.box.yUpper - entry.1.box.yLower

/-- An increasing axis displacement contributes its width to the coordinate length. -/
private theorem axis_length (lower upper fixed : Rational) (ordered : lower ≤ upper) :
    Fraction.abs (upper - lower) + Fraction.abs (fixed - fixed) = upper - lower := by
  have along := Bounds.Abs.abs_of_nonnegative (Fraction.Order.Arithmetic.sub_nonneg_direct ordered)
  have across : Fraction.abs (fixed - fixed) = 0 :=
    (congrArg Fraction.abs (show fixed - fixed = 0 by ring1)).trans (by decide)
  rw [along, across]
  ring1

/-- The selected original side width is the coordinate length of its own directed chord. -/
public theorem sideWidth_eq_coordinateLength (entry : ClearGrid.Cell polynomial ambient × GridSide) :
    sideWidth entry = coordinateLength (entry.2.finish entry.1.box - entry.2.start entry.1.box) := by
  rcases entry with ⟨cell, side⟩
  let face := cell.box
  cases side with
  | bottom => exact (axis_length face.xLower face.xUpper face.yLower face.x_valid).symm
  | right =>
      change face.yUpper - face.yLower =
        Fraction.abs (face.xUpper - face.xUpper) + Fraction.abs (face.yUpper - face.yLower)
      rw [Fraction.Field.add_comm]
      exact (axis_length face.yLower face.yUpper face.xUpper face.y_valid).symm
  | top =>
      change face.xUpper - face.xLower =
        Fraction.abs (face.xLower - face.xUpper) + Fraction.abs (face.yUpper - face.yUpper)
      rw [Bounds.Abs.abs_sub_comm_direct face.xLower face.xUpper]
      exact (axis_length face.xLower face.xUpper face.yUpper face.x_valid).symm
  | left =>
      change face.yUpper - face.yLower =
        Fraction.abs (face.xLower - face.xLower) + Fraction.abs (face.yLower - face.yUpper)
      rw [Fraction.Field.add_comm, Bounds.Abs.abs_sub_comm_direct face.yLower face.yUpper]
      exact (axis_length face.yLower face.yUpper face.xLower face.y_valid).symm

/-- Increasing original-axis widths telescope through the retained shared endpoints. -/
private theorem axis_sum {Alpha : Type u} {key : Alpha → Rational}
    {intervals : List (ClearGrid.Interval key)} {lower upper : Rational}
    (walk : AxisWalks.IncreasingWalk intervals lower upper) :
    (walk.edges.map (fun edge => key edge.upper - key edge.lower)).sum = upper - lower := by
  induction walk with
  | nil value => change (0 : Rational) = value - value; ring1
  | cons edge _ remaining previous =>
      change key edge.upper - key edge.lower +
        (remaining.edges.map (fun item => key item.upper - key item.lower)).sum = _
      rw [previous]
      ring1

/-- Reversing an actual side-block list preserves the sum of its lengths. -/
private theorem reverse_sum {Alpha : Type u} (value : Alpha → Rational) (items : List Alpha) :
    (items.reverse.map value).sum = (items.map value).sum := by
  induction items with
  | nil => rfl
  | cons head rest previous =>
      rw [Reverse.reverse_cons, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        previous]
      change (rest.map value).sum + (value head + 0) = value head + (rest.map value).sum
      ring1

/-- The four sides of the exact retained outer cell word have the ambient perimeter length.

The original adjacent horizontal and vertical axes supply the two spans.
The top and left side words retain their reversal and their actual cells.
-/
public theorem boundaryCells_sum_widths (frame : AmbientFrame grid)
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) :
    ((boundaryCells left right bottom top).map sideWidth).sum =
      2 * ((ambient.xUpper - ambient.xLower) + (ambient.yUpper - ambient.yLower)) := by
  let xWidth (edge : ClearGrid.Interval (ClearGrid.VerticalLine.coordinate (polynomial := polynomial)
      (ambient := ambient))) : Rational := edge.upper.coordinate - edge.lower.coordinate
  let yWidth (edge : ClearGrid.Interval (ClearGrid.HorizontalLine.coordinate (polynomial := polynomial)
      (ambient := ambient))) : Rational := edge.upper.coordinate - edge.lower.coordinate
  let axes := frame.axes
  have horizontal : (grid.xIntervals.map xWidth).sum = ambient.xUpper - ambient.xLower :=
    (congrArg (fun intervals => (intervals.map xWidth).sum) axes.x_edges).symm.trans (axis_sum axes.x)
  have vertical : (grid.yIntervals.map yWidth).sum = ambient.yUpper - ambient.yLower :=
    (congrArg (fun intervals => (intervals.map yWidth).sum) axes.y_edges).symm.trans (axis_sum axes.y)
  unfold boundaryCells
  simp only [Map.map_append, Map.map_map, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  change (grid.xIntervals.map xWidth).sum + ((grid.yIntervals.map yWidth).sum +
      ((grid.xIntervals.reverse.map xWidth).sum + (grid.yIntervals.reverse.map yWidth).sum)) = _
  rw [reverse_sum xWidth, reverse_sum yWidth, horizontal, vertical]
  ring1

/-- The coordinate length of the actual ordered endpoint pair of one dyadic source. -/
private def chordLength (edge : Edge) : Rational := coordinateLength (edge.2 - edge.1)

/-- The dyadic horizontal source spans telescope along their original axis. -/
private theorem horizontal_sum (depth : Nat) (lower upper height : Rational) (ordered : lower ≤ upper) :
    ((horizontalEdges depth lower upper height).map chordLength).sum = upper - lower := by
  induction depth generalizing lower upper with
  | zero =>
      change Fraction.abs (upper - lower) + Fraction.abs (height - height) + 0 = upper - lower
      rw [axis_length lower upper height ordered]
      ring1
  | succ depth previous =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rw [horizontalEdges, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        previous _ _ middle.1, previous _ _ middle.2]
      ring1

/-- The dyadic vertical source spans telescope along their original axis. -/
private theorem vertical_sum (depth : Nat) (lower upper fixed : Rational) (ordered : lower ≤ upper) :
    ((verticalEdges depth fixed lower upper).map chordLength).sum = upper - lower := by
  induction depth generalizing lower upper with
  | zero =>
      change Fraction.abs (fixed - fixed) + Fraction.abs (upper - lower) + 0 = upper - lower
      rw [Fraction.Field.add_comm (Fraction.abs (fixed - fixed)), axis_length lower upper fixed ordered]
      ring1
  | succ depth previous =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rw [verticalEdges, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
        previous _ _ middle.1, previous _ _ middle.2]
      ring1

/-- Reversing the exact directed word preserves the coordinate length of every member. -/
private theorem reversed_chord_sum (word : List Edge) :
    ((reverseEdges word).map chordLength).sum = (word.map chordLength).sum := by
  unfold reverseEdges
  rw [Map.map_map]
  exact (List.Rat.Linear.sum_congr (chordLength ∘ Prod.swap) chordLength word.reverse (fun edge _ => by
    change Fraction.abs (edge.1.re - edge.2.re) + Fraction.abs (edge.1.im - edge.2.im) = _
    rw [Bounds.Abs.abs_sub_comm_direct edge.1.re edge.2.re,
      Bounds.Abs.abs_sub_comm_direct edge.1.im edge.2.im]
    rfl)).trans (reverse_sum chordLength word)

/-- Each original coarse side's complete dyadic word has the same coordinate length. -/
private theorem sideEdges_sum (depth : Nat) (entry : ClearGrid.Cell polynomial ambient × GridSide) :
    ((entry.2.edges depth entry.1.box).map chordLength).sum = sideWidth entry := by
  rcases entry with ⟨cell, side⟩
  let face := cell.box
  cases side with
  | bottom => exact horizontal_sum depth face.xLower face.xUpper face.yLower face.x_valid
  | right => exact vertical_sum depth face.yLower face.yUpper face.xUpper face.y_valid
  | top =>
      exact (reversed_chord_sum _).trans (horizontal_sum depth face.xLower face.xUpper face.yUpper face.x_valid)
  | left =>
      exact (reversed_chord_sum _).trans (vertical_sum depth face.yLower face.yUpper face.xLower face.y_valid)

/-- Refining the exact original signed outer word leaves its ambient perimeter length unchanged.

The original top and left reversals retain the same nonnegative coordinate
lengths. Every native dyadic subedge is counted once at its actual position.
-/
public theorem boundaryCells_sum_refined_lengths (frame : AmbientFrame grid) (depth : Nat)
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) :
    (((boundaryCells left right bottom top).flatMap (fun entry => entry.2.edges depth entry.1.box)).map
      (fun edge => coordinateLength (edge.2 - edge.1))).sum =
      2 * ((ambient.xUpper - ambient.xLower) + (ambient.yUpper - ambient.yLower)) := by
  let sides := boundaryCells left right bottom top
  let word (entry : ClearGrid.Cell polynomial ambient × GridSide) := entry.2.edges depth entry.1.box
  exact (List.Rat.Linear.flatMap_sum word chordLength sides).trans
    ((List.Rat.Linear.sum_congr (fun entry => ((word entry).map chordLength).sum) sideWidth sides
      (fun entry _ => sideEdges_sum depth entry)).trans (boundaryCells_sum_widths frame left right bottom top))

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame
