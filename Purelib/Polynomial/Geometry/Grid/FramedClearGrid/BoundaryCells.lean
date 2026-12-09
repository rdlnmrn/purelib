module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Neighbors
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary
public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Refinement
import Purelib.Data.List.Flatten
import Purelib.Riemann.Meshes.GridLiftedDualSteps
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Data.List.Nodup

/-!
# Original cell sides on the enclosing grid frame

The original bounded axes supply four retained endpoint intervals. Their
same payloads pair with the original adjacent-axis lists in positive frame
order: bottom, right, reversed top cells and reversed left cells.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- Retain the four original endpoint intervals of a proper framed grid.

Each interval comes from the original adjacent-interval bank. The four
existing bounded-axis selectors are computed once, before any cell or
dyadic-source callback reads their original payloads.
-/
def boundaryEndpoints (frame : AmbientFrame grid) (proper : ambient.Proper) :
    AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false ×
    AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true ×
    AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false ×
      AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true :=
  let left := AxisNeighbors.lowerEndpoint grid.vertical grid.vertical_ordered
    ambient.xLower ambient.xUpper proper.1 frame.xLower frame.xUpper (fun line _ => line.inside)
  let right := AxisNeighbors.upperEndpoint grid.vertical grid.vertical_ordered
    ambient.xLower ambient.xUpper proper.1 frame.xLower frame.xUpper (fun line _ => line.inside)
  let bottom := AxisNeighbors.lowerEndpoint grid.horizontal grid.horizontal_ordered
    ambient.yLower ambient.yUpper proper.2 frame.yLower frame.yUpper (fun line _ => line.inside)
  let top := AxisNeighbors.upperEndpoint grid.horizontal grid.horizontal_ordered
    ambient.yLower ambient.yUpper proper.2 frame.yLower frame.yUpper (fun line _ => line.inside)
  ⟨left, right, bottom, top⟩

/-- Enumerate actual original outer cell sides in positive frame order.

Only the top and left coarse-cell lists reverse. Each cell keeps the same
original interval payloads, so a later native dyadic side word retains its
own positive direction inside that coarse block.
-/
@[expose] def boundaryCells
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) :
    List (ClearGrid.Cell polynomial ambient × GridSide) :=
  let horizontalIntervals := grid.xIntervals
  let verticalIntervals := grid.yIntervals
  horizontalIntervals.map (fun horizontal => (⟨horizontal, bottom.interval⟩, .bottom)) ++
    (verticalIntervals.map (fun vertical => (⟨right.interval, vertical⟩, .right)) ++
      (horizontalIntervals.reverse.map (fun horizontal => (⟨horizontal, top.interval⟩, .top)) ++
        verticalIntervals.reverse.map (fun vertical => (⟨left.interval, vertical⟩, .left))))

/-- Membership retains exactly the original outer cell and its same selected ambient side.

Endpoint uniqueness in the original strictly ordered adjacent axes proves
both directions, including corner cells that contribute two different
side occurrences. Neither a coordinate-only cell nor a new cell cache is
substituted for the original interval payloads.
-/
theorem mem_boundaryCells
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true)
    (entry : ClearGrid.Cell polynomial ambient × GridSide) :
    entry ∈ boundaryCells left right bottom top ↔
      entry.1 ∈ grid.cells ∧ entry.2.Exterior entry.1.box ambient := by
  constructor
  · intro member
    rcases Membership.mem_append.mp member with lower | rest
    · rcases Map.mem_map.mp lower with ⟨horizontal, included, same⟩
      cases same
      exact ⟨ClearGrid.Cell.mem_of_intervals _ _ included bottom.member, bottom.endpoint_eq⟩
    · rcases Membership.mem_append.mp rest with rightMember | rest
      · rcases Map.mem_map.mp rightMember with ⟨vertical, included, same⟩
        cases same
        exact ⟨ClearGrid.Cell.mem_of_intervals _ _ right.member included, right.endpoint_eq⟩
      · rcases Membership.mem_append.mp rest with upper | leftMember
        · rcases Map.mem_map.mp upper with ⟨horizontal, included, same⟩
          cases same
          exact ⟨ClearGrid.Cell.mem_of_intervals _ _ ((Reverse.mem_reverse _).mp included) top.member,
            top.endpoint_eq⟩
        · rcases Map.mem_map.mp leftMember with ⟨vertical, included, same⟩
          cases same
          exact ⟨ClearGrid.Cell.mem_of_intervals _ _ left.member ((Reverse.mem_reverse _).mp included),
            left.endpoint_eq⟩
  · rcases entry with ⟨cell, side⟩
    rintro ⟨member, onFrame⟩
    have intervals := CellBoundary.Cell.intervals_mem cell member
    cases side with
    | bottom =>
        have verticalSame : cell.vertical = bottom.interval :=
          AxisNeighbors.eq_of_lower grid.horizontal_ordered intervals.2 bottom.member
            (onFrame.trans bottom.endpoint_eq.symm)
        apply Membership.mem_append.mpr
        apply Or.inl
        apply Map.mem_map.mpr
        refine ⟨cell.horizontal, intervals.1, ?_⟩
        cases cell
        cases verticalSame
        rfl
    | right =>
        have horizontalSame : cell.horizontal = right.interval :=
          AxisNeighbors.eq_of_upper grid.vertical_ordered intervals.1 right.member
            (onFrame.trans right.endpoint_eq.symm)
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Membership.mem_append.mpr
        apply Or.inl
        apply Map.mem_map.mpr
        refine ⟨cell.vertical, intervals.2, ?_⟩
        cases cell
        cases horizontalSame
        rfl
    | top =>
        have verticalSame : cell.vertical = top.interval :=
          AxisNeighbors.eq_of_upper grid.horizontal_ordered intervals.2 top.member
            (onFrame.trans top.endpoint_eq.symm)
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Membership.mem_append.mpr
        apply Or.inl
        apply Map.mem_map.mpr
        refine ⟨cell.horizontal, (Reverse.mem_reverse _).mpr intervals.1, ?_⟩
        cases cell
        cases verticalSame
        rfl
    | left =>
        have horizontalSame : cell.horizontal = left.interval :=
          AxisNeighbors.eq_of_lower grid.vertical_ordered intervals.1 left.member
            (onFrame.trans left.endpoint_eq.symm)
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Map.mem_map.mpr
        refine ⟨cell.vertical, (Reverse.mem_reverse _).mpr intervals.2, ?_⟩
        cases cell
        cases horizontalSame
        rfl

/-- Reading a constant side tag after mapping preserves that exact original tag. -/
private theorem map_side {Alpha : Type} (entries : List Alpha)
    (cell : Alpha → ClearGrid.Cell polynomial ambient) (side : GridSide)
    (entry : ClearGrid.Cell polynomial ambient × GridSide)
    (member : entry ∈ entries.map (fun value => (cell value, side))) : entry.2 = side := by
  rcases Map.mem_map.mp member with ⟨value, _included, same⟩
  exact (congrArg Prod.snd same).symm

/-- Different original side tags exclude equality of complete side occurrences. -/
private theorem side_ne {first last : ClearGrid.Cell polynomial ambient × GridSide}
    {firstSide lastSide : GridSide} (firstRead : first.2 = firstSide) (lastRead : last.2 = lastSide)
    (different : firstSide ≠ lastSide) : first ≠ last := by
  intro same
  exact different (firstRead.symm.trans ((congrArg Prod.snd same).trans lastRead))

/-- Every original outer cell side occurs once in the positive frame table.

The original adjacent interval banks have no repeats. Mapping retains each
interval, and distinct side tags separate the four original ordered blocks.
-/
theorem boundaryCells_nodup
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) :
    (boundaryCells left right bottom top).Nodup := by
  have xUnique : grid.xIntervals.Nodup := Interval.adjacent_nodup grid.vertical grid.vertical_ordered
  have yUnique : grid.yIntervals.Nodup := Interval.adjacent_nodup grid.horizontal grid.horizontal_ordered
  have bottomUnique :
      (grid.xIntervals.map (fun horizontal => ((⟨horizontal, bottom.interval⟩ : Cell polynomial ambient),
        GridSide.bottom))).Nodup :=
    Nodup.nodup_map_of_injective (fun _ _ same =>
      congrArg (fun entry : Cell polynomial ambient × GridSide => entry.1.horizontal) same) xUnique
  have rightUnique :
      (grid.yIntervals.map (fun vertical => ((⟨right.interval, vertical⟩ : Cell polynomial ambient),
        GridSide.right))).Nodup :=
    Nodup.nodup_map_of_injective (fun _ _ same =>
      congrArg (fun entry : Cell polynomial ambient × GridSide => entry.1.vertical) same) yUnique
  have topUnique :
      (grid.xIntervals.reverse.map (fun horizontal => ((⟨horizontal, top.interval⟩ : Cell polynomial ambient),
        GridSide.top))).Nodup :=
    Nodup.nodup_map_of_injective (fun _ _ same =>
      congrArg (fun entry : Cell polynomial ambient × GridSide => entry.1.horizontal) same) (Nodup.reverse xUnique)
  have leftUnique :
      (grid.yIntervals.reverse.map (fun vertical => ((⟨left.interval, vertical⟩ : Cell polynomial ambient),
        GridSide.left))).Nodup :=
    Nodup.nodup_map_of_injective (fun _ _ same =>
      congrArg (fun entry : Cell polynomial ambient × GridSide => entry.1.vertical) same) (Nodup.reverse yUnique)
  apply Nodup.nodup_append bottomUnique
  · apply Nodup.nodup_append rightUnique
    · apply Nodup.nodup_append topUnique leftUnique
      intro first firstMember last lastMember
      exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ lastMember) (by intro same; cases same)
    · intro first firstMember last lastMember
      rcases Membership.mem_append.mp lastMember with member | member
      · exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ member) (by intro same; cases same)
      · exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ member) (by intro same; cases same)
  · intro first firstMember last lastMember
    rcases Membership.mem_append.mp lastMember with member | rest
    · exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ member) (by intro same; cases same)
    · rcases Membership.mem_append.mp rest with member | member
      · exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ member) (by intro same; cases same)
      · exact side_ne (map_side _ _ _ _ firstMember) (map_side _ _ _ _ member) (by intro same; cases same)

/-- Refinement reads the same retained horizontal axis intervals at their actual height. -/
private theorem horizontal_keys (axes : Axes grid) (depth : Nat) (height : Rat.Fraction.Rational)
    (member : height ∈ grid.horizontal.map ClearGrid.HorizontalLine.coordinate) :
    (axes.horizontal height member).refinedKeys depth = grid.xIntervals.flatMap
      (fun interval => PreparedBoxBoundary.horizontalEdges depth
        interval.lower.coordinate interval.upper.coordinate height) := by
  unfold Axes.horizontal
  exact (Walks.Walk.refinedKeys_castEndpoints depth _ _ _).trans
    ((Walks.Walk.refinedKeys_horizontalIncreasing depth _ _ axes.x).trans
      ((congrArg (fun intervals => intervals.flatMap (fun interval =>
        PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate
          (AxisWalks.lookup height grid.horizontal member).entry.coordinate)) axes.x_edges).trans
        (Flatten.flatMap_congr_direct _ _ grid.xIntervals (fun interval _ =>
          congrArg (PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate)
            (AxisWalks.lookup height grid.horizontal member).coordinate_eq))))

/-- Refinement reads the same retained vertical axis intervals at their actual horizontal coordinate. -/
private theorem vertical_keys (axes : Axes grid) (depth : Nat) (horizontal : Rat.Fraction.Rational)
    (member : horizontal ∈ grid.vertical.map ClearGrid.VerticalLine.coordinate) :
    (axes.vertical horizontal member).refinedKeys depth = grid.yIntervals.flatMap
      (fun interval => PreparedBoxBoundary.verticalEdges depth horizontal
        interval.lower.coordinate interval.upper.coordinate) := by
  unfold Axes.vertical
  exact (Walks.Walk.refinedKeys_castEndpoints depth _ _ _).trans
    ((Walks.Walk.refinedKeys_verticalIncreasing depth _ _ axes.y).trans
      ((congrArg (fun intervals => intervals.flatMap (fun interval =>
        PreparedBoxBoundary.verticalEdges depth
          (AxisWalks.lookup horizontal grid.vertical member).entry.coordinate
          interval.lower.coordinate interval.upper.coordinate)) axes.y_edges).trans
        (Flatten.flatMap_congr_direct _ _ grid.yIntervals (fun interval _ =>
          congrArg (fun coordinate => PreparedBoxBoundary.verticalEdges depth coordinate
            interval.lower.coordinate interval.upper.coordinate)
              (AxisWalks.lookup horizontal grid.vertical member).coordinate_eq))))

/-- The ordered original cell sides refine the actual same saved positive ambient-frame walk.

Bottom and right keep the native increasing words. Top and left reverse
both the original coarse interval order and each complete native dyadic
word. This is exact list equality, including every signed occurrence;
no winding or set-membership replacement identifies the two words.
-/
theorem boundaryCells_refinedKeys (frame : AmbientFrame grid) (depth : Nat)
    (left : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xLower false)
    (right : AxisNeighbors.AtEndpoint grid.xIntervals ambient.xUpper true)
    (bottom : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yLower false)
    (top : AxisNeighbors.AtEndpoint grid.yIntervals ambient.yUpper true) :
    (boundaryCells left right bottom top).flatMap (fun entry => entry.2.edges depth entry.1.box) =
      frame.boundary.refinedKeys depth := by
  have lower : (grid.xIntervals.map (fun horizontal =>
      ((⟨horizontal, bottom.interval⟩ : Cell polynomial ambient), GridSide.bottom))).flatMap
        (fun entry => entry.2.edges depth entry.1.box) =
      (frame.axes.horizontal ambient.yLower frame.yLower).refinedKeys depth := by
    exact (Flatten.flatMap_map _ _ _).trans
      ((Flatten.flatMap_congr_direct _ _ grid.xIntervals (fun interval _ =>
        congrArg (PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate)
          bottom.endpoint_eq)).trans (horizontal_keys frame.axes depth _ _).symm)
  have east : (grid.yIntervals.map (fun vertical =>
      ((⟨right.interval, vertical⟩ : Cell polynomial ambient), GridSide.right))).flatMap
        (fun entry => entry.2.edges depth entry.1.box) =
      (frame.axes.vertical ambient.xUpper frame.xUpper).refinedKeys depth := by
    exact (Flatten.flatMap_map _ _ _).trans
      ((Flatten.flatMap_congr_direct _ _ grid.yIntervals (fun interval _ =>
        congrArg (fun coordinate => PreparedBoxBoundary.verticalEdges depth coordinate
          interval.lower.coordinate interval.upper.coordinate) right.endpoint_eq)).trans
            (vertical_keys frame.axes depth _ _).symm)
  have upper : (grid.xIntervals.reverse.map (fun horizontal =>
      ((⟨horizontal, top.interval⟩ : Cell polynomial ambient), GridSide.top))).flatMap
        (fun entry => entry.2.edges depth entry.1.box) =
      (frame.axes.horizontal ambient.yUpper frame.yUpper).reverse.refinedKeys depth := by
    exact (Flatten.flatMap_map _ _ _).trans
      ((Flatten.flatMap_congr_direct _ _ grid.xIntervals.reverse (fun interval _ =>
        congrArg (fun coordinate => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate coordinate))
            top.endpoint_eq)).trans
        ((PreparedBoxBoundary.reverseEdges_flatMap grid.xIntervals _).symm.trans
          ((congrArg PreparedBoxBoundary.reverseEdges (horizontal_keys frame.axes depth _ _).symm).trans
            (Walks.Walk.refinedKeys_reverse depth _).symm)))
  have west : (grid.yIntervals.reverse.map (fun vertical =>
      ((⟨left.interval, vertical⟩ : Cell polynomial ambient), GridSide.left))).flatMap
        (fun entry => entry.2.edges depth entry.1.box) =
      (frame.axes.vertical ambient.xLower frame.xLower).reverse.refinedKeys depth := by
    exact (Flatten.flatMap_map _ _ _).trans
      ((Flatten.flatMap_congr_direct _ _ grid.yIntervals.reverse (fun interval _ =>
        congrArg (fun coordinate => PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges depth coordinate interval.lower.coordinate interval.upper.coordinate))
            left.endpoint_eq)).trans
        ((PreparedBoxBoundary.reverseEdges_flatMap grid.yIntervals _).symm.trans
          ((congrArg PreparedBoxBoundary.reverseEdges (vertical_keys frame.axes depth _ _).symm).trans
            (Walks.Walk.refinedKeys_reverse depth _).symm)))
  unfold boundaryCells AmbientFrame.boundary
  rewrite [Flatten.flatMap_append, Flatten.flatMap_append, Flatten.flatMap_append,
    Walks.Walk.refinedKeys_append, Walks.Walk.refinedKeys_append, Walks.Walk.refinedKeys_append]
  exact congrArg₂ List.append lower
    (congrArg₂ List.append east (congrArg₂ List.append upper west))

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame
