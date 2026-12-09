module

public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
public import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Components.Basic

/-! # Signed endpoint geometry of the ambient frame's original dyadic sides -/

public section

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame.Axes

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid.Walks

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box} {grid : ClearGrid polynomial ambient}

/-- An original horizontal side edge retains its strict positive direction and full ambient bounds.

The edge is in the actual adjacent interval subdivision of this same
increasing frame walk. Both endpoints retain the saved horizontal line.
-/
theorem horizontal_edge (axes : Axes grid) (depth : Nat) (y : Rational)
    (line : y ∈ grid.horizontal.map ClearGrid.HorizontalLine.coordinate)
    (edge : PreparedBoxBoundary.Edge) (member : edge ∈ (axes.horizontal y line).refinedKeys depth) :
    ambient.xLower ≤ edge.1.re ∧ edge.2.re ≤ ambient.xUpper ∧ edge.1.re < edge.2.re ∧
      edge.1.im = y ∧ edge.2.im = y := by
  let selected := AxisWalks.lookup y grid.horizontal line
  let segments (interval : ClearGrid.Interval
      (Alpha := ClearGrid.VerticalLine polynomial ambient) ClearGrid.VerticalLine.coordinate) :=
    PreparedBoxBoundary.horizontalEdges depth interval.lower.coordinate interval.upper.coordinate
      selected.entry.coordinate
  have word : (axes.horizontal y line).refinedKeys depth = axes.x.edges.flatMap segments :=
    (Walk.refinedKeys_castEndpoints depth (Walk.horizontalIncreasing selected.entry selected.member axes.x)
      (congrArg (point ambient.xLower) selected.coordinate_eq)
      (congrArg (point ambient.xUpper) selected.coordinate_eq)).trans
        (Walk.refinedKeys_horizontalIncreasing depth selected.entry selected.member axes.x)
  obtain ⟨interval, used, within⟩ := Flatten.mem_flatMap.mp
    (Eq.mp (congrArg (fun edges => edge ∈ edges) word) member)
  have retained := axes.x.edge_bounds interval used
  have bounds := PreparedBoxBoundary.horizontalEdges_bounds depth _ _ _ interval.ordered.le within
  have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ interval.ordered within
  exact ⟨retained.1.trans bounds.1, bounds.2.trans retained.2, geometry.1,
    geometry.2.1.trans selected.coordinate_eq, geometry.2.2.trans selected.coordinate_eq⟩

/-- An original vertical side edge retains its strict positive direction and full ambient bounds.

The edge is in the actual adjacent interval subdivision of this same
increasing frame walk. Both endpoints retain the saved vertical line.
-/
theorem vertical_edge (axes : Axes grid) (depth : Nat) (x : Rational)
    (line : x ∈ grid.vertical.map ClearGrid.VerticalLine.coordinate)
    (edge : PreparedBoxBoundary.Edge) (member : edge ∈ (axes.vertical x line).refinedKeys depth) :
    ambient.yLower ≤ edge.1.im ∧ edge.2.im ≤ ambient.yUpper ∧ edge.1.im < edge.2.im ∧
      edge.1.re = x ∧ edge.2.re = x := by
  let selected := AxisWalks.lookup x grid.vertical line
  let segments (interval : ClearGrid.Interval
      (Alpha := ClearGrid.HorizontalLine polynomial ambient) ClearGrid.HorizontalLine.coordinate) :=
    PreparedBoxBoundary.verticalEdges depth selected.entry.coordinate
      interval.lower.coordinate interval.upper.coordinate
  have word : (axes.vertical x line).refinedKeys depth = axes.y.edges.flatMap segments :=
    (Walk.refinedKeys_castEndpoints depth (Walk.verticalIncreasing selected.entry selected.member axes.y)
      (congrArg (fun x => point x ambient.yLower) selected.coordinate_eq)
      (congrArg (fun x => point x ambient.yUpper) selected.coordinate_eq)).trans
        (Walk.refinedKeys_verticalIncreasing depth selected.entry selected.member axes.y)
  obtain ⟨interval, used, within⟩ := Flatten.mem_flatMap.mp
    (Eq.mp (congrArg (fun edges => edge ∈ edges) word) member)
  have retained := axes.y.edge_bounds interval used
  have bounds := PreparedBoxBoundary.verticalEdges_bounds depth _ _ _ interval.ordered.le within
  have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ interval.ordered within
  exact ⟨retained.1.trans bounds.1, bounds.2.trans retained.2, geometry.1,
    geometry.2.1.trans selected.coordinate_eq, geometry.2.2.trans selected.coordinate_eq⟩

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame.Axes

end
