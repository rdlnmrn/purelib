module

public import Purelib.Polynomial.Geometry.Grid.FramedAxisNeighbors
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
public import Purelib.Riemann.Meshes.GridLiftedDualSteps
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-! Each original cell side retains its actual adjacent cell or exact
ambient-boundary equality. The same framed-axis procedures preserve the
original intervals and line-clearance payloads without analytic lookup.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell

open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Polynomial.Geometry.Grid.FramedAxisNeighbors
open Purelib.Polynomial.Geometry.Grid.CellBoundary.Cell (intervals_mem)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Geometry.Rational
open Purelib.Data.List

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient}

/-- Pairing the same retained horizontal and vertical axis intervals gives an original cell of their clear grid. -/
theorem mem_of_intervals
    (horizontal : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (vertical : Interval (HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (hMember : horizontal ∈ grid.xIntervals) (vMember : vertical ∈ grid.yIntervals) :
    (⟨horizontal, vertical⟩ : Cell polynomial ambient) ∈ grid.cells :=
  Flatten.mem_flatMap.mpr ⟨horizontal, hMember, Map.mem_map.mpr ⟨vertical, vMember, rfl⟩⟩

set_option genInjectivity false in
/-- The actual adjacent retained grid cell of one original oriented side, or its exact ambient-boundary equality.

An adjacent result keeps complete original interval and line data, grid
membership and all three side-matching coordinates. An exterior result
proves equality with the actual selected ambient coordinate.
-/
inductive Neighbor (grid : ClearGrid polynomial ambient) (cell : Cell polynomial ambient) (side : GridSide) where
  /-- The original adjacent cell with its exact shared-side geometry. -/
  | adjacent (other : Cell polynomial ambient) (member : other ∈ grid.cells)
      (matching : side.Matches cell.box other.box)
  /-- The selected original side is exactly on its same ambient boundary. -/
  | exterior (equal : side.Exterior cell.box ambient)

constructive_injectivity Neighbor

namespace Neighbor

/-- Construct a cell's actual side neighbor or ambient equality from the same original framed-axis interval banks. -/
@[expose] def build (frame : AmbientFrame grid) (cell : Cell polynomial ambient) (member : cell ∈ grid.cells) :
    (side : GridSide) → Neighbor grid cell side
  | .bottom =>
      match Predecessor.build cell.vertical (intervals_mem cell member).2 ambient.yLower frame.yLower
        (fun line _ => line.inside.1) with
      | .previous found => .adjacent ⟨cell.horizontal, found.interval⟩
          (mem_of_intervals cell.horizontal found.interval (intervals_mem cell member).1 found.member)
          ⟨rfl, rfl, found.endpoint_eq.symm⟩
      | .exterior equal => .exterior equal
  | .right =>
      match Successor.build cell.horizontal (intervals_mem cell member).1 ambient.xUpper frame.xUpper
        (fun line _ => line.inside.2) with
      | .next found => .adjacent ⟨found.interval, cell.vertical⟩
          (mem_of_intervals found.interval cell.vertical found.member (intervals_mem cell member).2)
          ⟨rfl, rfl, found.endpoint_eq.symm⟩
      | .exterior equal => .exterior equal
  | .top =>
      match Successor.build cell.vertical (intervals_mem cell member).2 ambient.yUpper frame.yUpper
        (fun line _ => line.inside.2) with
      | .next found => .adjacent ⟨cell.horizontal, found.interval⟩
          (mem_of_intervals cell.horizontal found.interval (intervals_mem cell member).1 found.member)
          ⟨rfl, rfl, found.endpoint_eq.symm⟩
      | .exterior equal => .exterior equal
  | .left =>
      match Predecessor.build cell.horizontal (intervals_mem cell member).1 ambient.xLower frame.xLower
        (fun line _ => line.inside.1) with
      | .previous found => .adjacent ⟨found.interval, cell.vertical⟩
          (mem_of_intervals found.interval cell.vertical found.member (intervals_mem cell member).2)
          ⟨rfl, rfl, found.endpoint_eq.symm⟩
      | .exterior equal => .exterior equal

end Neighbor

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
