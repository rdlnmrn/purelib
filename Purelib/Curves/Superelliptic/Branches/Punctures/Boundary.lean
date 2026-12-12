module

public import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Polynomial.Geometry.Grid.Punctures.Boundary
public import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Tactic.Ring

/-!
# Original affine face and branch-hole boundary walks

Every retained face uses its actual four-edge grid loop. The same original
branch-hole loop is reversed for the inward orientation. The shared finite
partition and grid cancellation preserve the enclosing perimeter and all
inward-oriented original hole contributions separately.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace RegularFace

/-- The actual four-edge grid loop of the same retained ordinary cell. -/
@[expose] def boundary (face : RegularFace bank) : Walks.Walk bank.grid face.cell.box.anchor face.cell.box.anchor :=
  CellBoundary.Cell.boundaryWalk face.cell face.member

/-- The original ordinary-cell boundary has exactly zero raw polynomial winding. -/
theorem boundary_winding (face : RegularFace bank) : rawWinding face.boundary.path = 0 :=
  (CellBoundary.Cell.boundaryWalk_winding face.cell face.member).trans face.winding_zero

end RegularFace

namespace BranchHole

/-- The actual four-edge grid loop around the same original retained branch cell. -/
@[expose] def boundary (hole : BranchHole bank) : Walks.Walk bank.grid hole.cell.box.anchor hole.cell.box.anchor :=
  CellBoundary.Cell.boundaryWalk hole.cell hole.member

/-- Reverse the same original branch-hole loop to its inward orientation. -/
@[expose] def inwardBoundary (hole : BranchHole bank) :
    Walks.Walk bank.grid hole.cell.box.anchor hole.cell.box.anchor := hole.boundary.reverse

/-- The original branch-hole boundary retains raw polynomial winding four. -/
theorem boundary_winding (hole : BranchHole bank) : rawWinding hole.boundary.path = 4 := by
  rw [boundary, CellBoundary.Cell.boundaryWalk_winding, ← hole.box_eq]
  exact hole.state.rawWindingFour

/-- The inward original branch-hole loop retains raw polynomial winding minus four. -/
theorem inwardBoundary_winding (hole : BranchHole bank) : rawWinding hole.inwardBoundary.path = -4 := by
  rw [inwardBoundary, Winding.Walk.reverse_winding, hole.boundary_winding]

/-- The inward loop reads the negative of the same original cell-boundary value. -/
theorem inwardBoundary_value (hole : BranchHole bank) (values : CellBoundary.EdgeValues) :
    values.walk hole.inwardBoundary = -values.cellBoundary hole.cell := by
  rw [inwardBoundary, values.walk_reverse]
  exact congrArg Neg.neg (CellBoundary.Cell.boundaryWalk_value hole.cell hole.member values)

end BranchHole

namespace PuncturedFaces

/-- The retained ordinary and removed cell boundaries together read the same enclosing grid perimeter. -/
theorem boundary_balance (faces : PuncturedFaces bank) (values : CellBoundary.EdgeValues) :
    CellBoundary.sumValues (fun face => values.cellBoundary face.cell) faces.regulars +
      CellBoundary.sumValues (fun hole => values.cellBoundary hole.cell) faces.holes = values.perimeter bank.grid := by
  rw [faces.regulars_eq, faces.holes_eq]
  exact faces.split.boundary_balance values

/-- The actual ordinary-face boundary sum equals the original exterior and all inward original branch-hole walks. -/
theorem boundary_eq_exterior_sub_holes (faces : PuncturedFaces bank) (values : CellBoundary.EdgeValues) :
    CellBoundary.sumValues (fun face => values.walk face.boundary) faces.regulars =
      values.perimeter bank.grid +
        CellBoundary.sumValues (fun hole => values.walk hole.inwardBoundary) faces.holes := by
  have regular := CellBoundary.sumValues_congr (fun face : RegularFace bank => values.walk face.boundary)
    (fun face => values.cellBoundary face.cell) faces.regulars
    (fun face _ => CellBoundary.Cell.boundaryWalk_value face.cell face.member values)
  have holes := CellBoundary.sumValues_congr (fun hole : BranchHole bank => values.walk hole.inwardBoundary)
    (fun hole => -values.cellBoundary hole.cell) faces.holes (fun hole _ => hole.inwardBoundary_value values)
  rw [regular, holes, CellBoundary.sumValues_neg, ← faces.boundary_balance values]
  ring1

end PuncturedFaces

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
