module

import Purelib.Curves.Superelliptic.Branches.Punctures.Location
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
public import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Riemann.Meshes.GridLiftedDualSteps

/-! # Original native right-side corner readbacks for retained grid locations -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)

namespace PuncturedFaces.CellMeshes.Refinement.Side

variable {sheets chosenDepth : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {cell : ClearGrid.Cell curve.polynomial bank.ambient}

/-- Read the actual retained ordinary corner for a selected lower or upper right-side endpoint.

An ordinary location reads its own right corner. A removed location reads
its saved east ordinary neighbor's left corner. Their frame coordinates
and global sheet convention are the same original grid endpoints.
-/
@[expose] public def rightCorner (neighbors : faces.HoleNeighborBank) (location : faces.Location cell)
    (upper : Bool) : refined.Corner :=
  match location with
  | .regular face _ => ⟨face, true, upper⟩
  | .hole hole _ => ⟨((neighbors.get hole).get .right).val, false, upper⟩

/-- Either retained location reads the exact original grid lower-right or upper-right coordinate. -/
public theorem rightCorner_point (neighbors : faces.HoleNeighborBank) (location : faces.Location cell)
    (upper : Bool) : ((rightCorner (refined := refined) neighbors location upper).point) =
      if upper then GridSide.right.finish cell.box else GridSide.right.start cell.box := by
  cases location with
  | regular face same =>
      have box := congrArg ClearGrid.Cell.box same
      cases upper
      · exact congrArg GridSide.right.start box
      · exact congrArg GridSide.right.finish box
  | hole hole same =>
      let original := (faces.holes[hole.val]'hole.isLt).cell
      let east := (faces.regularAt ((neighbors.get hole).get .right).val).cell
      have box : original.box = cell.box := congrArg ClearGrid.Cell.box same
      have extent : original.box.yLower = east.box.yLower ∧ original.box.yUpper = east.box.yUpper ∧
          original.box.xUpper = east.box.xLower := ((neighbors.get hole).get .right).property
      cases upper
      · exact (congrArg₂ point extent.2.2.symm extent.1.symm).trans (congrArg GridSide.right.start box)
      · exact (congrArg₂ point extent.2.2.symm extent.2.1.symm).trans (congrArg GridSide.right.finish box)

/-- The right-side native corner selectors preserve an actual shared endpoint at the same grid sheet.

The original ordinary or removed locations choose the same saved corner
readings as their respective right-side words. The common identification
maps these two exact readings to a literally equal retained vertex.
-/
public theorem rightCorner_join {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
    {vertices : VertexBank refined} (identified : sewing.Vertices vertices) (neighbors : faces.HoleNeighborBank)
    {nextCell : ClearGrid.Cell curve.polynomial bank.ambient}
    (first : faces.Location cell) (next : faces.Location nextCell)
    (shared : GridSide.right.finish cell.box = GridSide.right.start nextCell.box) (sheet : Fin degree.value) :
    let source := rightCorner (refined := refined) neighbors first true
    let target := rightCorner (refined := refined) neighbors next false
    identified.cellMap source.face (source.index sheet) = identified.cellMap target.face (target.index sheet) :=
  identified.corner_eq _ _
    ((rightCorner_point (refined := refined) neighbors first true).trans
      (shared.trans (rightCorner_point (refined := refined) neighbors next false).symm)) sheet

end PuncturedFaces.CellMeshes.Refinement.Side

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
