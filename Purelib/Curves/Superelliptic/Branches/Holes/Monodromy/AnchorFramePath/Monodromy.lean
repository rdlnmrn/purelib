module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath.Monodromy
public import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy.Anchor.FramePath
import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy

/-! # The original finite-hole return seen from the retained lower-right sheet frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Grid

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {framed : Framed original} {faces : PuncturedFaces framed.bank}
  {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}

/-- The original inward finite-hole return is the inverse of the based positive branch action on the same sheet.

The connector transports the retained lower-right sheet to the actual
first ordinary corner. The same corner's label classifies both the input
and output of the original signed inward continuation.
-/
public theorem grid_agreement_atFrame (lifted : continuations.Lift)
    (path : framed.BranchFramePath (faces.holes[hole.val]'hole.isLt).index) (source : Fin sheets) :
    let corner := boundary.turnCorner ⟨0, boundary.positive⟩ .bottom
    let connector := path.matching edges
    lifted.matching.forward (corner.label (connector.forward source)) =
      corner.label (connector.forward ((edges.along path.basedBoundary).backward source)) := by
  let removed := faces.holes[hole.val]'hole.isLt
  let corner := boundary.turnCorner ⟨0, boundary.positive⟩ .bottom
  let connector := path.matching edges
  let anchor := connector.forward source
  have same (sheet : Fin sheets) : (edges.boundary removed.cell removed.member).backward sheet =
      (edges.boundary (framed.bank.cell removed.index) (framed.bank.cell_mem removed.index)).backward sheet := by
    let left : {cell // cell ∈ framed.bank.grid.cells} := ⟨removed.cell, removed.member⟩
    let right : {cell // cell ∈ framed.bank.grid.cells} :=
      ⟨framed.bank.cell removed.index, framed.bank.cell_mem removed.index⟩
    have both : left = right := Subtype.ext removed.cell_eq
    exact congrArg (fun item : {cell // cell ∈ framed.bank.grid.cells} =>
      (edges.boundary item.val item.property).backward sheet) both
  have moved : connector.forward ((edges.along path.basedBoundary).backward source) =
      (edges.boundary removed.cell removed.member).backward anchor :=
    (congrArg connector.forward (path.basedBoundary_backward edges source)).trans
      ((connector.forward_backward _).trans (same anchor).symm)
  exact (lifted.grid_agreement anchor).trans (congrArg corner.label moved.symm)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
