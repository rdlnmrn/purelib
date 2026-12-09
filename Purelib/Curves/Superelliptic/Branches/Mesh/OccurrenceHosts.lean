module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary

/-! # Triangle ownership of the original lifted exterior occurrence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}

/-- Read the native ordinary triangle of a saved signed occurrence at its actual incoming sheet.

The original occurrence fixes the cell, bounded exterior row and signed
edge. Its exterior incidence pays the same original bounded triangle and
both ordered corners. The supplied refinement and exterior banks remain
actual inputs so no cell or exterior preparation is repeated.
-/
public def Occurrence.prepareHost (refined : Refinement cells chosenDepth) (exteriors : Exteriors refined)
    (occurrence : exteriors.Occurrence) (sheet : Fin degree.value) :
    LiftedWord.HostEntry (refined.mesh occurrence.face)
      (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) := by
  let edge := occurrence.entry.1.indexedEdge occurrence.entry.2 sheet
  let mesh := refined.mesh occurrence.face
  let exterior := exteriors.get occurrence.face
  have incident := exterior.edge_mem_triangles edge (occurrence.indexedEdge_mem sheet)
  let owner := TriangleEdgeOwner.find edge mesh.triangles incident
  exact ⟨⟨edge, rfl⟩, owner, TriangleEdgeOwner.find_edge edge mesh.triangles incident⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
