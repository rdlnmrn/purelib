module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Data.List.Membership

/-! # Reversed sides of the retained ordinary boundary -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- The reverse of a surviving ordinary boundary side is absent from its complete original face spine.

Retain the actual ordinary triangulation's boundary and internal pairs.
Its edge reordering, duplicate-free directed sides and reduced boundary
identify the original opposite occurrence as absent.
-/
public theorem boundary_reverse_not_occurs (assembly : Incidence meshes)
    (coordinates : Refinement.Coordinates refined) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ assembly.triangulation.boundary) :
    edge.reverse ∉ Stokes.triangleEdgeOccurrences assembly.triangulation.faces := by
  let mesh := assembly.triangulation
  let retained : EdgeCancellation (Stokes.triangleEdgeOccurrences mesh.faces) :=
    ⟨mesh.boundary, mesh.internalEdges, mesh.incidence,
      fun original boundary => (Stokes.EdgeReordering.mem_iff mesh.incidence original).mpr
        (Membership.mem_append.mpr (.inl boundary)), assembly.boundary_noReversePair⟩
  have nonloop := assembly.combined_boundary_nonloop edge ((assembly.boundary_mem_iff edge).mp member).1
  exact ((retained.boundary_mem_iff (assembly.edgeOccurrences_nodup coordinates) edge nonloop).mp member).2

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
