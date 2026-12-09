module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Actual shared vertices along the retained inward hole word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- Both vertices of an actual inward hole edge stay in its original branch box.

The original source position and sheet identify the indexed edge.
Reversing the original dyadic boundary word exchanges its two contained
endpoints while preserving the same coarse branch box.
-/
public theorem indexedEdge_inside (boundary : exteriors.HoleBoundary neighbors hole)
    {sewing : exteriors.Sewing} {vertices : VertexBank refined} (identified : sewing.Vertices vertices)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ boundary.indexedEdges identified) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    box.Contains (vertices.coordinate edge.start) ∧ box.Contains (vertices.coordinate edge.finish) := by
  let box := (faces.holes[hole.val]'hole.isLt).cell.box
  obtain ⟨position, sheet, reading⟩ := (boundary.mem_indexedEdges identified edge).mp member
  let key := boundary.keys[position.val]'position.isLt
  have inward : key ∈ PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.boundaryEdges chosenDepth box) :=
    boundary.keys_eq ▸ List.getElem_mem position.isLt
  have geometric := (PreparedBoxBoundary.mem_reverseEdges _ key.swap).mp inward
  have endpoints := PreparedBoxBoundary.boundaryEdges_contains chosenDepth box geometric
  have coordinates : (vertices.coordinate edge.start, vertices.coordinate edge.finish) = key :=
    (congrArg (fun original : Stokes.OrientedEdge vertices.count =>
      (vertices.coordinate original.start, vertices.coordinate original.finish)) reading).symm.trans
      ((identified.occurrenceEdge_coordinates (boundary.occurrence position) sheet).trans (boundary.key_eq position))
  have first : vertices.coordinate edge.start = key.1 := congrArg Prod.fst coordinates
  have last : vertices.coordinate edge.finish = key.2 := congrArg Prod.snd coordinates
  exact ⟨Eq.mpr (congrArg box.Contains first) endpoints.2, Eq.mpr (congrArg box.Contains last) endpoints.1⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
