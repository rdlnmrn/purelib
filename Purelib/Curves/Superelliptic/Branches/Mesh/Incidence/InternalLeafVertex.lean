module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.RootIsolation.Power.MeshCoords.LeafContacts.Queries
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Nodup

/-! # Corner paths across already retained ordinary leaf seams -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh
open CornerWalks
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- At a retained seam endpoint the original native label selects a true crossing on its own sheet.

The original signed endpoint table recovers the exact local vertex by its
coordinate and bounded sheet. The saved same-cell contact exchanges the
two original directed sides at that label. Both endpoint faces and the
complete one-step walk retain the actual assembled vertex.
-/
public theorem internal_leaf_vertex_path (assembly : Incidence meshes)
    (coordinates : Refinement.Coordinates refined) (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (vertex : Fin (refined.mesh cell).vertices.count) :
    let pair := retained.seam.first
    let point := (refined.mesh cell).vertices.coordinate vertex
    let key := Mesh.EdgeBank.signedKey pair.1 pair.2.val
    let fixed := identified.cellMap cell vertex
    let index (position : Mesh.Coordinates.FaceIndex (coordinates.get cell)) :=
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position)
    (point = key.1 ∨ point = key.2) →
    ∃ sheet : Fin degree.value,
      CornerWalks.OrientedTriangle.ContainsVertex
        (assembly.triangulation.faces (index (retained.firstPosition sheet))) fixed ∧
      CornerWalks.OrientedTriangle.ContainsVertex
        (assembly.triangulation.faces (index (retained.lastPosition sheet))) fixed ∧
      Nonempty {walk : DualWalk assembly.triangulation.faces
        (index (retained.firstPosition sheet)) (index (retained.lastPosition sheet)) //
        DualWalk.AtVertex fixed walk} := by
  intro pair point key fixed index incident
  let bank := (refined.mesh cell).vertices
  let sheet := bank.sheet vertex
  let includeVertex := identified.cellMap cell
  have recover (selected : Gaussian.Basic.Canonical) (present : selected ∈ bank.coordinates)
      (read : point = selected) : bank.index selected present sheet = vertex := by
    let index := bank.index selected present sheet
    have coordinates := (bank.coordinate_index selected present sheet).trans read.symm
    have position : Code.first degree.positive index = Code.first degree.positive vertex :=
      Fin.ext (Nodup.getElem_index_injective bank.coordinates_nodup
        (Code.first degree.positive index).isLt (Code.first degree.positive vertex).isLt coordinates)
    have label : Code.second degree.positive index = Code.second degree.positive vertex :=
      bank.sheet_index selected present sheet
    exact (Code.encode_decode degree.positive index).symm.trans
      ((congrArg₂ Code.encode position label).trans (Code.encode_decode degree.positive vertex))
  obtain ⟨incoming, picked⟩ : ∃ incoming : Fin degree.value,
      vertex = (pair.1.indexedEdge pair.2.val incoming).start ∨
        vertex = (pair.1.indexedEdge pair.2.val incoming).finish := by
    rcases incident with atSource | atTarget
    · let endpoints := pair.1.indexedEdge_endpoints pair.2.val sheet
      exact ⟨sheet, .inl ((recover key.1 (pair.1.signedFirstMember pair.2.val) atSource).symm.trans
        endpoints.1.symm)⟩
    · let matching := Mesh.EdgeBank.signedMatching pair.1 pair.2.val
      let incoming := matching.backward sheet
      let endpoints := pair.1.indexedEdge_endpoints pair.2.val incoming
      have read := (congrArg (bank.index key.2 (pair.1.signedLastMember pair.2.val))
        (matching.forward_backward sheet)).trans (recover key.2 (pair.1.signedLastMember pair.2.val) atTarget)
      exact ⟨incoming, .inr ((endpoints.2.trans read).symm)⟩
  let actual := assembly.internalLeafSourceContact coordinates cell retained incoming
  let table := assembly.triangulation.faces
  let edge := actual.left.project table
  let projected := VertexSewing.OrientedEdge.map includeVertex (pair.1.indexedEdge pair.2.val incoming)
  have sideRead : edge = projected :=
    (congrArg (fun source => source.project table)
      (assembly.internalLeafSourceContact_left coordinates cell retained incoming)).trans
      (Refinement.Coordinates.sourceOfSide_project coordinates assembly cell retained.firstLocation pair.2.val incoming)
  have chosen : fixed = edge.start ∨ fixed = edge.finish := by
    have mapped : fixed = projected.start ∨ fixed = projected.finish :=
      picked.elim (fun start => .inl (congrArg includeVertex start))
        (fun finish => .inr (congrArg includeVertex finish))
    exact Eq.mpr (congrArg (fun value => fixed = value.start ∨ fixed = value.finish) sideRead) mapped
  have order := assembly.internalLeafSourceContact_cyclic coordinates cell retained incoming
  have first : edge ∈ (table actual.left.source).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨actual.left.first, (actual.left.project_eq_edge order.1).symm⟩
  have last : edge.reverse ∈ (table actual.right.source).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨actual.right.first, (actual.right.project_eq_edge order.2).symm.trans actual.opposite⟩
  let Crossing (first last : Fin assembly.count) :=
    CornerWalks.OrientedTriangle.ContainsVertex (table first) fixed ∧
    CornerWalks.OrientedTriangle.ContainsVertex (table last) fixed ∧
    Nonempty {walk : DualWalk table first last // DualWalk.AtVertex fixed walk}
  have original : Crossing actual.left.source actual.right.source :=
    ⟨CornerWalks.OrientedTriangle.edge_contains first chosen,
      CornerWalks.OrientedTriangle.edge_contains last chosen.symm,
      ⟨⟨.cons edge first last (.nil _), chosen, trivial⟩⟩⟩
  have firstRead : actual.left.source = index (retained.firstPosition incoming) :=
    congrArg (fun source => source.source)
      (assembly.internalLeafSourceContact_left coordinates cell retained incoming)
  have lastRead : actual.right.source = index (retained.lastPosition incoming) :=
    congrArg (fun source => source.source)
      (assembly.internalLeafSourceContact_right coordinates cell retained incoming)
  exact ⟨incoming, Eq.mp (congrArg₂ Crossing firstRead lastRead) original⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
