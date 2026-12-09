module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Original triangle hosts in the retained common incidence bank

A stored local host embeds through the same original cell and face index.
Its directed-side certificate supplies the exact mapped boundary edge;
no new owner lookup, mesh or incidence assembly is constructed.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Every encoded original triangle side is its same directed side under the retained common vertex map.

The actual incidence and mapped-cell caches retain the original bounded
face and side. This law maps those same three ordered vertices, without
selecting another triangle or assuming any edge-owner adjacency property.
-/
theorem edge_encode (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) (side : Fin 3) :
    (assembly.triangulation.faces (assembly.encode face index)).edge side =
      VertexSewing.OrientedEdge.map (identified.cellMap face)
        (((refined.mesh face).triangulation.faces index).edge side) := by
  let mesh := refined.mesh face
  let labels := identified.cellMap face
  let triangle := mesh.triangulation.faces index
  have original := assembly.faces_encode face index
  have mapped : (meshes.get face).faces index = VertexSewing.OrientedTriangle.map labels triangle :=
    (congrArg (fun current => current.faces index) (meshes.get_eq face)).trans
      (mesh.triangulation.map_faces labels index)
  have sideMap : (VertexSewing.OrientedTriangle.map labels triangle).edge side =
      VertexSewing.OrientedEdge.map labels (triangle.edge side) := by
    unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map VertexSewing.OrientedEdge.map
    split
    · rfl
    · split <;> rfl
  exact (congrArg (fun current => current.edge side) (original.trans mapped)).trans sideMap

/-- The active labels are exactly the common images of original directed triangle corners.

Each active label comes from a bounded regular cell, its actual retained
local triangle, and its original signed side. Conversely, the same side
is retained in the assembled bank at the exact original encoded position.
-/
theorem activeVertex_mem_iff (assembly : Incidence meshes) (active : assembly.triangulation.ActiveVertices)
    (vertex : Fin vertices.count) :
    vertex ∈ active.labels ↔
      ∃ (face : Fin faces.regulars.length) (index : Fin (refined.mesh face).triangles.length) (side : Fin 3),
        identified.cellMap face (((refined.mesh face).triangulation.faces index).edge side).start = vertex := by
  constructor
  · intro member
    obtain ⟨global, side, same⟩ := (active.mem_iff vertex).mp member
    let face := (assembly.decode global).1
    let index := assembly.localIndex global
    have retained := (assembly.faces_encode face index).trans (assembly.faces_eq global).symm
    have starts := congrArg (fun triangle => (triangle.edge side).start) retained
    have mapped := congrArg Stokes.OrientedEdge.start (assembly.edge_encode face index side)
    exact ⟨face, index, side, mapped.symm.trans (starts.trans same)⟩
  · rintro ⟨face, index, side, same⟩
    have mapped := congrArg Stokes.OrientedEdge.start (assembly.edge_encode face index side)
    exact (active.mem_iff vertex).mpr ⟨assembly.encode face index, side, mapped.trans same⟩

/-- Embed one actual cached local host and retain its original directed side at the exact global face index.

The same supplied incidence encodes the host's original bounded triangle
position once. The host entry's additional directed-side equation and
cached-edge identity prove the mapped side; the bare owner alone is not
required to identify its selected corner with an adjacent directed side.
-/
def embedHost (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    {expected : Stokes.OrientedEdge (refined.mesh face).vertices.count}
    (entry : LiftedWord.HostEntry (refined.mesh face) expected) :
    {index : Fin assembly.count //
      (assembly.triangulation.faces index).edge entry.owner.first =
        VertexSewing.OrientedEdge.map (identified.cellMap face) expected} :=
  let index := assembly.encode face entry.owner.position
  have side := (assembly.edge_encode face entry.owner.position entry.owner.first).trans
    (congrArg (VertexSewing.OrientedEdge.map (identified.cellMap face))
      (entry.face_side.trans entry.edge_eq))
  ⟨index, side⟩

/-- The retained embedded host index is exactly the original incidence encoding of its same local owner. -/
theorem embedHost_index (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    {expected : Stokes.OrientedEdge (refined.mesh face).vertices.count}
    (entry : LiftedWord.HostEntry (refined.mesh face) expected) :
    (assembly.embedHost face entry).val = assembly.encode face entry.owner.position := by
  rfl

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
