module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Hosts
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership

/-!
# Original triangle hosts of retained lifted hole edges

The finite lookup consumes the same stored local triangle list and returns
its original bounded occurrence and directed side. The global index is the
existing incidence embedding of that same original ordinary-cell face.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole}

namespace LiftedOccurrence

open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)

/-- A retained lifted edge's actual original local triangle host and directed side reading. -/
@[expose] def Host (source : boundary.LiftedOccurrence identified) : Type :=
  {owner : TriangleEdgeOwner (refined.mesh (boundary.occurrence source.position).face).triangles
      source.localEdge //
    ((refined.mesh (boundary.occurrence source.position).face).triangles[owner.position.val]'
      owner.position.isLt).edge owner.first = source.localEdge}

/-- Locate the original directed edge once in its same saved ordinary-cell triangle list.

The original exterior incidence supplies membership. The existing finite
edge-owner lookup retains the first actual local triangle and its original
corner positions; no new triangulation, sheet lift or exterior is built.
-/
def prepareHost (source : boundary.LiftedOccurrence identified) : source.Host := by
  let occurrence := boundary.occurrence source.position
  let mesh := refined.mesh occurrence.face
  let exterior := exteriors.get occurrence.face
  have member : source.localEdge ∈ exterior.edges :=
    Eq.mpr (congrArg (fun edge => edge ∈ exterior.edges) source.localEdge_eq)
      (occurrence.indexedEdge_mem source.sheet)
  have incident : source.localEdge ∈ Stokes.triangleEdgeOccurrences mesh.triangulation.faces :=
    (Stokes.EdgeReordering.mem_iff exterior.incidence source.localEdge).mpr
      (Membership.mem_append.mpr (.inl member))
  have table : List.ofFn mesh.triangulation.faces = mesh.triangles :=
    (OfFn.Basic.ofFn_congr mesh.faces_eq).trans
      (OfFn.Basic.ofFn_getElem mesh.triangles)
  have same : Stokes.triangleEdgeOccurrences mesh.triangulation.faces =
      mesh.triangles.flatMap Stokes.OrientedTriangle.boundary :=
    congrArg (fun triangles : List (Stokes.OrientedTriangle mesh.vertices.count) =>
      triangles.flatMap Stokes.OrientedTriangle.boundary) table
  have retained : source.localEdge ∈ mesh.triangles.flatMap Stokes.OrientedTriangle.boundary :=
    Eq.mp (congrArg (fun edges => source.localEdge ∈ edges) same) incident
  let owner := TriangleEdgeOwner.find source.localEdge mesh.triangles retained
  exact ⟨owner, TriangleEdgeOwner.find_edge source.localEdge mesh.triangles retained⟩

/-- The saved host's original local face reads precisely the source's original directed edge. -/
theorem Host.local_side {source : boundary.LiftedOccurrence identified} (host : source.Host) :
    ((refined.mesh (boundary.occurrence source.position).face).triangulation.faces
      host.val.position).edge host.val.first = source.localEdge :=
  (congrArg (fun triangle => triangle.edge host.val.first)
    ((refined.mesh (boundary.occurrence source.position).face).faces_eq host.val.position)).trans host.property

/-- Embed the saved local host into the same actual assembled affine triangle bank. -/
@[expose] def Host.index {source : boundary.LiftedOccurrence identified} (host : source.Host)
    {meshes : identified.Meshes} (assembly : meshes.Incidence) : Fin assembly.count :=
  assembly.encode (boundary.occurrence source.position).face host.val.position

/-- The saved original local side is the identical mapped packet edge in the assembled affine mesh.

The original incidence embedding retains its selected ordinary face and
local triangle index. Its existing common vertex map transports all three
corners and the same original directed side without another host lookup.
-/
theorem Host.side {source : boundary.LiftedOccurrence identified} (host : source.Host)
    {meshes : identified.Meshes} (assembly : meshes.Incidence) :
    (assembly.triangulation.faces (host.index assembly)).edge host.val.first = source.edge := by
  exact (assembly.edge_encode (boundary.occurrence source.position).face host.val.position host.val.first).trans
    ((congrArg (VertexSewing.OrientedEdge.map
      (identified.cellMap (boundary.occurrence source.position).face)) host.local_side).trans source.mapped_eq.symm)

end LiftedOccurrence

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
