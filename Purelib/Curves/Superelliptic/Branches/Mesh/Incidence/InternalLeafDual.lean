module
public import Purelib.Topology.Mesh.DualWalks

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Roots.Power.MeshCoords.LeafContacts.Queries
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
import Purelib.Topology.Mesh.DualWalks.Contact
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side.Incoming
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Roots.Power.MeshCoords.LeafContacts.Rows
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Dual crossings of the actual retained same-cell leaf contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon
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

/-- Project the two positive native sources of one original same-cell leaf contact.

Both sides retain their original face positions and corner orders. The
stored sheet comparison identifies the common indexed endpoints.
-/
public def internalLeafSourceContact (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (sheet : Fin degree.value) :
    SourceContact assembly.triangulation.faces := by
  let mesh := refined.mesh cell
  let seam := retained.seam
  let lastSheet := seam.lastSheet sheet
  let first := Refinement.Coordinates.sourceOfSide coordinates assembly cell retained.firstLocation
    seam.first.2.val sheet
  let last := Refinement.Coordinates.sourceOfSide coordinates assembly cell retained.lastLocation
    seam.last.2.val lastSheet
  let faces := assembly.triangulation.faces
  let firstEdge := seam.first.1.indexedEdge seam.first.2.val sheet
  let lastEdge := seam.last.1.indexedEdge seam.last.2.val lastSheet
  let map := VertexSewing.OrientedEdge.map (identified.cellMap cell)
  have firstEndpoint : firstEdge.start = lastEdge.finish :=
    mesh.vertices.value_distinguish _ _ (seam.source_coordinate sheet) (seam.source_equivalent sheet)
  have lastEndpoint : firstEdge.finish = lastEdge.start :=
    mesh.vertices.value_distinguish _ _ (seam.target_coordinate sheet) (seam.target_equivalent sheet)
  have nativeOpposite : lastEdge = firstEdge.reverse :=
    congrArg₂ Stokes.OrientedEdge.mk lastEndpoint.symm firstEndpoint.symm
  have firstRead := Refinement.Coordinates.sourceOfSide_project coordinates assembly cell retained.firstLocation
    seam.first.2.val sheet
  have lastRead := Refinement.Coordinates.sourceOfSide_project coordinates assembly cell retained.lastLocation
    seam.last.2.val lastSheet
  have opposite : last.project faces = (first.project faces).reverse :=
    lastRead.trans ((congrArg map nativeOpposite).trans
      ((VertexSewing.OrientedEdge.map_reverse (identified.cellMap cell) firstEdge).trans
        (congrArg Stokes.OrientedEdge.reverse firstRead).symm))
  exact ⟨first, last, opposite⟩

/-- The left source is the original earlier leaf side at its paid incoming sheet. -/
public theorem internalLeafSourceContact_left
    (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined) (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (sheet : Fin degree.value) :
    (assembly.internalLeafSourceContact coordinates cell retained sheet).left =
      Refinement.Coordinates.sourceOfSide coordinates assembly cell retained.firstLocation
        retained.seam.first.2.val sheet := (rfl)

/-- The right source is the original later leaf side at its matched incoming sheet. -/
public theorem internalLeafSourceContact_right
    (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined) (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (sheet : Fin degree.value) :
    (assembly.internalLeafSourceContact coordinates cell retained sheet).right =
      Refinement.Coordinates.sourceOfSide coordinates assembly cell retained.lastLocation
        retained.seam.last.2.val (retained.seam.lastSheet sheet) := (rfl)

/-- Both original internal contact sources use the positive cyclic order of their native triangle. -/
public theorem internalLeafSourceContact_cyclic
    (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined) (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (sheet : Fin degree.value) :
    let source := assembly.internalLeafSourceContact coordinates cell retained sheet
    source.left.last = cyclicSuccessor (by decide) source.left.first ∧
      source.right.last = cyclicSuccessor (by decide) source.right.first := by
  let seam := retained.seam
  exact ⟨Refinement.Coordinates.sourceOfSide_cyclic coordinates assembly cell retained.firstLocation
      seam.first.2.val sheet retained.firstReversed_eq,
    Refinement.Coordinates.sourceOfSide_cyclic coordinates assembly cell retained.lastLocation
      seam.last.2.val (seam.lastSheet sheet) retained.lastReversed_eq⟩

/-- Cross the two native sides of one retained internal leaf seam on the actual assembled incidence.

Both side locations and the transported sheet come from the original
saved contact. Agreement of coordinates and retained root names in their
common local bank identifies the reversed indexed sides.
-/
public def internalLeafDualStep (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length)
    {contact : Mesh.Coordinates.LeafContact (coordinates.get cell) (refined.moves cell)}
    (retained : contact.Prepared) (sheet : Fin degree.value) :
    let mesh := refined.mesh cell
    let coordinate := coordinates.get cell
    DualWalk assembly.triangulation.faces
      (assembly.encode cell (Mesh.Coordinates.encode mesh coordinate (retained.firstPosition sheet)))
      (assembly.encode cell (Mesh.Coordinates.encode mesh coordinate (retained.lastPosition sheet))) := by
  let source := assembly.internalLeafSourceContact coordinates cell retained sheet
  have order := assembly.internalLeafSourceContact_cyclic coordinates cell retained sheet
  let faces := assembly.triangulation.faces
  have firstMember : source.left.project faces ∈ (faces source.left.source).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨source.left.first, (source.left.project_eq_edge order.1).symm⟩
  have lastMember : source.right.project faces ∈ (faces source.right.source).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨source.right.first, (source.right.project_eq_edge order.2).symm⟩
  exact DualWalk.ofContact source firstMember lastMember

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
