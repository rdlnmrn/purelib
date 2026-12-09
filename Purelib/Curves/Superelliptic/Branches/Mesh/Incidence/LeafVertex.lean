module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.DirectedSides
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Mesh.QuadrilateralDual
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-! # Fixed vertex paths between the actual triangle halves of one ordinary leaf -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Mesh.QuadrilateralDual (QuadOccurrence)
open Purelib.Topology.Polygon.Stokes
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- A corner of the supplied native half identifies its original bounded quadrilateral corner. -/
private theorem corner_index {count facesCount : Nat}
    {faces : Fin facesCount → OrientedTriangle count}
    {quad : IndexedQuadrilaterals.IndexedQuadrilateral count} (located : QuadOccurrence faces quad)
    (half : Bool) (vertex : Fin count) (inside : CornerWalks.OrientedTriangle.ContainsVertex
      (faces (located.triangle half)) vertex) :
    ∃ index : Fin 4, vertex = quad.corner index := by
  rcases CornerWalks.QuadOccurrence.corner_of_contains located half inside with first | second | third | fourth
  · exact ⟨0, first.trans quad.corner_zero.symm⟩
  · exact ⟨1, second.trans quad.corner_one.symm⟩
  · exact ⟨2, third.trans quad.corner_two.symm⟩
  · exact ⟨3, fourth.trans quad.corner_three.symm⟩

/-- Both incident triangles of one retained ordinary leaf connect at their original common vertex.

The original cell injection recovers one native vertex. Its actual
rectangle corner and the saved root transport determine the incoming
sheet. When the two halves differ the original diagonal contains the
same vertex. The result retains the native face and side occurrences.
-/
public theorem leaf_vertex_path (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (vertex : Fin vertices.count) :
    let index (sheet : Fin degree.value) (half : Fin 2) :=
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨row, sheet, half⟩)
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (index firstSheet firstHalf)) vertex →
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (index lastSheet lastHalf)) vertex →
    Nonempty {walk : DualWalk assembly.triangulation.faces (index firstSheet firstHalf) (index lastSheet lastHalf) //
      DualWalk.AtVertex vertex walk} := by
  intro index firstAt lastAt
  let mesh := refined.mesh cell
  let coordinate := coordinates.get cell
  let leaf := coordinate.leaf mesh row
  let quad := leaf.2.quadrilateralAt
  let localIndex (sheet : Fin degree.value) (half : Fin 2) :=
    Mesh.Coordinates.encode mesh coordinate ⟨row, sheet, half⟩
  let locate (sheet : Fin degree.value) : QuadOccurrence mesh.triangulation.faces (quad sheet) :=
    ⟨localIndex sheet 0, localIndex sheet 1, Mesh.Coordinates.face_encode mesh coordinate ⟨row, sheet, 0⟩,
      Mesh.Coordinates.face_encode mesh coordinate ⟨row, sheet, 1⟩⟩
  let upper (half : Fin 2) := decide (half.val = 1)
  have location (sheet : Fin degree.value) (half : Fin 2) :
      (locate sheet).triangle (upper half) = localIndex sheet half :=
    Fin.cases rfl (Fin.cases rfl (fun impossible => nomatch impossible)) half
  let inclusion := identified.cellMap cell
  have mapped (position : Fin mesh.triangles.length) :
      assembly.triangulation.faces (assembly.encode cell position) =
        VertexSewing.OrientedTriangle.map inclusion (mesh.triangulation.faces position) :=
    (assembly.faces_encode cell position).trans
      ((congrArg (fun value : Triangulation vertices.count mesh.triangles.length =>
        value.faces position) (meshes.get_eq cell)).trans
        (mesh.triangulation.map_faces inclusion position))
  have firstRead := Eq.mp (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex triangle vertex)
    (mapped (localIndex firstSheet firstHalf))) firstAt
  have lastRead := Eq.mp (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex triangle vertex)
    (mapped (localIndex lastSheet lastHalf))) lastAt
  let firstNative := CornerWalks.OrientedTriangle.ContainsVertex.preimage inclusion
    (mesh.triangulation.faces (localIndex firstSheet firstHalf)) vertex firstRead
  let lastNative := CornerWalks.OrientedTriangle.ContainsVertex.preimage inclusion
    (mesh.triangulation.faces (localIndex lastSheet lastHalf)) vertex lastRead
  have shared : firstNative.1 = lastNative.1 :=
    identified.cell_injective cell (firstNative.2.val.trans lastNative.2.val.symm)
  have firstLocal : CornerWalks.OrientedTriangle.ContainsVertex
      (mesh.triangulation.faces ((locate firstSheet).triangle (upper firstHalf))) firstNative.1 :=
    Eq.mpr (congrArg (fun face => CornerWalks.OrientedTriangle.ContainsVertex
      (mesh.triangulation.faces face) firstNative.1) (location firstSheet firstHalf)) firstNative.2.property
  have lastLocal : CornerWalks.OrientedTriangle.ContainsVertex
      (mesh.triangulation.faces ((locate lastSheet).triangle (upper lastHalf))) firstNative.1 :=
    Eq.mpr (congrArg (fun face => CornerWalks.OrientedTriangle.ContainsVertex
      (mesh.triangulation.faces face) firstNative.1) (location lastSheet lastHalf))
      (shared.symm ▸ lastNative.2.property)
  obtain ⟨firstCorner, firstCornerRead⟩ := corner_index (locate firstSheet) (upper firstHalf) firstNative.1 firstLocal
  obtain ⟨lastCorner, lastCornerRead⟩ := corner_index (locate lastSheet) (upper lastHalf) firstNative.1 lastLocal
  have proper := PreparedBoxPartitions.cells_proper _ (faces.regularAt cell).cell.box_proper leaf.1.property
  have reads (sheet : Fin degree.value) (corner : Fin 4) :
      mesh.vertices.coordinate ((quad sheet).corner corner) =
        Purelib.Geometry.Rational.Box.Gaussian.Corners.sideStart leaf.1.val corner :=
    (congrArg (fun stored => mesh.vertices.coordinate (stored.corner corner))
      (leaf.2.quadrilateralAt_eq sheet)).trans
      (liftedCorner_coordinate mesh.vertices leaf.2.corners sheet corner)
  have sameCorner := leafCorner_injective proper ((reads firstSheet firstCorner).symm.trans
    ((congrArg mesh.vertices.coordinate (firstCornerRead.symm.trans lastCornerRead)).trans
      (reads lastSheet lastCorner)))
  have sheetEq : firstSheet = lastSheet := by
    apply liftedCorner_sheet mesh.vertices leaf.2.corners firstCorner
    have samePoint := firstCornerRead.symm.trans
      (lastCornerRead.trans (congrArg (quad lastSheet).corner sameCorner.symm))
    exact (congrArg (fun stored => stored.corner firstCorner) (leaf.2.quadrilateralAt_eq firstSheet)).symm.trans
      (samePoint.trans (congrArg (fun stored => stored.corner firstCorner) (leaf.2.quadrilateralAt_eq lastSheet)))
  have distinct : (quad firstSheet).second ≠ (quad firstSheet).fourth := by
    intro same
    have cornerRead := (quad firstSheet).corner_one.trans (same.trans (quad firstSheet).corner_three.symm)
    have corners : (1 : Fin 4) = 3 := leafCorner_injective proper
      ((reads firstSheet 1).symm.trans ((congrArg mesh.vertices.coordinate cornerRead).trans (reads firstSheet 3)))
    exact (by decide : (1 : Fin 4) ≠ 3) corners
  subst lastSheet
  let walk := (locate firstSheet).connect (upper firstHalf) (upper lastHalf)
  have atVertex := CornerWalks.QuadOccurrence.connect_at (locate firstSheet) distinct
    (upper firstHalf) (upper lastHalf) firstLocal lastLocal
  let original := walk.map assembly.triangulation.faces inclusion (assembly.encode cell) mapped
  have fixed := atVertex.map assembly.triangulation.faces inclusion (assembly.encode cell) mapped
  let Paths (first last : Fin assembly.count) :=
    Nonempty {walk : DualWalk assembly.triangulation.faces first last // DualWalk.AtVertex vertex walk}
  have endpoints := congrArg₂ Paths
    (congrArg (assembly.encode cell) (location firstSheet firstHalf))
    (congrArg (assembly.encode cell) (location firstSheet lastHalf))
  exact Eq.mp endpoints ⟨⟨original, firstNative.2.val ▸ fixed⟩⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
