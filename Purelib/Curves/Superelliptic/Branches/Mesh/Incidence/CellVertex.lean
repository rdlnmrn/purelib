module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.CellVertex.Seam
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.LeafVertex
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.Topology.Mesh.IndexedQuadrilaterals

/-! # Fixed vertex walks within one retained original coarse cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks
open CornerWalks
open Purelib.Geometry.Rational.Box.Gaussian

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Polygon.Stokes

/-- An incident triangle vertex is the start of one of its original signed sides. -/
private theorem vertex_start {count : Nat} (triangle : OrientedTriangle count) (vertex : Fin count)
    (inside : CornerWalks.OrientedTriangle.ContainsVertex triangle vertex) :
    ∃ side : Fin 3, (triangle.edge side).start = vertex := by
  rcases inside with first | second | third
  · exact ⟨0, first.symm⟩
  · exact ⟨1, second.symm⟩
  · exact ⟨2, third.symm⟩

/-- Two incident faces in one actual coarse cell have a signed walk through the shared label.

The native corner coordinates select two bounded leaves. Their original
quadrant enumeration supplies intermediate leaf positions. Each step
uses the stored paid seam or the original diagonal of a single leaf.
-/
public theorem cell_vertex_path (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (contacts : coordinates.InternalContacts) (cell : Fin faces.regulars.length)
    (first last : FaceIndex (coordinates.get cell)) (vertex : Fin vertices.count) :
    let native (face : FaceIndex (coordinates.get cell)) :=
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) face)
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (native first)) vertex →
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces (native last)) vertex →
    Nonempty {walk : DualWalk assembly.triangulation.faces (native first) (native last) //
      DualWalk.AtVertex vertex walk} := by
  intro native firstAt lastAt
  let mesh := refined.mesh cell
  let coordinate := coordinates.get cell
  let saved := contacts.get cell
  let box := (faces.regularAt cell).cell.box
  let table := assembly.triangulation.faces
  let inclusion := identified.cellMap cell
  let firstIndex := Mesh.Coordinates.encode mesh coordinate first
  have mapped : table (native first) = VertexSewing.OrientedTriangle.map inclusion
      (mesh.triangulation.faces firstIndex) :=
    (assembly.faces_encode cell firstIndex).trans
      ((congrArg (fun value : Triangulation vertices.count mesh.triangles.length =>
        value.faces firstIndex) (meshes.get_eq cell)).trans (mesh.triangulation.map_faces inclusion firstIndex))
  have firstRead := Eq.mp (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex triangle vertex)
    mapped) firstAt
  let original := CornerWalks.OrientedTriangle.ContainsVertex.preimage inclusion
    (mesh.triangulation.faces firstIndex) vertex firstRead
  let fixed := inclusion original.1
  let point := mesh.vertices.coordinate original.1
  have fixedRead : fixed = vertex := original.2.val
  have pointRead : vertices.coordinate vertex = point :=
    (congrArg vertices.coordinate fixedRead.symm).trans (identified.cellMap_coordinate cell original.1).symm
  let Present (face : FaceIndex coordinate) := CornerWalks.OrientedTriangle.ContainsVertex (table (native face)) fixed
  let Walk (start finish : FaceIndex coordinate) :=
    {walk : DualWalk table (native start) (native finish) // DualWalk.AtVertex fixed walk}
  have firstPresent : Present first :=
    Eq.mpr (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (table (native first))) fixedRead) firstAt
  have lastPresent : Present last :=
    Eq.mpr (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (table (native last))) fixedRead) lastAt
  have corner (face : FaceIndex coordinate) (contains : Present face) (code : Fin saved.geometry.width)
      (row : saved.geometryRow code = face.1) :
      ∃ side : Fin 4, Corners.sideStart (saved.geometryBox code) side = point := by
    obtain ⟨side, atSide⟩ := vertex_start (table (native face)) fixed contains
    have read := congrArg Prod.fst (assembly.leaf_edge_coordinates coordinates cell face.1 face.2.1 face.2.2 side)
    let slot := IndexedQuadrilaterals.IndexedQuadrilateral.faceCorner face.2.2 side
    let leaf := (Mesh.Coordinates.leaf mesh coordinate face.1).1.val
    have cornerRead : Corners.sideStart leaf slot = point :=
      read.symm.trans ((congrArg vertices.coordinate (atSide.trans fixedRead)).trans pointRead)
    have same := (congrArg (fun selected => (Mesh.Coordinates.leaf mesh coordinate selected).1.val) row.symm).trans
      (saved.geometryBox_eq code)
    exact ⟨slot, (congrArg (fun box => Corners.sideStart box slot) same.symm).trans cornerRead⟩
  obtain ⟨firstCode, firstRow⟩ := saved.geometryRow_surjective first.1
  obtain ⟨lastCode, lastRow⟩ := saved.geometryRow_surjective last.1
  let depth := ((cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor
    |>.withDepthFloor chosenDepth).depth
  let length : saved.geometry.width = (PreparedBoxPartitions.cells depth box).length :=
    saved.geometry.width_eq.trans (PreparedBoxPartitions.cells_length depth box).symm
  let listed := Fin.cast length
  obtain ⟨middle, firstStep, lastStep⟩ := PreparedBoxPartitions.corner_steps depth box
    (faces.regularAt cell).cell.box_proper point (listed firstCode) (listed lastCode)
    (corner first firstPresent firstCode firstRow) (corner last lastPresent lastCode lastRow)
  let middleCode := Fin.cast length.symm middle
  have middleRead : listed middleCode = middle := Fin.ext rfl
  let Reached (code : Fin saved.geometry.width) :=
    ∃ face : FaceIndex coordinate, face.1 = saved.geometryRow code ∧ Present face ∧ Nonempty (Walk first face)
  have local_walk (left right : FaceIndex coordinate) (sameRow : left.1 = right.1)
      (leftAt : Present left) (rightAt : Present right) : Nonempty (Walk left right) := by
    rcases left with ⟨row, start⟩
    rcases right with ⟨other, finish⟩
    change row = other at sameRow
    cases sameRow
    exact assembly.leaf_vertex_path coordinates cell row start.1 finish.1 start.2 finish.2 fixed leftAt rightAt
  have advance (left right : Fin saved.geometry.width) (source : Reached left)
      (move : listed left = listed right ∨ SideCrossing (saved.geometryBox left) (saved.geometryBox right) point) :
      Reached right := by
    rcases move with same | crossing
    · have equal : left = right :=
        Fin.ext (congrArg (fun index : Fin (PreparedBoxPartitions.cells depth box).length => index.val) same)
      exact equal ▸ source
    · obtain ⟨before, after, beforeRow, afterRow, beforeAt, afterAt, ⟨seam⟩⟩ :=
        assembly.cell_leaf_vertex_crossing coordinates contacts cell original.1 left right crossing
      obtain ⟨current, currentRow, currentAt, ⟨initialWalk⟩⟩ := source
      obtain ⟨within⟩ := local_walk current before (currentRow.trans beforeRow.symm) currentAt beforeAt
      exact ⟨after, afterRow, afterAt,
        ⟨⟨initialWalk.val.append (within.val.append seam.val),
          initialWalk.property.append (within.property.append seam.property)⟩⟩⟩
  have initial : Reached firstCode := ⟨first, firstRow.symm, firstPresent, ⟨⟨.nil (native first), trivial⟩⟩⟩
  have through := advance firstCode middleCode initial (middleRead.symm ▸ firstStep)
  obtain ⟨current, currentRow, currentAt, ⟨initialWalk⟩⟩ :=
    advance middleCode lastCode through (middleRead.symm ▸ lastStep)
  obtain ⟨within⟩ := local_walk current last (currentRow.trans lastRow) currentAt lastPresent
  exact ⟨⟨initialWalk.val.append within.val, fixedRead ▸ initialWalk.property.append within.property⟩⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
