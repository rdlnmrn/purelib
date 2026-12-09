module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Original assembled source contacts of the saved ordinary exterior seams -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Mesh.EdgeBank (signedKey)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}

namespace ContactAt

variable {candidateIndex : Fin sewing.candidates.length}

/-- The exact original first signed source face and ordered corners. -/
@[expose] public def firstSource (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) : SourceEdge assembly.count :=
  Refinement.Coordinates.sourceOfSide leafCoordinates assembly (sewing.candidateAt candidateIndex).first.face
    contact.firstLocation contact.seam.first.2.val sheet

/-- The exact original second signed source at the sheet transported by the same seam. -/
@[expose] public def lastSource (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) : SourceEdge assembly.count :=
  Refinement.Coordinates.sourceOfSide leafCoordinates assembly (sewing.candidateAt candidateIndex).last.face
    contact.lastLocation contact.seam.last.2.val (contact.seam.lastSheet sheet)

/-- The first source projects to the same original indexed edge used by the saved sewing. -/
public theorem firstSource_project (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    (contact.firstSource assembly sheet).project assembly.triangulation.faces =
      VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt candidateIndex).first.face)
        (contact.seam.first.1.indexedEdge contact.seam.first.2.val sheet) :=
  Refinement.Coordinates.sourceOfSide_project leafCoordinates assembly (sewing.candidateAt candidateIndex).first.face
    contact.firstLocation contact.seam.first.2.val sheet

/-- The second source projects to the same original indexed edge at the transported sheet. -/
public theorem lastSource_project (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    (contact.lastSource assembly sheet).project assembly.triangulation.faces =
      VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt candidateIndex).last.face)
        (contact.seam.last.1.indexedEdge contact.seam.last.2.val (contact.seam.lastSheet sheet)) :=
  Refinement.Coordinates.sourceOfSide_project leafCoordinates assembly (sewing.candidateAt candidateIndex).last.face
    contact.lastLocation contact.seam.last.2.val (contact.seam.lastSheet sheet)

/-- Assemble the two actual original source occurrences of this saved ordinary exterior seam.

Both source projections use the same retained global vertex mapping.
The opposite orientation is the original sewing's literal vertex law at
the transported sheet.
-/
@[expose] public def sourceContact (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) : SourceContact assembly.triangulation.faces := by
  let candidate := sewing.candidateAt candidateIndex
  let opposite (seam : candidate.Seam) : Prop :=
    VertexSewing.OrientedEdge.map (identified.cellMap candidate.last.face)
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet)) =
      (VertexSewing.OrientedEdge.map (identified.cellMap candidate.first.face)
        (seam.first.1.indexedEdge seam.first.2.val sheet)).reverse
  have sewn : opposite contact.seam :=
    Eq.mpr (congrArg opposite contact.seam_eq) (identified.indexed_opposite candidateIndex sheet)
  exact ⟨contact.firstSource assembly sheet, contact.lastSource assembly sheet,
    (contact.lastSource_project assembly sheet).trans
      (sewn.trans (congrArg Stokes.OrientedEdge.reverse (contact.firstSource_project assembly sheet)).symm)⟩

/-- The two source faces come from distinct original ordinary cells. -/
public theorem sourceContact_sources_ne (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    (contact.sourceContact assembly sheet).left.source ≠ (contact.sourceContact assembly sheet).right.source := by
  let candidate := sewing.candidateAt candidateIndex
  let first := contact.firstSource assembly sheet
  let last := contact.lastSource assembly sheet
  have firstCell : (assembly.decode first.source).1 = candidate.first.face :=
    Refinement.Coordinates.sourceOfSide_cell leafCoordinates assembly candidate.first.face
      contact.firstLocation contact.seam.first.2.val sheet
  have lastCell : (assembly.decode last.source).1 = candidate.last.face :=
    Refinement.Coordinates.sourceOfSide_cell leafCoordinates assembly candidate.last.face
      contact.lastLocation contact.seam.last.2.val (contact.seam.lastSheet sheet)
  intro same
  have cells : (assembly.decode first.source).1 = (assembly.decode last.source).1 :=
    congrArg (fun index => (assembly.decode index).1) same
  exact (Nat.ne_of_lt candidate.property.1)
    (congrArg Fin.val (firstCell.symm.trans (cells.trans lastCell)))

/-- The first assembled source keeps the two exact endpoints of its original signed entry. -/
public theorem firstSource_key (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    let edge := (contact.firstSource assembly sheet).project assembly.triangulation.faces
    (vertices.coordinate edge.start, vertices.coordinate edge.finish) =
      signedKey contact.seam.first.1 contact.seam.first.2.val := by
  let cell := (sewing.candidateAt candidateIndex).first.face
  let entry := contact.seam.first.1
  let edge := entry.indexedEdge contact.seam.first.2.val sheet
  let read (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  have points : read (VertexSewing.OrientedEdge.map (identified.cellMap cell) edge) =
      ((refined.mesh cell).vertices.coordinate edge.start, (refined.mesh cell).vertices.coordinate edge.finish) :=
    Prod.ext (identified.cellMap_coordinate cell edge.start).symm
      (identified.cellMap_coordinate cell edge.finish).symm
  exact (congrArg read (contact.firstSource_project assembly sheet)).trans
    (points.trans (entry.indexedEdge_coordinates contact.seam.first.2.val sheet))

end ContactAt

namespace Contacts

/-- Enumerate all saved exterior source contacts in candidate and incoming-sheet order.

Each candidate uses one lookup of its saved contact and enumerates its
original incoming sheets in increasing order. Both source occurrences
are read from that contact, with its original signs and sheet transport.
-/
public def sourceContacts (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) : List (SourceContact assembly.triangulation.faces) :=
  let count := contacts.count
  let sheets := degree.value
  (List.ofFn fun index : Fin count =>
    let contact := contacts.get index
    List.ofFn fun sheet : Fin sheets => contact.sourceContact assembly sheet).flatten

/-- The flattened family retains the original candidate rows and their increasing incoming-sheet order. -/
public theorem sourceContacts_eq (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) :
    contacts.sourceContacts assembly =
      (List.ofFn fun index : Fin contacts.count =>
        List.ofFn ((contacts.get index).sourceContact assembly)).flatten :=
  (rfl)

/-- Each retained candidate contributes one original source contact for each incoming sheet. -/
public theorem sourceContacts_length (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) : (contacts.sourceContacts assembly).length = contacts.count * degree.value :=
  Flatten.length_flatten_ofFn fun index sheet => (contacts.get index).sourceContact assembly sheet

/-- Membership recovers the original saved candidate slot and the incoming sheet of the exact contact. -/
public theorem mem_sourceContacts (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) (edge : SourceContact assembly.triangulation.faces) :
    edge ∈ contacts.sourceContacts assembly ↔
      ∃ (index : Fin contacts.count) (sheet : Fin degree.value),
        (contacts.get index).sourceContact assembly sheet = edge := by
  let row (index : Fin contacts.count) := List.ofFn ((contacts.get index).sourceContact assembly)
  change edge ∈ (List.ofFn row).flatten ↔ _
  constructor
  · intro member
    obtain ⟨block, retainedBlock, inBlock⟩ := Flatten.block_of_member (List.ofFn row) member
    obtain ⟨index, read⟩ := OfFn.Basic.mem_ofFn.mp retainedBlock
    have inRow : edge ∈ row index := read.symm ▸ inBlock
    obtain ⟨sheet, readEdge⟩ := OfFn.Basic.mem_ofFn.mp inRow
    exact ⟨index, sheet, readEdge⟩
  · rintro ⟨index, sheet, read⟩
    have retainedBlock : row index ∈ List.ofFn row := OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
    have inRow : edge ∈ row index := OfFn.Basic.mem_ofFn.mpr ⟨sheet, read⟩
    exact mem_flatten_of_mem retainedBlock inRow

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
