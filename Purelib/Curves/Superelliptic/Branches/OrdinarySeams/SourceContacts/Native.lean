module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.RootIsolation.Power.Mesh.Exterior.Locations

/-! # Native face sides of the original ordinary exterior contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {candidateIndex : Fin sewing.candidates.length}

/-- An actual retained exterior entry follows its original native leaf orientation. -/
public theorem occurrence_forward (leafCoordinates : Refinement.Coordinates refined)
    (occurrence : exteriors.Occurrence) : occurrence.entry.2 = false :=
  (congrArg Prod.snd occurrence.2.2.property).trans
    ((exteriors.get occurrence.face).entryAt_forward (refined.mesh occurrence.face)
      (refined.moves occurrence.face) (leafCoordinates.get occurrence.face).count
      (leafCoordinates.get occurrence.face).count_eq occurrence.position)

/-- The original first exterior seam entry is forward in its own leaf. -/
public theorem firstSource_forward (contact : ContactAt sewing leafCoordinates retained candidateIndex) :
    contact.seam.first.2.val = false :=
  (congrArg (fun seam => seam.first.2.val) contact.seam_eq).trans
    ((congrArg Prod.snd (sewing.get_retainsEntries candidateIndex).1).trans
      (occurrence_forward leafCoordinates (sewing.candidateAt candidateIndex).first))

/-- The original second exterior seam entry is forward in its own leaf. -/
public theorem lastSource_forward (contact : ContactAt sewing leafCoordinates retained candidateIndex) :
    contact.seam.last.2.val = false :=
  (congrArg (fun seam => seam.last.2.val) contact.seam_eq).trans
    ((congrArg Prod.snd (sewing.get_retainsEntries candidateIndex).2).trans
      (occurrence_forward leafCoordinates (sewing.candidateAt candidateIndex).last))

/-- The first source projects to its own original positive assembled triangle side. -/
public theorem firstSource_native (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    let source := contact.firstSource assembly sheet
    source.project assembly.triangulation.faces = (assembly.triangulation.faces source.source).edge
      (Mesh.Coordinates.sideCorners contact.firstLocation.2.val false).1 :=
  Refinement.Coordinates.sourceOfSide_native leafCoordinates assembly
    (sewing.candidateAt candidateIndex).first.face contact.firstLocation
    contact.seam.first.2.val sheet contact.firstSource_forward

/-- The second source projects to its own original positive side at the seam's transported sheet. -/
public theorem lastSource_native (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    let source := contact.lastSource assembly sheet
    source.project assembly.triangulation.faces = (assembly.triangulation.faces source.source).edge
      (Mesh.Coordinates.sideCorners contact.lastLocation.2.val false).1 :=
  Refinement.Coordinates.sourceOfSide_native leafCoordinates assembly
    (sewing.candidateAt candidateIndex).last.face contact.lastLocation
    contact.seam.last.2.val (contact.seam.lastSheet sheet) contact.lastSource_forward

/-- The first paid source reads exactly its retained exterior occurrence at the same incoming sheet. -/
public theorem firstSource_occurrenceEdge (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    (contact.firstSource assembly sheet).project assembly.triangulation.faces =
      identified.occurrenceEdge (sewing.candidateAt candidateIndex).first sheet := by
  let candidate := sewing.candidateAt candidateIndex
  let entry (seam : candidate.Seam) := (seam.first.1, seam.first.2.val)
  have saved := (congrArg entry contact.seam_eq).trans (sewing.get_retainsEntries candidateIndex).1
  let read (selected : Mesh.EdgeBank.Entry (refined.mesh candidate.first.face).vertices × Bool) :=
    VertexSewing.OrientedEdge.map (identified.cellMap candidate.first.face)
      (selected.1.indexedEdge selected.2 sheet)
  exact (contact.firstSource_project assembly sheet).trans (congrArg read saved)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
