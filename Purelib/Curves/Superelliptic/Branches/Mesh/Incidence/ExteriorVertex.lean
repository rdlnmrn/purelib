module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Native
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.GridVertexStar
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres.Contacts
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # Fixed vertex crossing of an original ordinary exterior seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {leafCoordinates : Refinement.Coordinates refined}
  {retained : Sewing.Coordinates sewing leafCoordinates}

/-- A crossing records both original face positions, their incidences, and one signed walk through the fixed label. -/
private def Crossing (assembly : Incidence meshes) (vertex : Fin vertices.count)
    (first last : Fin faces.regulars.length) : Prop :=
  ∃ firstFace lastFace : Fin assembly.count,
    (assembly.decode firstFace).1 = first ∧ (assembly.decode lastFace).1 = last ∧
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces firstFace) vertex ∧
    CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces lastFace) vertex ∧
    Nonempty {walk : DualWalk assembly.triangulation.faces firstFace lastFace // DualWalk.AtVertex vertex walk}

/-- Reversal keeps both exact exterior contact positions and their original fixed vertex. -/
private theorem Crossing.reverse {assembly : Incidence meshes} {vertex : Fin vertices.count}
    {first last : Fin faces.regulars.length} (walk : Crossing assembly vertex first last) :
    Crossing assembly vertex last first := by
  obtain ⟨firstFace, lastFace, firstCell, lastCell, firstAt, lastAt, ⟨steps⟩⟩ := walk
  exact ⟨lastFace, firstFace, lastCell, firstCell, lastAt, firstAt, ⟨⟨steps.val.reverse, steps.property.reverse⟩⟩⟩

/-- The canonical exterior contact crosses at either endpoint of its original labelled edge. -/
private theorem crossing_at_saved (assembly : Incidence meshes)
    {index : Fin sewing.candidates.length} (contact : Sewing.ContactAt sewing leafCoordinates retained index)
    (vertex : Fin vertices.count) (sheet : Fin degree.value)
    (endpoint : let edge := identified.occurrenceEdge (sewing.candidateAt index).first sheet
      vertex = edge.start ∨ vertex = edge.finish) :
    Crossing assembly vertex (sewing.candidateAt index).first.face (sewing.candidateAt index).last.face := by
  let table := assembly.triangulation.faces
  let first := contact.firstSource assembly sheet
  let last := contact.lastSource assembly sheet
  let edge := first.project table
  let other := last.project table
  have atSource : vertex = edge.start ∨ vertex = edge.finish :=
    Eq.mpr (congrArg (fun edge : OrientedEdge vertices.count => vertex = edge.start ∨ vertex = edge.finish)
      (contact.firstSource_occurrenceEdge assembly sheet)) endpoint
  have firstMember : edge ∈ (table first.source).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨(Mesh.Coordinates.sideCorners contact.firstLocation.2.val false).1,
        (contact.firstSource_native assembly sheet).symm⟩
  have lastMember : other ∈ (table last.source).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨(Mesh.Coordinates.sideCorners contact.lastLocation.2.val false).1,
        (contact.lastSource_native assembly sheet).symm⟩
  have opposite : other = edge.reverse := (contact.sourceContact assembly sheet).opposite
  have reverseMember : edge.reverse ∈ (table last.source).boundary := opposite ▸ lastMember
  have firstCell : (assembly.decode first.source).1 = (sewing.candidateAt index).first.face :=
    Refinement.Coordinates.sourceOfSide_cell leafCoordinates assembly (sewing.candidateAt index).first.face
      contact.firstLocation contact.seam.first.2.val sheet
  have lastCell : (assembly.decode last.source).1 = (sewing.candidateAt index).last.face :=
    Refinement.Coordinates.sourceOfSide_cell leafCoordinates assembly (sewing.candidateAt index).last.face
      contact.lastLocation contact.seam.last.2.val (contact.seam.lastSheet sheet)
  exact ⟨first.source, last.source, firstCell, lastCell,
    CornerWalks.OrientedTriangle.edge_contains firstMember atSource,
    CornerWalks.OrientedTriangle.edge_contains reverseMember atSource.symm,
    ⟨⟨.cons edge firstMember reverseMember (.nil _), ⟨atSource, trivial⟩⟩⟩⟩

/-- Two matched source cells cross their original paid seam at the selected label.

The retained local coordinate is an endpoint of an actual signed fine
subedge. The shared seam lookup keeps both original occurrences and
selects the corresponding stored contact. Complete endpoint fibres
recover the exact sheet in either orientation of its saved pair.
-/
public theorem exterior_vertex_crossing (assembly : Incidence meshes)
    (contacts : Sewing.Contacts sewing leafCoordinates retained)
    (first last : Fin faces.regulars.length) (side : GridSide) (vertex : Fin vertices.count)
    (onSide : (faces.regularAt first).cell.OnSide (vertices.coordinate vertex) side)
    (matching : side.Matches (faces.regularAt first).cell.box (faces.regularAt last).cell.box)
    (member : vertices.coordinate vertex ∈ (refined.mesh first).vertices.coordinates)
    (present : vertex ∈ identified.pointFibre first (vertices.coordinate vertex) member) :
    ∃ firstFace lastFace : Fin assembly.count,
      (assembly.decode firstFace).1 = first ∧ (assembly.decode lastFace).1 = last ∧
      CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces firstFace) vertex ∧
      CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces lastFace) vertex ∧
      Nonempty {walk : DualWalk assembly.triangulation.faces firstFace lastFace // DualWalk.AtVertex vertex walk} := by
  let point := vertices.coordinate vertex
  let firstCell := (faces.regularAt first).cell
  have corners := Sewing.Vertices.coordinate_corner refined first point member
  obtain ⟨edge, selected, endpoint⟩ := Sewing.Vertices.sideEndpoint firstCell chosenDepth point side corners onSide
  let source := Occurrence.atKey exteriors first edge (side.edges_mem_boundary chosenDepth firstCell.box selected)
  have opposite : source.val.key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt last).cell.box :=
    (congrArg Prod.swap source.property.2).symm ▸ side.opposite_mem_boundary chosenDepth matching selected
  let shared := sewing.sharedSeam source.val last opposite
  let contact := contacts.atShared shared
  let index := shared.location.val
  let candidate := sewing.candidateAt index
  let Starting (occurrence : exteriors.Occurrence) :=
    vertex ∈ identified.pointFibre occurrence.face occurrence.key.1
      (occurrence.entry.1.signedFirstMember occurrence.entry.2)
  let Ending (occurrence : exteriors.Occurrence) :=
    vertex ∈ identified.pointFibre occurrence.face occurrence.key.2
      (occurrence.entry.1.signedLastMember occurrence.entry.2)
  have sourceAt : Starting source.val ∨ Ending source.val := by
    rcases endpoint with start | finish
    · have key := (congrArg Prod.fst source.property.2).trans start
      have same := identified.pointFibre_congr source.property.1 key
        (source.val.entry.1.signedFirstMember source.val.entry.2) member
      exact .inl (Eq.mpr (congrArg (fun labels => vertex ∈ labels) same) present)
    · have key := (congrArg Prod.snd source.property.2).trans finish
      have same := identified.pointFibre_congr source.property.1 key
        (source.val.entry.1.signedLastMember source.val.entry.2) member
      exact .inr (Eq.mpr (congrArg (fun labels => vertex ∈ labels) same) present)
  have walk (firstAt : Starting candidate.first ∨ Ending candidate.first) :
      Crossing assembly vertex candidate.first.face candidate.last.face := by
    rcases firstAt with start | finish
    · obtain ⟨sheet, read⟩ := (identified.pointFibre_start_iff candidate.first vertex).mp start
      exact crossing_at_saved assembly contact vertex sheet (.inl read.symm)
    · obtain ⟨sheet, read⟩ := (identified.pointFibre_finish_iff candidate.first vertex).mp finish
      exact crossing_at_saved assembly contact vertex sheet (.inr read.symm)
  have firstCandidate := congrArg Candidate.first shared.location.property
  have lastCandidate := congrArg Candidate.last shared.location.property
  let Endpoint (occurrence : exteriors.Occurrence) := Starting occurrence ∨ Ending occurrence
  rcases shared.pairing.property with ⟨firstRead, lastRead⟩ | ⟨firstRead, lastRead⟩
  · have before := firstCandidate.trans firstRead
    have after := lastCandidate.trans lastRead
    have original := walk (Eq.mpr (congrArg Endpoint before) sourceAt)
    exact Eq.mp (congrArg₂ (Crossing assembly vertex)
      ((congrArg Occurrence.face before).trans source.property.1)
      ((congrArg Occurrence.face after).trans shared.last_face)) original
  · have before := firstCandidate.trans firstRead
    have after := lastCandidate.trans lastRead
    have saved := identified.pointFibre_seam_iff index vertex
    have secondAt : Endpoint candidate.last := Eq.mpr (congrArg Endpoint after) sourceAt
    have firstAt : Endpoint candidate.first :=
      secondAt.elim (fun start => .inr (saved.2.mpr start)) (fun finish => .inl (saved.1.mpr finish))
    exact Eq.mp (congrArg₂ (Crossing assembly vertex)
      ((congrArg Occurrence.face after).trans source.property.1)
      ((congrArg Occurrence.face before).trans shared.last_face)) (walk firstAt).reverse

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
