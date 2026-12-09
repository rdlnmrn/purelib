module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Sheet fibres of the retained common vertex bank

At an original cell coordinate, enumerate all sheet labels in that cell's
actual common vertex image. The cell's retained index and coordinate
readbacks certify completeness and distinguish all original sheets.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- Enumerate the common image of every original sheet over one retained cell coordinate. -/
def pointFibre (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates) :
    List (Fin vertices.count) :=
  List.ofFn (identified.pointMap face point member)

/-- The retained original cell coordinate has one distinct common label for each original sheet. -/
theorem pointMap_injective (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates) :
    Function.Injective (identified.pointMap face point member) := by
  intro first last same
  let cellVertices := (refined.mesh face).vertices
  have localSame := identified.cell_injective face same
  exact (cellVertices.sheet_index point member first).symm.trans
    ((congrArg cellVertices.sheet localSame).trans (cellVertices.sheet_index point member last))

/-- Every original sheet is represented once in its cell coordinate's common fibre. -/
theorem pointFibre_nodup (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates) :
    (identified.pointFibre face point member).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (identified.pointMap_injective face point member)

/-- The full retained common fibre over an original cell coordinate has the original degree many labels. -/
theorem pointFibre_length (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates) :
    (identified.pointFibre face point member).length = degree.value :=
  OfFn.Basic.length_ofFn

/-- Membership in the retained fibre identifies an actual original sheet with that common label. -/
theorem mem_pointFibre_iff (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates)
    (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre face point member ↔
      ∃ sheet : Fin degree.value, identified.pointMap face point member sheet = vertex :=
  OfFn.Basic.mem_ofFn

/-- Changing equal coordinate or original cell readings preserves the exact ordered common fibre. -/
theorem pointFibre_congr (identified : sewing.Vertices vertices) {firstFace lastFace : Fin faces.regulars.length}
    (sameFace : firstFace = lastFace) {first last : Gaussian.Basic.Canonical} (samePoint : first = last)
    (firstMember : first ∈ (refined.mesh firstFace).vertices.coordinates)
    (lastMember : last ∈ (refined.mesh lastFace).vertices.coordinates) :
    identified.pointFibre firstFace first firstMember = identified.pointFibre lastFace last lastMember :=
  OfFn.Basic.ofFn_congr (identified.pointMap_congr sameFace samePoint firstMember lastMember)

/-- The common fibre is exactly the part of the original cell's image with the displayed coordinate.

Every witnessed original local vertex has its same bounded base-coordinate
position and its original sheet readback. Coordinate uniqueness identifies
its position in the retained cell bank.
-/
theorem mem_pointFibre_iff_cellMap (identified : sewing.Vertices vertices) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (refined.mesh face).vertices.coordinates)
    (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre face point member ↔
      vertices.coordinate vertex = point ∧
        ∃ index : Fin (refined.mesh face).vertices.count, identified.cellMap face index = vertex := by
  let original := (refined.mesh face).vertices
  refine (identified.mem_pointFibre_iff face point member vertex).trans ⟨?_, ?_⟩
  · rintro ⟨sheet, same⟩
    let index := original.index point member sheet
    have coordinate := (identified.cellMap_coordinate face index).symm.trans
      (original.coordinate_index point member sheet)
    exact ⟨(congrArg vertices.coordinate same).symm.trans coordinate, ⟨index, same⟩⟩
  · rintro ⟨coordinate, index, same⟩
    let sheet := original.sheet index
    let read := original.index point member sheet
    have localCoordinate := (identified.cellMap_coordinate face index).trans
      ((congrArg vertices.coordinate same).trans coordinate)
    have coordinates : original.coordinate read = original.coordinate index :=
      (original.coordinate_index point member sheet).trans localCoordinate.symm
    have first : Code.first degree.positive read = Code.first degree.positive index :=
      Fin.ext (Nodup.getElem_index_injective original.coordinates_nodup _ _ coordinates)
    have second : Code.second degree.positive read = Code.second degree.positive index :=
      original.sheet_index point member sheet
    have restored := (Code.encode_decode degree.positive read).symm.trans
      ((congrArg₂ Code.encode first second).trans (Code.encode_decode degree.positive index))
    exact ⟨sheet, (congrArg (identified.cellMap face) restored).trans same⟩

/-- Two original corners at the same base coordinate have identical complete common fibres.

Both directions reuse the original grid-sheet corner comparison and the
certified literal corner identifications in the stored common vertex map.
-/
theorem pointFibre_corner_iff (identified : sewing.Vertices vertices) (first last : refined.Corner)
    (same : first.point = last.point) (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre first.face first.point first.member ↔
      vertex ∈ identified.pointFibre last.face last.point last.member := by
  constructor
  · intro member
    obtain ⟨sheet, read⟩ := (identified.mem_pointFibre_iff _ _ _ vertex).mp member
    exact (identified.mem_pointFibre_iff _ _ _ vertex).mpr
      ⟨(first.transport last same).forward sheet, (identified.corner_transport first last same sheet).symm.trans read⟩
  · intro member
    obtain ⟨sheet, read⟩ := (identified.mem_pointFibre_iff _ _ _ vertex).mp member
    exact (identified.mem_pointFibre_iff _ _ _ vertex).mpr
      ⟨(last.transport first same.symm).forward sheet,
        (identified.corner_transport last first same.symm sheet).symm.trans read⟩

/-- A signed occurrence's initial labels exhaust the whole common fibre over its original source coordinate. -/
theorem pointFibre_start_iff (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence)
    (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre occurrence.face occurrence.key.1
        (occurrence.entry.1.signedFirstMember occurrence.entry.2) ↔
      ∃ sheet : Fin degree.value, (identified.occurrenceEdge occurrence sheet).start = vertex := by
  let entry := occurrence.entry.1
  let reversed := occurrence.entry.2
  have endpoint (sheet : Fin degree.value) :
      (identified.occurrenceEdge occurrence sheet).start =
        identified.pointMap occurrence.face occurrence.key.1 (entry.signedFirstMember reversed) sheet :=
    congrArg (identified.cellMap occurrence.face) (entry.indexedEdge_endpoints reversed sheet).1
  refine (identified.mem_pointFibre_iff _ _ _ vertex).trans ⟨?_, ?_⟩
  · rintro ⟨sheet, same⟩
    exact ⟨sheet, (endpoint sheet).trans same⟩
  · rintro ⟨sheet, same⟩
    exact ⟨sheet, (endpoint sheet).symm.trans same⟩

/-- A signed occurrence's terminal labels exhaust the whole common fibre over its original target coordinate.

The retained signed matching supplies the preimage of each original target
sheet, including when the original occurrence traverses its entry in reverse.
-/
theorem pointFibre_finish_iff (identified : sewing.Vertices vertices) (occurrence : exteriors.Occurrence)
    (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre occurrence.face occurrence.key.2
        (occurrence.entry.1.signedLastMember occurrence.entry.2) ↔
      ∃ sheet : Fin degree.value, (identified.occurrenceEdge occurrence sheet).finish = vertex := by
  let entry := occurrence.entry.1
  let reversed := occurrence.entry.2
  let transport := EdgeBank.signedMatching entry reversed
  let label := identified.pointMap occurrence.face occurrence.key.2 (entry.signedLastMember reversed)
  have endpoint (sheet : Fin degree.value) :
      (identified.occurrenceEdge occurrence sheet).finish = label (transport.forward sheet) :=
    congrArg (identified.cellMap occurrence.face) (entry.indexedEdge_endpoints reversed sheet).2
  refine (identified.mem_pointFibre_iff _ _ _ vertex).trans ⟨?_, ?_⟩
  · rintro ⟨target, same⟩
    let source := transport.backward target
    exact ⟨source, (endpoint source).trans ((congrArg label (transport.forward_backward target)).trans same)⟩
  · rintro ⟨source, same⟩
    exact ⟨transport.forward source, (endpoint source).symm.trans same⟩

/-- The mapped seam edges use both original cached occurrences at their selected original sheet labels. -/
private theorem occurrenceEdge_opposite (identified : sewing.Vertices vertices)
    (index : Fin sewing.candidates.length) (sheet : Fin degree.value) :
    let candidate := sewing.candidateAt index
    identified.occurrenceEdge candidate.last ((sewing.get index).lastSheet sheet) =
      (identified.occurrenceEdge candidate.first sheet).reverse := by
  let candidate := sewing.candidateAt index
  let seam := sewing.get index
  let firstRead := fun (entry : EdgeBank.Entry (refined.mesh candidate.first.face).vertices × Bool) =>
    VertexSewing.OrientedEdge.map (identified.cellMap candidate.first.face) (entry.1.indexedEdge entry.2 sheet)
  let lastRead := fun (entry : EdgeBank.Entry (refined.mesh candidate.last.face).vertices × Bool) =>
    VertexSewing.OrientedEdge.map (identified.cellMap candidate.last.face)
      (entry.1.indexedEdge entry.2 (seam.lastSheet sheet))
  have first := congrArg firstRead (sewing.get_retainsEntries index).1
  have last := congrArg lastRead (sewing.get_retainsEntries index).2
  exact last.symm.trans ((identified.indexed_opposite index sheet).trans (congrArg Stokes.OrientedEdge.reverse first))

/-- A complete sheet transport gives the same endpoint image on either side. -/
private theorem endpoint_image_iff {count : Nat} (transport : Fin degree.value → Fin degree.value)
    (covers : ∀ target, ∃ source, transport source = target) (first last : Fin degree.value → Fin count)
    (same : ∀ sheet, last (transport sheet) = first sheet) (vertex : Fin count) :
    (∃ sheet, first sheet = vertex) ↔ ∃ sheet, last sheet = vertex := by
  constructor
  · rintro ⟨source, read⟩
    exact ⟨transport source, (same source).trans read⟩
  · rintro ⟨target, read⟩
    obtain ⟨source, restored⟩ := covers target
    exact ⟨source, (same source).symm.trans ((congrArg last restored).trans read)⟩

/-- Each retained signed seam identifies both whole original endpoint fibres.

The first source agrees with the opposite target, and the first target
agrees with the opposite source. Their complete image equalities use the
actual stored second-sheet selection and the literal common-bank seam.
-/
theorem pointFibre_seam_iff (identified : sewing.Vertices vertices)
    (index : Fin sewing.candidates.length) (vertex : Fin vertices.count) :
    let first := (sewing.candidateAt index).first
    let last := (sewing.candidateAt index).last
    (vertex ∈ identified.pointFibre first.face first.key.1 (first.entry.1.signedFirstMember first.entry.2) ↔
      vertex ∈ identified.pointFibre last.face last.key.2 (last.entry.1.signedLastMember last.entry.2)) ∧
    (vertex ∈ identified.pointFibre first.face first.key.2 (first.entry.1.signedLastMember first.entry.2) ↔
      vertex ∈ identified.pointFibre last.face last.key.1 (last.entry.1.signedFirstMember last.entry.2)) := by
  let first := (sewing.candidateAt index).first
  let last := (sewing.candidateAt index).last
  let seam := sewing.get index
  have source := endpoint_image_iff seam.lastSheet seam.lastSheet_surjective
    (fun sheet => (identified.occurrenceEdge first sheet).start)
    (fun sheet => (identified.occurrenceEdge last sheet).finish)
    (fun sheet => congrArg Stokes.OrientedEdge.finish (identified.occurrenceEdge_opposite index sheet)) vertex
  have target := endpoint_image_iff seam.lastSheet seam.lastSheet_surjective
    (fun sheet => (identified.occurrenceEdge first sheet).finish)
    (fun sheet => (identified.occurrenceEdge last sheet).start)
    (fun sheet => congrArg Stokes.OrientedEdge.start (identified.occurrenceEdge_opposite index sheet)) vertex
  exact ⟨(identified.pointFibre_start_iff first vertex).trans
      (source.trans (identified.pointFibre_finish_iff last vertex).symm),
    (identified.pointFibre_finish_iff first vertex).trans
      (target.trans (identified.pointFibre_start_iff last vertex).symm)⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
