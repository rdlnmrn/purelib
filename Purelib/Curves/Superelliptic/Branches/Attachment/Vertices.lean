module

import Purelib.Curves.Superelliptic.Branches.Attachment.Vertices.Shared
public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Rows
import Purelib.Curves.Superelliptic.Branches.Caps.Vertices
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Topology.Mesh.CornerWalks.Blocks
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction

/-! # Connected original vertex stars in the branch-capped ordinary mesh -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin (addCases_split)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh
open CornerWalks
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Read the exact common face table of the retained branch-cap assembly. -/
private abbrev Faces (attached : AttachmentPreparation fineRealized caps) :=
  attached.family.attachment.indexed.triangulation.faces

/-- Embed an actual ordinary triangle by its unchanged source position. -/
private abbrev ordinaryIndex (attached : AttachmentPreparation fineRealized caps)
    (face : Fin attached.assembly.count) :=
  FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count attached.family face

/-- Read the same ordinary triangle using only the retained initial vertex inclusion. -/
private theorem ordinary_face_read (attached : AttachmentPreparation fineRealized caps)
    (face : Fin attached.assembly.count) :
    Faces attached (ordinaryIndex attached face) =
      VertexSewing.OrientedTriangle.map (Fin.castAdd caps.counts.total) (attached.assembly.triangulation.faces face) :=
  (attached.family.attachment.indexed.triangulation_faces (ordinaryIndex attached face)).trans
    (FamilyPreparation.source_face attached.assembly.count caps.counts.count attached.family
      (rowIndexed fineRealized caps) face)

/-- Every actual bounded face is read in its native ordinary prefix or original cap row. -/
private theorem face_cases (attached : AttachmentPreparation fineRealized caps)
    (index : Fin attached.family.attachment.triangles.length) :
    (∃ host, ordinaryIndex attached host = index) ∨
      ∃ (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length),
        rowFaceIndex attached row face = index := by
  let family := attached.family
  let encode := Sum.elim (ordinaryIndex attached)
    (fun position : Purelib.Data.Fin.Family.Coordinate caps.counts.count family.sizes =>
      FamilyPreparation.capIndex attached.assembly.count caps.counts.count family position.1 position.2)
  have decoded : encode (FamilyPreparation.decode attached.assembly.count caps.counts.count family index) = index :=
    family.index_of_decode index
  cases read : FamilyPreparation.decode attached.assembly.count caps.counts.count family index with
  | inl host => exact .inl ⟨host, (congrArg encode read).symm.trans decoded⟩
  | inr position =>
      let face := Fin.cast (family.size_eq position.1) position.2
      have restore : Fin.cast (family.size_eq position.1).symm face = position.2 := Fin.ext rfl
      exact .inr ⟨position.1, face, (congrArg
        (FamilyPreparation.capIndex attached.assembly.count caps.counts.count family position.1) restore).trans
        ((congrArg encode read).symm.trans decoded)⟩

/-- A walk of signed original faces keeps its displayed vertex at every step. -/
private abbrev Walk (attached : AttachmentPreparation fineRealized caps)
    (vertex : Fin (fineRealized.vertices.count + caps.counts.total))
    (first last : Fin attached.family.attachment.triangles.length) :=
  {path : DualWalk (Faces attached) first last // DualWalk.AtVertex vertex path}

/-- An incident old-label face joins its original ordinary star through the same vertex. -/
private theorem ordinary_host (attached : AttachmentPreparation fineRealized caps)
    (vertex : Fin fineRealized.vertices.count) (index : Fin attached.family.attachment.triangles.length)
    (incident : CornerWalks.OrientedTriangle.ContainsVertex (Faces attached index)
      (Fin.castAdd caps.counts.total vertex)) :
    ∃ host, CornerWalks.OrientedTriangle.ContainsVertex (attached.assembly.triangulation.faces host) vertex ∧
      Nonempty (Walk attached (Fin.castAdd caps.counts.total vertex) (ordinaryIndex attached host) index) := by
  rcases face_cases attached index with ⟨host, rfl⟩ | ⟨row, face, rfl⟩
  · have mapped := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.castAdd caps.counts.total vertex))
      (ordinary_face_read attached host)) incident
    let native := CornerWalks.OrientedTriangle.ContainsVertex.preimage (Fin.castAdd caps.counts.total)
      (attached.assembly.triangulation.faces host) (Fin.castAdd caps.counts.total vertex) mapped
    have same : native.1 = vertex :=
      Fin.ext (congrArg (fun label : Fin (fineRealized.vertices.count + caps.counts.total) => label.val) native.2.val)
    exact ⟨host, same ▸ native.2.property, ⟨⟨.nil _, trivial⟩⟩⟩
  · have native := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.castAdd caps.counts.total vertex))
      (row_face_read attached row face)) incident
    exact shared_vertex_path attached row face vertex native

/-- Every face at an appended label belongs to the actual cap family with its original native face index. -/
private theorem appended_face (attached : AttachmentPreparation fineRealized caps)
    (entry : Fin caps.counts.total) (index : Fin attached.family.attachment.triangles.length)
    (incident : CornerWalks.OrientedTriangle.ContainsVertex (Faces attached index)
      (Fin.natAdd fineRealized.vertices.count entry)) :
    ∃ (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length),
      rowFaceIndex attached row face = index ∧ CornerWalks.OrientedTriangle.ContainsVertex
        ((rowIndexed fineRealized caps row).triangulation.faces face)
        (Fin.natAdd fineRealized.vertices.count entry) := by
  rcases face_cases attached index with ⟨host, read⟩ | ⟨row, face, read⟩
  · have mapped := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.natAdd fineRealized.vertices.count entry))
      ((congrArg (Faces attached) read.symm).trans (ordinary_face_read attached host))) incident
    let native := CornerWalks.OrientedTriangle.ContainsVertex.preimage (Fin.castAdd caps.counts.total)
      (attached.assembly.triangulation.faces host) (Fin.natAdd fineRealized.vertices.count entry) mapped
    have equal : native.1.val = fineRealized.vertices.count + entry.val :=
      congrArg Fin.val native.2.val
    exact (Nat.not_le_of_gt native.1.isLt ((Nat.le_add_right _ _).trans_eq equal.symm)).elim
  · exact ⟨row, face, read, Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.natAdd fineRealized.vertices.count entry))
      ((congrArg (Faces attached) read.symm).trans (row_face_read attached row face))) incident⟩

/-- The complete retained branch-capped mesh extends the original ordinary vertex stars.

An old vertex visits the ordinary source through its exact inward hole
side whenever needed. Appended labels belong to a single original cap.
Both cases retain all signed seams of their same native corner walks.
-/
public theorem attached_vertex_connection (attached : AttachmentPreparation fineRealized caps)
    (ordinary : Nonempty (CornerWalks.VertexConnection attached.assembly.triangulation.faces)) :
    Nonempty (CornerWalks.VertexConnection attached.family.attachment.indexed.triangulation.faces) := by
  obtain ⟨sourcePaths⟩ := ordinary
  apply CornerWalks.connection_exists
  intro vertex first last firstAt lastAt
  rcases addCases_split vertex with ⟨native, rfl⟩ | ⟨entry, rfl⟩
  · obtain ⟨firstHost, firstPresent, ⟨before⟩⟩ := ordinary_host attached native first firstAt
    obtain ⟨lastHost, lastPresent, ⟨after⟩⟩ := ordinary_host attached native last lastAt
    let walk := sourcePaths native firstHost lastHost firstPresent lastPresent
    let mapped := walk.val.map (Faces attached) (Fin.castAdd caps.counts.total)
      (ordinaryIndex attached) (ordinary_face_read attached)
    have fixed := walk.property.map (Faces attached) (Fin.castAdd caps.counts.total)
      (ordinaryIndex attached) (ordinary_face_read attached)
    exact ⟨⟨before.val.reverse.append (mapped.append after.val),
      before.property.reverse.append (fixed.append after.property)⟩⟩
  · obtain ⟨firstRow, firstFace, rfl, firstIncident⟩ := appended_face attached entry first firstAt
    obtain ⟨lastRow, lastFace, rfl, lastIncident⟩ := appended_face attached entry last lastAt
    let label := Fin.natAdd fineRealized.vertices.count entry
    have sameRow : firstRow = lastRow := by
      by_cases same : firstRow = lastRow
      · exact same
      · obtain ⟨firstSide, firstStart⟩ := start_of_contains _ label firstIncident
        obtain ⟨lastSide, lastStart⟩ := start_of_contains _ label lastIncident
        exact (row_starts_ne (caps := caps) firstRow lastRow same firstFace lastFace firstSide lastSide
          (firstStart.trans lastStart.symm)).elim
    cases sameRow
    let cap := rowIndexed fineRealized caps firstRow
    obtain ⟨paths⟩ := caps.vertex_connection (Fin.cast caps.counts.count_eq firstRow)
    let walk := paths label firstFace lastFace firstIncident lastIncident
    have reads (index : Fin (rowTriangles fineRealized caps firstRow).length) :
        Faces attached (rowFaceIndex attached firstRow index) =
          VertexSewing.OrientedTriangle.map id (cap.triangulation.faces index) :=
      (row_face_read attached firstRow index).trans (by rfl)
    exact ⟨⟨walk.val.map (Faces attached) id (rowFaceIndex attached firstRow) reads,
      walk.property.map (Faces attached) id (rowFaceIndex attached firstRow) reads⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
