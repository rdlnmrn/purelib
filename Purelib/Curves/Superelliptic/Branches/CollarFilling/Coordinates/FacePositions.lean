module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Fin
import Purelib.Data.Fin.Family
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.SourceFaces

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Original indexed face positions of the retained cap

Decode the saved occurrence into its original annular or inner index. The
readback laws use the same row counts, source face and stored label map.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount} {blockSize_eq : collar.count = blockSizes block.val}

/-- The original annular row/face or original inner-filling face of a mapped cap occurrence. -/
@[expose] def FacePosition
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) : Type :=
  Sum (Fin.Family.Coordinate collar.count (fun _ => cap.interior + 2)) (Fin (collar.count - 3 + 1))

/-- Decode the saved cap face by its original consecutive annular and inner-filling counts. -/
def decodeFace
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) : FacePosition cap :=
  let count := collar.count
  let interior := cap.interior
  addCases (fun index => Sum.inl (Fin.Family.decode count (fun _ => interior + 2) index))
    Sum.inr (Fin.cast cap.triangles_length index)

/-- The exact mapped cap position reads its original row patch or original raw inner-filling face.

The saved append order and family decoder preserve repeated face
occurrences. Neither branch constructs a row, filling, label vector or
mapped mesh, and no whole indexing-function equality is used.
-/
theorem sourceFace_decode
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) :
    cap.sourceFace index =
      match cap.decodeFace index with
      | .inl position =>
          (cap.subdivisionTail.fillingTail.rows.row position.1).patch.1
            (Fin.cast (cap.subdivisionTail.fillingTail.rows.row position.1).faceCount.symm position.2)
      | .inr face => VertexSewing.OrientedTriangle.map
          (fun vertex => retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))
          (cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces face) := by
  let filled := cap.subdivisionTail.fillingTail
  let closed := filled.closureTail
  let original : Fin
      (Fin.Family.total collar.count (fun _ => cap.interior + 2) + (collar.count - 3 + 1)) :=
    Fin.cast cap.triangles_length index
  let toLeft (selected : Fin (Fin.Family.total collar.count (fun _ => cap.interior + 2))) :
      FacePosition cap :=
    Sum.inl (Fin.Family.decode collar.count (fun _ => cap.interior + 2) selected)
  let toRight (face : Fin (collar.count - 3 + 1)) : FacePosition cap := Sum.inr face
  let read : FacePosition cap → Stokes.OrientedTriangle (refinedVertexCount collar.count cap.interior) :=
    fun position => match position with
      | .inl selected => (filled.rows.row selected.1).patch.1
          (Fin.cast (filled.rows.row selected.1).faceCount.symm selected.2)
      | .inr face => VertexSewing.OrientedTriangle.map
          (fun vertex => retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))
          (filled.inner.2.val.1.val.faces face)
  let decode := addCases toLeft toRight
  change cap.sourceFace index = read (decode original)
  apply (cap.sourceFace_append index).trans
  refine Or.elim (addCases_split original) ?_ ?_
  · intro witness
    refine Exists.elim witness ?_
    intro selected same
    let position := Fin.Family.decode collar.count (fun _ => cap.interior + 2) selected
    have restored := Fin.Family.encode_decode collar.count (fun _ => cap.interior + 2) selected
    have row := (congrArg filled.rows.mesh.faces restored).symm.trans
      (filled.rows.mesh_encoded_face position.1 position.2)
    have selectedRead := congrArg read (addCases_left toLeft toRight selected)
    exact (congrArg
      (Stokes.Triangulation.append
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        filled.rows.mesh closed.inward.val).faces same).trans
      ((Stokes.Triangulation.append_left
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        filled.rows.mesh closed.inward.val selected).trans
          (row.trans (selectedRead.symm.trans
            (congrArg (fun current => read (decode current)) same.symm))))
  · intro witness
    refine Exists.elim witness ?_
    intro selected same
    have inner := (congrArg
      (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count cap.interior)
        (collar.count - 3 + 1) => mesh.faces selected) closed.inward.property).trans
      (InnerFilling.inRefinement_faces polygon collar filled.inner.2 cap.interior selected)
    have selectedRead := congrArg read (addCases_right toLeft toRight selected)
    exact (congrArg
      (Stokes.Triangulation.append
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        filled.rows.mesh closed.inward.val).faces same).trans
      ((Stokes.Triangulation.append_right
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        filled.rows.mesh closed.inward.val selected).trans
          (inner.trans (selectedRead.symm.trans
            (congrArg (fun current => read (decode current)) same.symm))))

/-- The actual cap decoder recovers that same annular row and local face without changing occurrence identity. -/
theorem decodeFace_annularIndex
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin collar.count) (face : Fin (cap.interior + 2)) :
    cap.decodeFace (cap.annularIndex index face) = Sum.inl ⟨index, face⟩ := by
  let encoded := Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, face⟩
  have restored : Fin.cast cap.triangles_length (cap.annularIndex index face) =
      Fin.castAdd (collar.count - 3 + 1) encoded := Fin.ext rfl
  exact (congrArg (addCases (fun value => Sum.inl
      (Fin.Family.decode collar.count (fun _ => cap.interior + 2) value)) Sum.inr) restored).trans
    ((addCases_left _ _ encoded).trans
      (congrArg Sum.inl (Fin.Family.decode_encode collar.count (fun _ => cap.interior + 2) ⟨index, face⟩)))

/-- An annular decoding identifies the original saved append position.

Read the annular prefix of the saved mesh with the original counts.
Encoding the retained row and local face recovers the identical occurrence.
-/
theorem annularIndex_of_decode
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin cap.triangles.length) (row : Fin collar.count) (localFace : Fin (cap.interior + 2))
    (reading : cap.decodeFace face = Sum.inl ⟨row, localFace⟩) :
    face = cap.annularIndex row localFace := by
  let sizes : Nat → Nat := fun _ => cap.interior + 2
  let casted := Fin.cast cap.triangles_length face
  let readAnnular (position : Fin (Fin.Family.total collar.count sizes)) : FacePosition cap :=
    Sum.inl (Fin.Family.decode collar.count sizes position)
  let readInner (position : Fin (collar.count - 3 + 1)) : FacePosition cap := Sum.inr position
  have read : addCases readAnnular readInner casted = Sum.inl ⟨row, localFace⟩ := reading
  have split := addCases_split (leftSize := Fin.Family.total collar.count sizes)
    (rightSize := collar.count - 3 + 1) casted
  rcases split with ⟨annular, original⟩ | ⟨inner, original⟩
  · have readPrefix := (congrArg (addCases readAnnular readInner) original).trans
      (addCases_left readAnnular readInner annular)
    have decoded : Fin.Family.decode collar.count sizes annular = ⟨row, localFace⟩ :=
      Sum.inl.inj (readPrefix.symm.trans read)
    have encoded := (Fin.Family.encode_decode collar.count sizes annular).symm.trans
      (congrArg (Fin.Family.encode collar.count sizes) decoded)
    have originalValue := congrArg Fin.val original
    have encodedValue := congrArg Fin.val encoded
    exact Fin.ext (originalValue.trans encodedValue)
  · have readSuffix := (congrArg (addCases readAnnular readInner) original).trans
      (addCases_right readAnnular readInner inner)
    have impossible : (Sum.inl ⟨row, localFace⟩ : FacePosition cap) = Sum.inr inner :=
      read.symm.trans readSuffix
    cases impossible

/-- The saved mapped annular occurrence reads the same actual original row face through the saved global labels. -/
theorem indexed_annular_face
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin collar.count) (face : Fin (cap.interior + 2)) :
    cap.indexed.faces (cap.annularIndex index face) = VertexSewing.OrientedTriangle.map cap.labels
      (cap.subdivisionTail.fillingTail.rows.mesh.faces
        (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, face⟩)) := by
  let outer := cap.subdivisionTail
  let rows := outer.fillingTail.rows
  let inward := outer.fillingTail.closureTail.inward.val
  let encoded := Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, face⟩
  let appended := Stokes.Triangulation.append
    (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1) rows.mesh inward
  have restored : Fin.cast cap.triangles_length (cap.annularIndex index face) =
      Fin.castAdd (collar.count - 3 + 1) encoded := Fin.ext rfl
  have original := (cap.sourceFace_append (cap.annularIndex index face)).trans
    ((congrArg appended.faces restored).trans
      (Stokes.Triangulation.append_left
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        rows.mesh inward encoded))
  exact (cap.indexed_face (cap.annularIndex index face)).trans
    (congrArg (VertexSewing.OrientedTriangle.map cap.labels) original)

set_option cleanup.letToHave false in
/-- Decoding the original inner append recovers its unchanged bounded filling face. -/
theorem decodeFace_innerAppend
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (collar.count - 3 + 1)) :
    let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
    let appended := Fin.cast cap.triangles_length.symm (Fin.natAdd annularCount face)
    cap.decodeFace appended = Sum.inr face := by
  intro annularCount appended
  let readAnnular (position : Fin annularCount) : FacePosition cap :=
    Sum.inl (Fin.Family.decode collar.count (fun _ => cap.interior + 2) position)
  let readInner (position : Fin (collar.count - 3 + 1)) : FacePosition cap := Sum.inr position
  have restored : Fin.cast cap.triangles_length appended = Fin.natAdd annularCount face := Fin.ext rfl
  exact (congrArg (addCases readAnnular readInner) restored).trans
    (addCases_right readAnnular readInner face)

set_option cleanup.letToHave false in
/-- Reading an inner filling face identifies the original bounded append position.

The right-hand decoder retains the same inner index. The left-hand
decoder cannot return that filling occurrence.
-/
theorem innerAppend_of_decode
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) (face : Fin (collar.count - 3 + 1))
    (reading : cap.decodeFace index = Sum.inr face) :
    let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
    index = Fin.cast cap.triangles_length.symm (Fin.natAdd annularCount face) := by
  intro annularCount
  let casted := Fin.cast cap.triangles_length index
  let readAnnular (position : Fin annularCount) : FacePosition cap :=
    Sum.inl (Fin.Family.decode collar.count (fun _ => cap.interior + 2) position)
  let readInner (position : Fin (collar.count - 3 + 1)) : FacePosition cap := Sum.inr position
  have read : addCases readAnnular readInner casted = Sum.inr face := reading
  rcases addCases_split (leftSize := annularCount) (rightSize := collar.count - 3 + 1) casted with
    ⟨annular, original⟩ | ⟨inner, original⟩
  · have readPrefix := (congrArg (addCases readAnnular readInner) original).trans
      (addCases_left readAnnular readInner annular)
    have impossible : (Sum.inr face : FacePosition cap) = readAnnular annular := read.symm.trans readPrefix
    cases impossible
  · have readSuffix := (congrArg (addCases readAnnular readInner) original).trans
      (addCases_right readAnnular readInner inner)
    have retained : inner = face := Sum.inr.inj (readSuffix.symm.trans read)
    have placed : casted = Fin.natAdd annularCount face :=
      original.trans (congrArg (Fin.natAdd annularCount) retained)
    have scalar := congrArg Fin.val placed
    exact Fin.ext scalar

/-- The original appended inner face decodes to that same retained filling occurrence. -/
theorem decodeFace_innerFaceIndex
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (collar.count - 3 + 1)) :
    cap.decodeFace (cap.innerFaceIndex face) = Sum.inr face :=
  (congrArg cap.decodeFace (cap.innerFaceIndex_eq face)).trans (cap.decodeFace_innerAppend face)

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
