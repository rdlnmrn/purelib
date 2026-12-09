module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Refinement
import Purelib.Data.Fin.Family
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained rows and their original indexed triangulation

The supplied row value keeps its original parents and local indices.
Node counts, complete vertex payloads and unequal side words are cached
in that order. The original strip construction then supplies the common
mesh, ordered outer boundary and exact global face-family association.
-/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows

open Purelib.Data
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Cut.JumpPaths

universe u v

variable {Row : Type u} {Payload : Type v} {count : Nat}

/-- The actual node counts of the same supplied row value. -/
@[expose] def Sizes (rows : Row) (length : Row → Fin count → Nat) : Type :=
  {values : Data.Vector Nat count // ∀ row, values row = length rows row}

/-- Materialize the scalar node counts before any vertex or side callback. -/
def prepareSizes (rows : Row) (length : Row → Fin count → Nat) : Sizes rows length :=
  let make := fun row => length rows row
  ⟨Data.Vector.Basic.vectorOfFn make, fun row => Data.Vector.Basic.vectorOfFn_apply make row⟩

variable {rows : Row} {length : Row → Fin count → Nat}

/-- Read the retained finite-family size, with the original zero fallback outside the row range. -/
@[expose] def sizeAt (sizes : Sizes rows length) (position : Nat) : Nat :=
  if bounded : position < count then sizes.val ⟨position, bounded⟩ else 0

/-- A bounded row has its same actual original node count. -/
theorem sizeAt_read (sizes : Sizes rows length) (row : Fin count) :
    sizeAt sizes row.val = length rows row := by
  dsimp only [sizeAt]
  exact (dite_eq_left row.isLt).trans (sizes.property row)

/-- Encode the original row and bounded local occurrence in the consecutive global vertex family. -/
def label (sizes : Sizes rows length) (row : Fin count) (position : Fin (length rows row)) :
    Fin (Fin.Family.total count (sizeAt sizes)) :=
  Fin.Family.encode count (sizeAt sizes) ⟨row, Fin.cast (sizeAt_read sizes row).symm position⟩

/-- A global row label decodes to its original row and local occurrence. -/
theorem decode_label (sizes : Sizes rows length) (row : Fin count) (position : Fin (length rows row)) :
    Fin.Family.decode count (sizeAt sizes) (label sizes row position) =
      ⟨row, Fin.cast (sizeAt_read sizes row).symm position⟩ :=
  Fin.Family.decode_encode count (sizeAt sizes) _

/-- Labeling an actual decoded vertex recovers the same retained global index.

Only the original local-index cast is cancelled. The family and local
occurrence remain the ones returned by the original decoder, so the
complete saved payload can be read at every global vertex.
-/
theorem label_decode (sizes : Sizes rows length)
    (index : Fin (Fin.Family.total count (sizeAt sizes))) :
    let original := Fin.Family.decode count (sizeAt sizes) index
    label sizes original.1 (Fin.cast (sizeAt_read sizes original.1) original.2) = index := by
  have coordinateRead (original : Fin.Family.Coordinate count (sizeAt sizes)) :
      label sizes original.1 (Fin.cast (sizeAt_read sizes original.1) original.2) =
        Fin.Family.encode count (sizeAt sizes) original := by
    rcases original with ⟨row, position⟩
    have restore : Fin.cast (sizeAt_read sizes row).symm (Fin.cast (sizeAt_read sizes row) position) =
        position := Fin.ext rfl
    exact congrArg (fun actual => Fin.Family.encode count (sizeAt sizes) ⟨row, actual⟩) restore
  exact (coordinateRead (Fin.Family.decode count (sizeAt sizes) index)).trans
    (Fin.Family.encode_decode count (sizeAt sizes) index)

/-- Read the complete supplied payload at the original decoded row and node occurrence. -/
def entry (sizes : Sizes rows length)
    (read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload)
    (index : Fin (Fin.Family.total count (sizeAt sizes))) : Payload :=
  let original := Fin.Family.decode count (sizeAt sizes) index
  read rows original.1 (Fin.cast (sizeAt_read sizes original.1) original.2)

/-- Encoding a row occurrence retains its exact full supplied payload. -/
theorem entry_label (sizes : Sizes rows length)
    (read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload)
    (row : Fin count) (position : Fin (length rows row)) :
    entry sizes read (label sizes row position) = read rows row position := by
  let value : Fin.Family.Coordinate count (sizeAt sizes) → Payload := fun original =>
    read rows original.1 (Fin.cast (sizeAt_read sizes original.1) original.2)
  have decoded := Fin.Family.decode_encode count (sizeAt sizes)
    ⟨row, Fin.cast (sizeAt_read sizes row).symm position⟩
  have actual : entry sizes read (label sizes row position) =
      value ⟨row, Fin.cast (sizeAt_read sizes row).symm position⟩ := congrArg value decoded
  have restore : Fin.cast (sizeAt_read sizes row)
      (Fin.cast (sizeAt_read sizes row).symm position) = position := Fin.ext rfl
  exact actual.trans (congrArg (read rows row) restore)

/-- The complete ordered side word on the original row labels. -/
def side (sizes : Sizes rows length) (minimum : ∀ row, 2 ≤ length rows row) (row : Fin count) :
    SideWord (Fin.Family.total count (sizeAt sizes)) :=
  SideWord.ofFn (minimum row) (label sizes row)

/-- Every original bounded row occurrence remains in the same ordered side word. -/
theorem side_vertices (sizes : Sizes rows length) (minimum : ∀ row, 2 ≤ length rows row) (row : Fin count) :
    (side sizes minimum row).vertices = List.ofFn (label sizes row) :=
  SideWord.ofFn_vertices (minimum row) (label sizes row)

/-- The side begins at its original zero local occurrence. -/
theorem side_first (sizes : Sizes rows length) (minimum : ∀ row, 2 ≤ length rows row) (row : Fin count) :
    (side sizes minimum row).1 = label sizes row ⟨0, by have bound := minimum row; omega0⟩ :=
  SideWord.ofFn_first (minimum row) (label sizes row)

/-- The side ends at its original last local occurrence. -/
theorem side_last (sizes : Sizes rows length) (minimum : ∀ row, 2 ≤ length rows row) (row : Fin count) :
    (side sizes minimum row).2.1 =
      label sizes row ⟨length rows row - 1, by have bound := minimum row; omega0⟩ :=
  SideWord.ofFn_last (minimum row) (label sizes row)

/-- Read a bounded original side, retaining the supplied original first-row fallback. -/
@[expose] def sideAt (sizes : Sizes rows length)
    (sides : Data.Vector (SideWord (Fin.Family.total count (sizeAt sizes))) count)
    (first : Fin count) (position : Nat) :=
  if bounded : position < count then sides ⟨position, bounded⟩ else sides first

/-- A bounded side lookup returns that same original row value. -/
theorem sideAt_row (sizes : Sizes rows length)
    (sides : Data.Vector (SideWord (Fin.Family.total count (sizeAt sizes))) count)
    (first row : Fin count) : sideAt sizes sides first row.val = sides row := by
  dsimp only [sideAt]
  exact dite_eq_left row.isLt

set_option genInjectivity false in
/-- Readback, boundary and local-to-global face laws for `Triangulation`. -/
structure TriangulationLaws
    (length : Row → Fin count → Nat)
    (read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload)
    (minimum : ∀ values row, 2 ≤ length values row) (first : Fin count)
    (rowValues : Row) (sizes : Sizes rowValues length)
    (vertices : Data.Vector Payload (Fin.Family.total count (sizeAt sizes)))
    (sides : Data.Vector (SideWord (Fin.Family.total count (sizeAt sizes))) count)
    (faceCount : Nat)
    (mesh : Stokes.Triangulation (Fin.Family.total count (sizeAt sizes)) faceCount) : Prop where
  /-- Exact readback of every encoded row vertex payload. -/
  vertex_label : ∀ (row : Fin count) (position : Fin (length rowValues row)),
    vertices (label sizes row position) = read rowValues row position
  /-- Each saved row side matches the ordered row-label side word. -/
  sides_eq : ∀ row, sides row = side sizes (minimum rowValues) row
  /-- Exact identity of the saved face count as the consecutive strip-family total. -/
  faceCount_eq : faceCount = Fin.Family.total (count - 1)
    (fun position => stripSize (sideAt sizes sides first position)
      (sideAt sizes sides first (position + 1)))
  /-- Exact identity of the retained mesh's ordered outer row boundary. -/
  mesh_boundary : mesh.boundary = openRows (sideAt sizes sides first 0)
    (List.ofFn (fun position : Fin (count - 1) => sideAt sizes sides first (position.val + 1))) ++
    CutPath.reverse (sideAt sizes sides first 0).edges
  /-- Exact correspondence between local strip faces and global faces in the retained mesh. -/
  rowFaces : RowFaces (sideAt sizes sides first) (count - 1) faceCount faceCount_eq mesh

set_option genInjectivity false in
/-- One retained row value, its full vertex payloads, original sides and actual sewn strip triangulation.

The fields preserve preparation order and exact node labels.
The final invariants record both the ordered outer boundary and every
local-to-global face of the original strip-family construction.
-/
structure Triangulation
    (length : Row → Fin count → Nat)
    (read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload)
    (minimum : ∀ values row, 2 ≤ length values row) (first : Fin count) : Type (max u v) where
  /-- Complete retained original row value. -/
  rowValues : Row
  /-- Retained original scalar row counts for the saved rows. -/
  sizes : Sizes rowValues length
  /-- Complete saved vertex payloads over the consecutive global vertex family. -/
  vertices : Data.Vector Payload (Fin.Family.total count (sizeAt sizes))
  /-- Actual saved unequal side words for each row. -/
  sides : Data.Vector (SideWord (Fin.Family.total count (sizeAt sizes))) count
  /-- Retained original consecutive strip-family face count. -/
  faceCount : Nat
  /-- Exact original sewn mesh with its retained vertex and face indices. -/
  mesh : Stokes.Triangulation (Fin.Family.total count (sizeAt sizes)) faceCount
  /-- Readback, boundary and local-to-global face laws for the retained triangulation. -/
  laws : TriangulationLaws length read minimum first rowValues sizes vertices sides faceCount mesh

/-- Prepare the same original row triangulation, keeping every supplied row value outside the callbacks. -/
def prepare (rows : Row) (length : Row → Fin count → Nat)
    (read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload)
    (minimum : ∀ values row, 2 ≤ length values row) (first : Fin count) (two : 2 ≤ count) :
    {retained : Triangulation length read minimum first // retained.rowValues = rows} := by
  let sizes := prepareSizes rows length
  let makeVertex := fun index => entry sizes read index
  let vertices := Data.Vector.Basic.vectorOfFn makeVertex
  have vertexRead (row : Fin count) (position : Fin (length rows row)) :
      vertices (label sizes row position) = read rows row position :=
    (Data.Vector.Basic.vectorOfFn_apply makeVertex _).trans (entry_label sizes read row position)
  let makeSide := fun row => side sizes (minimum rows) row
  let sides := Data.Vector.Basic.vectorOfFn makeSide
  have sideRead (row : Fin count) : sides row = side sizes (minimum rows) row :=
    Data.Vector.Basic.vectorOfFn_apply makeSide row
  let original := sideAt sizes sides first
  let strips := count - 1
  have positive : 0 < strips := by change 0 < count - 1; omega0
  let faceCount := Fin.Family.total strips (fun position => stripSize (original position) (original (position + 1)))
  let mesh := triangulateRows original strips positive faceCount rfl
  exact ⟨⟨rows, sizes, vertices, sides, faceCount, mesh.val,
    ⟨vertexRead, sideRead, rfl, mesh.property, triangulateRows_faces original strips positive faceCount rfl⟩⟩, rfl⟩

namespace Triangulation

variable {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- Exact readback of every encoded row vertex payload. -/
theorem vertex_label : ∀ (row : Fin count) (position : Fin (length retained.rowValues row)),
    retained.vertices (label retained.sizes row position) = read retained.rowValues row position :=
  retained.laws.vertex_label

/-- Each saved row side matches the ordered row-label side word. -/
theorem sides_eq : ∀ row, retained.sides row = side retained.sizes (minimum retained.rowValues) row :=
  retained.laws.sides_eq

/-- Exact identity of the saved face count as the consecutive strip-family total. -/
theorem faceCount_eq : retained.faceCount = Fin.Family.total (count - 1)
    (fun position => stripSize (sideAt retained.sizes retained.sides first position)
      (sideAt retained.sizes retained.sides first (position + 1))) :=
  retained.laws.faceCount_eq

/-- Exact identity of the retained mesh's ordered outer row boundary. -/
theorem mesh_boundary : retained.mesh.boundary = openRows (sideAt retained.sizes retained.sides first 0)
    (List.ofFn (fun position : Fin (count - 1) => sideAt retained.sizes retained.sides first (position.val + 1))) ++
    CutPath.reverse (sideAt retained.sizes retained.sides first 0).edges :=
  retained.laws.mesh_boundary

/-- Exact correspondence between local strip faces and global faces in the retained mesh. -/
theorem rowFaces :
    RowFaces (sideAt retained.sizes retained.sides first) (count - 1)
      retained.faceCount retained.faceCount_eq retained.mesh :=
  retained.laws.rowFaces

/-- A bounded saved side is exactly its same original row-label word. -/
theorem side_row (row : Fin count) :
    sideAt retained.sizes retained.sides first row.val = side retained.sizes (minimum retained.rowValues) row :=
  (sideAt_row retained.sizes retained.sides first row).trans (retained.sides_eq row)

/-- Encode the original strip and its original local face in the retained global face bank. -/
def faceIndex (strip : Fin (count - 1))
    (face : Fin (stripSize (sideAt retained.sizes retained.sides first strip.val)
      (sideAt retained.sizes retained.sides first (strip.val + 1)))) : Fin retained.faceCount :=
  Fin.cast retained.faceCount_eq.symm (Fin.Family.encode (count - 1)
    (fun position => stripSize (sideAt retained.sizes retained.sides first position)
      (sideAt retained.sizes retained.sides first (position + 1))) ⟨strip, face⟩)

/-- Re-encoding the original strip and face of a global face index recovers that same index. -/
theorem faceIndex_decode (face : Fin retained.faceCount) :
    let rows := sideAt retained.sizes retained.sides first
    let stripSizes := fun position => stripSize (rows position) (rows (position + 1))
    let actual := Fin.cast retained.faceCount_eq face
    let selected := Fin.Family.decode (count - 1) stripSizes actual
    retained.faceIndex selected.1 selected.2 = face := by
  let rows := sideAt retained.sizes retained.sides first
  let stripSizes := fun position => stripSize (rows position) (rows (position + 1))
  let actual := Fin.cast retained.faceCount_eq face
  have decoded := Fin.Family.encode_decode (count - 1) stripSizes actual
  exact (congrArg (Fin.cast retained.faceCount_eq.symm) decoded).trans (Fin.ext rfl)

/-- The actual global face is the same original local strip face. -/
theorem faceIndex_read (strip : Fin (count - 1))
    (face : Fin (stripSize (sideAt retained.sizes retained.sides first strip.val)
      (sideAt retained.sizes retained.sides first (strip.val + 1)))) :
    retained.mesh.faces (retained.faceIndex strip face) =
      (triangulateStrip (sideAt retained.sizes retained.sides first strip.val)
        (sideAt retained.sizes retained.sides first (strip.val + 1))).val.faces face :=
  retained.rowFaces strip face

/-- An original face-index readback transports all three complete stored vertex payloads together. -/
theorem face_payloads (face : Fin retained.faceCount)
    (a b c : Fin (Fin.Family.total count (sizeAt retained.sizes)))
    (same : retained.mesh.faces face = ⟨a, b, c⟩) :
    (retained.vertices (retained.mesh.faces face).first,
      retained.vertices (retained.mesh.faces face).second,
      retained.vertices (retained.mesh.faces face).third) =
      (retained.vertices a, retained.vertices b, retained.vertices c) :=
  congrArg (fun triangle : Stokes.OrientedTriangle (Fin.Family.total count (sizeAt retained.sizes)) =>
    (retained.vertices triangle.first, retained.vertices triangle.second, retained.vertices triangle.third)) same

/-- Every adjacent original node pair is a directed edge of its same retained row side. -/
theorem row_edge (row : Fin count) (position : Nat) (bounded : position + 1 < length retained.rowValues row) :
    (⟨label retained.sizes row ⟨position, (Nat.lt_succ_self position).trans bounded⟩,
      label retained.sizes row ⟨position + 1, bounded⟩⟩ :
      Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes))) ∈
      (side retained.sizes (minimum retained.rowValues) row).edges :=
  SideWord.ofFn_edge (minimum retained.rowValues row) (label retained.sizes row) position bounded

/-- An actual right-row edge selects a global face with the same two nodes and opposite saved endpoint. -/
theorem right_face (strip : Fin (count - 1))
    (edge : Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes)))
    (member : edge ∈ (sideAt retained.sizes retained.sides first (strip.val + 1)).edges) :
    ∃ face : Fin retained.faceCount, retained.mesh.faces face =
      ⟨edge.start, edge.finish, (sideAt retained.sizes retained.sides first strip.val).2.1⟩ := by
  obtain ⟨localFace, localRead⟩ := triangulateStrip_right
    (sideAt retained.sizes retained.sides first strip.val)
    (sideAt retained.sizes retained.sides first (strip.val + 1)) edge member
  exact ⟨retained.faceIndex strip localFace, (retained.faceIndex_read strip localFace).trans localRead⟩

/-- An actual reversed left-row edge selects its global face with the same nodes and saved opposite endpoint. -/
theorem left_face (strip : Fin (count - 1))
    (edge : Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes)))
    (member : edge ∈ CutPath.reverse (sideAt retained.sizes retained.sides first strip.val).edges) :
    ∃ face : Fin retained.faceCount, retained.mesh.faces face =
      ⟨edge.start, edge.finish, (sideAt retained.sizes retained.sides first (strip.val + 1)).1⟩ := by
  obtain ⟨localFace, localRead⟩ := triangulateStrip_left
    (sideAt retained.sizes retained.sides first strip.val)
    (sideAt retained.sizes retained.sides first (strip.val + 1)) edge member
  exact ⟨retained.faceIndex strip localFace, (retained.faceIndex_read strip localFace).trans localRead⟩

/-- A right fan face retains the complete three original row payloads.

The bounded strip, adjacent right-row nodes and opposite left endpoint
select an actual global face. The original row identity transports only
the abstract supplied row value; every payload remains in its original
row and local-node family.
-/
theorem right_face_payloads (original : Row) (same : retained.rowValues = original)
    (strip : Fin (count - 1)) (left right : Fin count)
    (leftRead : left.val = strip.val) (rightRead : right.val = strip.val + 1)
    (a b : Fin (length original right)) (adjacent : a.val + 1 = b.val)
    (last : Fin (length original left)) (lastRead : last.val = length original left - 1) :
    ∃ face : Fin retained.faceCount,
      retained.vertices (retained.mesh.faces face).first = read original right a ∧
      retained.vertices (retained.mesh.faces face).second = read original right b ∧
      retained.vertices (retained.mesh.faces face).third = read original left last := by
  cases same
  have leftSide : sideAt retained.sizes retained.sides first strip.val =
      side retained.sizes (minimum retained.rowValues) left :=
    (congrArg (sideAt retained.sizes retained.sides first) leftRead.symm).trans (retained.side_row left)
  have rightSide : sideAt retained.sizes retained.sides first (strip.val + 1) =
      side retained.sizes (minimum retained.rowValues) right :=
    (congrArg (sideAt retained.sizes retained.sides first) rightRead.symm).trans (retained.side_row right)
  have bounded : a.val + 1 < length retained.rowValues right :=
    Eq.mpr (congrArg (fun position => position < length retained.rowValues right) adjacent) b.isLt
  have aRead : (⟨a.val, (Nat.lt_succ_self a.val).trans bounded⟩ : Fin (length retained.rowValues right)) = a :=
    Fin.ext rfl
  have bRead : (⟨a.val + 1, bounded⟩ : Fin (length retained.rowValues right)) = b := Fin.ext adjacent
  let edge : Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes)) :=
    ⟨label retained.sizes right a, label retained.sizes right b⟩
  have originalMember : edge ∈ (side retained.sizes (minimum retained.rowValues) right).edges := by
    have member := retained.row_edge right a.val bounded
    rewrite [aRead, bRead] at member
    exact member
  have member : edge ∈ (sideAt retained.sizes retained.sides first (strip.val + 1)).edges :=
    Eq.mpr (congrArg (fun actual => edge ∈ actual.edges) rightSide) originalMember
  have lastIndex :
      (⟨length retained.rowValues left - 1, by have bound := minimum retained.rowValues left; omega0⟩ :
        Fin (length retained.rowValues left)) = last := Fin.ext lastRead.symm
  have apexRead : (sideAt retained.sizes retained.sides first strip.val).2.1 =
      label retained.sizes left last :=
    (congrArg (fun actual => actual.2.1) leftSide).trans
      ((side_last retained.sizes (minimum retained.rowValues) left).trans
        (congrArg (label retained.sizes left) lastIndex))
  obtain ⟨face, faceRead⟩ := retained.right_face strip edge member
  have actualRead : retained.mesh.faces face =
      ⟨label retained.sizes right a, label retained.sizes right b, label retained.sizes left last⟩ :=
    faceRead.trans (congrArg (fun apex =>
      (⟨edge.start, edge.finish, apex⟩ : Stokes.OrientedTriangle _)) apexRead)
  exact ⟨face,
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.first actualRead)).trans
      (retained.vertex_label right a),
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.second actualRead)).trans
      (retained.vertex_label right b),
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.third actualRead)).trans
      (retained.vertex_label left last)⟩

/-- A reversed left fan face retains the complete three original row payloads.

The original adjacent left-row edge is reversed in both its order and
orientation before selecting the global face. Its opposite vertex is
the same saved first occurrence of the neighboring right row.
-/
theorem left_face_payloads (original : Row) (same : retained.rowValues = original)
    (strip : Fin (count - 1)) (left right : Fin count)
    (leftRead : left.val = strip.val) (rightRead : right.val = strip.val + 1)
    (a b : Fin (length original left)) (adjacent : a.val + 1 = b.val)
    (initial : Fin (length original right)) (initialRead : initial.val = 0) :
    ∃ face : Fin retained.faceCount,
      retained.vertices (retained.mesh.faces face).first = read original left b ∧
      retained.vertices (retained.mesh.faces face).second = read original left a ∧
      retained.vertices (retained.mesh.faces face).third = read original right initial := by
  cases same
  have leftSide : sideAt retained.sizes retained.sides first strip.val =
      side retained.sizes (minimum retained.rowValues) left :=
    (congrArg (sideAt retained.sizes retained.sides first) leftRead.symm).trans (retained.side_row left)
  have rightSide : sideAt retained.sizes retained.sides first (strip.val + 1) =
      side retained.sizes (minimum retained.rowValues) right :=
    (congrArg (sideAt retained.sizes retained.sides first) rightRead.symm).trans (retained.side_row right)
  have bounded : a.val + 1 < length retained.rowValues left :=
    Eq.mpr (congrArg (fun position => position < length retained.rowValues left) adjacent) b.isLt
  have aRead : (⟨a.val, (Nat.lt_succ_self a.val).trans bounded⟩ : Fin (length retained.rowValues left)) = a :=
    Fin.ext rfl
  have bRead : (⟨a.val + 1, bounded⟩ : Fin (length retained.rowValues left)) = b := Fin.ext adjacent
  let forward : Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes)) :=
    ⟨label retained.sizes left a, label retained.sizes left b⟩
  have originalMember : forward ∈ (side retained.sizes (minimum retained.rowValues) left).edges := by
    have member := retained.row_edge left a.val bounded
    rewrite [aRead, bRead] at member
    exact member
  have member : forward.reverse ∈ CutPath.reverse
      (sideAt retained.sizes retained.sides first strip.val).edges := by
    have reversed := Purelib.Data.List.Map.mem_map_of_mem (f := Stokes.OrientedEdge.reverse)
      ((Purelib.Data.List.Reverse.mem_reverse _).mpr originalMember)
    exact Eq.mpr (congrArg (fun actual => forward.reverse ∈ CutPath.reverse actual.edges) leftSide) reversed
  have initialIndex : (⟨0, by have bound := minimum retained.rowValues right; omega0⟩ :
      Fin (length retained.rowValues right)) = initial := Fin.ext initialRead.symm
  have apexRead : (sideAt retained.sizes retained.sides first (strip.val + 1)).1 =
      label retained.sizes right initial :=
    (congrArg (fun actual => actual.1) rightSide).trans
      ((side_first retained.sizes (minimum retained.rowValues) right).trans
        (congrArg (label retained.sizes right) initialIndex))
  obtain ⟨face, faceRead⟩ := retained.left_face strip forward.reverse member
  have actualRead : retained.mesh.faces face =
      ⟨label retained.sizes left b, label retained.sizes left a, label retained.sizes right initial⟩ :=
    faceRead.trans (congrArg (fun apex =>
      (⟨forward.reverse.start, forward.reverse.finish, apex⟩ : Stokes.OrientedTriangle _)) apexRead)
  exact ⟨face,
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.first actualRead)).trans
      (retained.vertex_label left b),
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.second actualRead)).trans
      (retained.vertex_label left a),
    (congrArg retained.vertices (congrArg Stokes.OrientedTriangle.third actualRead)).trans
      (retained.vertex_label right initial)⟩

end Triangulation

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows
