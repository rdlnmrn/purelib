module

import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Data.Fin.Family
public import Purelib.Topology.Mesh.EdgeCancellation
public import Purelib.Data.Vector.Basic
public import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten

/-! Finite families retain every original bounded triangle and incidence.
Assembly concatenates their boundaries and internal pairs in family order.
Boundary cancellation consumes a separately retained original certificate.
-/

public section

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.EdgeCancellation

variable {vertexCount : Nat}

namespace EdgeReordering

/-- Concatenating a finite family of original occurrence reorderings preserves every occurrence in family order. -/
theorem family {count : Nat} (first last : Fin count → List (OrientedEdge vertexCount))
    (ordering : ∀ index, EdgeReordering (first index) (last index)) :
    EdgeReordering (List.ofFn first).flatten (List.ofFn last).flatten := by
  induction count with
  | zero => exact .nil
  | succ count previous =>
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.flatten_cons, List.flatten_cons]
      exact (EdgeCancellation.EdgeReordering.append_right (ordering 0) _).trans
        (EdgeCancellation.EdgeReordering.append_left _
          (previous (fun index => first index.succ) (fun index => last index.succ)
            (fun index => ordering index.succ)))

/-- Gather original boundary words before the same complete internal pairs without discarding any occurrence. -/
theorem collect {count : Nat} (boundary internalEdges : Fin count → List (OrientedEdge vertexCount)) :
    EdgeReordering (List.ofFn fun index => boundary index ++ pairedEdgeOccurrences (internalEdges index)).flatten
      ((List.ofFn boundary).flatten ++ pairedEdgeOccurrences (List.ofFn internalEdges).flatten) := by
  induction count with
  | zero => exact .nil
  | succ count previous =>
      rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons, OfFn.Basic.ofFn_succ, List.flatten_cons,
        OfFn.Basic.ofFn_succ, List.flatten_cons, pairedEdgeOccurrences_append]
      have tail := previous (fun index => boundary index.succ) (fun index => internalEdges index.succ)
      have gathered := EdgeCancellation.EdgeReordering.append_left
        (boundary 0 ++ pairedEdgeOccurrences (internalEdges 0)) tail
      have moved := EdgeCancellation.EdgeReordering.append_left (boundary 0)
        (EdgeCancellation.EdgeReordering.append_swap (pairedEdgeOccurrences (internalEdges 0))
          (List.ofFn fun index => boundary index.succ).flatten
          (pairedEdgeOccurrences (List.ofFn fun index => internalEdges index.succ).flatten))
      exact gathered.trans (by simpa only [Append.append_assoc] using moved)

end EdgeReordering

/-- Reading triangle boundaries after flattening retains the same ordered boundaries of each original block. -/
private theorem triangleListEdges_flatten : ∀ blocks : List (List (OrientedTriangle vertexCount)),
    blocks.flatten.flatMap OrientedTriangle.boundary =
      (blocks.map (fun block => block.flatMap OrientedTriangle.boundary)).flatten
  | [] => rfl
  | block :: remaining => by
      change (block ++ remaining.flatten).flatMap OrientedTriangle.boundary =
        block.flatMap OrientedTriangle.boundary ++ _
      rewrite [Flatten.flatMap_append, triangleListEdges_flatten remaining]
      rfl

/-- Consecutive decoded face indices enumerate precisely the original family's complete triangle-edge words. -/
theorem triangleEdgeOccurrences_family (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (faces : (family : Fin count) → Fin (sizes family.val) → OrientedTriangle vertexCount) :
    triangleEdgeOccurrences (fun index : Fin total =>
      faces (Fin.Family.decode count sizes (Fin.cast total_eq index)).1
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2) =
        (List.ofFn fun family => triangleEdgeOccurrences (faces family)).flatten := by
  cases total_eq
  exact (congrArg (fun triangles : List (OrientedTriangle vertexCount) =>
    triangles.flatMap OrientedTriangle.boundary) (Fin.Family.ofFn_decode count sizes faces)).trans
      ((triangleListEdges_flatten _).trans
        (congrArg List.flatten (OfFn.Basic.map_ofFn
          (function := fun family => List.ofFn (faces family))
          (transform := fun triangles => triangles.flatMap OrientedTriangle.boundary))))

namespace Triangulation

open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

/-- Transporting a face-count bound reads the same original face at the inverse-transported bounded index. -/
theorem cast_faces {first last : Nat} (same : first = last)
    (triangulation : Triangulation vertexCount first) (index : Fin last) :
    (Eq.ndrec (motive := fun count => Triangulation vertexCount count) triangulation same).faces index =
      triangulation.faces (Fin.cast same.symm index) := by
  cases same
  rfl

/-- Transporting a face-count bound preserves the original boundary word literally. -/
theorem cast_boundary {first last : Nat} (same : first = last)
    (triangulation : Triangulation vertexCount first) :
    (Eq.ndrec (motive := fun count => Triangulation vertexCount count) triangulation same).boundary =
      triangulation.boundary := by
  cases same
  rfl

/-- Assemble a retained finite family using the supplied original structural face vector.

Each scalar face equation keeps the original decoded family and bounded
local face. Boundary and internal words retain their family order without
materializing a second face vector, searching edges or cancelling seams.
-/
@[expose] def assembleWithFaces (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (faces : Data.Vector (OrientedTriangle vertexCount) total)
    (faces_eq : ∀ index, faces index =
      (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2) :
    Triangulation vertexCount total :=
  let boundary := (List.ofFn fun family => (cells family).boundary).flatten
  let internalEdges := (List.ofFn fun family => (cells family).internalEdges).flatten
  have readback : triangleEdgeOccurrences (fun index => faces index) = triangleEdgeOccurrences (fun index : Fin total =>
        (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
          (Fin.Family.decode count sizes (Fin.cast total_eq index)).2) :=
    congrArg (fun triangles : List (OrientedTriangle vertexCount) =>
      triangles.flatMap OrientedTriangle.boundary)
      (OfFn.Basic.ofFn_congr faces_eq)
  have ordered := EdgeReordering.family
    (fun family => triangleEdgeOccurrences (cells family).faces)
    (fun family => (cells family).boundary ++ pairedEdgeOccurrences (cells family).internalEdges)
    (fun family => (cells family).incidence)
  let incidence := Eq.ndrec (motive := fun edges =>
    EdgeReordering edges (boundary ++ pairedEdgeOccurrences internalEdges))
    (ordered.trans (EdgeReordering.collect _ _))
    (readback.trans (triangleEdgeOccurrences_family count sizes total total_eq
      (fun family => (cells family).faces))).symm
  ⟨(fun index => faces index), boundary, internalEdges, incidence⟩

/-- Assembly with a supplied face cache reads that same original structural vector. -/
theorem assembleWithFaces_faces (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (faces : Data.Vector (OrientedTriangle vertexCount) total)
    (faces_eq : ∀ index, faces index =
      (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2)
    (index : Fin total) :
    (assembleWithFaces count sizes total total_eq cells faces faces_eq).faces index = faces index := rfl

/-- Assembly with a supplied face cache keeps the same complete original boundary words in order. -/
theorem assembleWithFaces_boundary (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (faces : Data.Vector (OrientedTriangle vertexCount) total)
    (faces_eq : ∀ index, faces index =
      (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2) :
    (assembleWithFaces count sizes total total_eq cells faces faces_eq).boundary =
      (List.ofFn fun family => (cells family).boundary).flatten := rfl

/-- Assembly with a supplied face cache keeps the same complete signed internal representatives in order. -/
theorem assembleWithFaces_internalEdges (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (faces : Data.Vector (OrientedTriangle vertexCount) total)
    (faces_eq : ∀ index, faces index =
      (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2) :
    (assembleWithFaces count sizes total total_eq cells faces faces_eq).internalEdges =
      (List.ofFn fun family => (cells family).internalEdges).flatten := rfl

/-- Materialize a finite family of retained triangulations as one consecutive face bank with their original incidence.

Each face keeps its original family and bounded local index through exact
decoding. The supplied retained total sizes the face vector without summing
the family again. Boundaries and internal pairs keep their original order;
assembly performs no edge search or cancellation.
-/
@[expose] def assemble (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val)) :
    Triangulation vertexCount total :=
  let original := fun index : Fin total =>
    let decoded := Fin.Family.decode count sizes (Fin.cast total_eq index)
    (cells decoded.1).faces decoded.2
  let faces := Vector.Basic.vectorOfFn original
  assembleWithFaces count sizes total total_eq cells faces
    (fun index => Vector.Basic.vectorOfFn_apply original index)

/-- An assembled bounded face reads the same original family and bounded local face. -/
theorem assemble_faces (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (index : Fin total) :
    (assemble count sizes total total_eq cells).faces index =
      (cells (Fin.Family.decode count sizes (Fin.cast total_eq index)).1).faces
        (Fin.Family.decode count sizes (Fin.cast total_eq index)).2 :=
  Vector.Basic.vectorOfFn_apply _ index

/-- Every original bounded face occurs at its exact consecutive encoded index in the assembled table. -/
theorem assemble_encode (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val))
    (family : Fin count) (index : Fin (sizes family.val)) :
    (assemble count sizes total total_eq cells).faces
      (Fin.cast total_eq.symm (Fin.Family.encode count sizes ⟨family, index⟩)) = (cells family).faces index :=
  (assemble_faces count sizes total total_eq cells _).trans
    (congrArg (fun original : Fin.Family.Coordinate count sizes => (cells original.1).faces original.2)
      (Fin.Family.decode_encode count sizes ⟨family, index⟩))

/-- An assembled boundary is precisely the concatenation of the same original cell boundaries. -/
theorem assemble_boundary (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val)) :
    (assemble count sizes total total_eq cells).boundary =
      (List.ofFn fun family => (cells family).boundary).flatten := rfl

/-- Assembly retains each original internal pair in the same family order. -/
theorem assemble_internalEdges (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (cells : (family : Fin count) → Triangulation vertexCount (sizes family.val)) :
    (assemble count sizes total total_eq cells).internalEdges =
      (List.ofFn fun family => (cells family).internalEdges).flatten := rfl

/-- Retain the same faces and internal pairs while replacing the boundary by an exact reordered occurrence word. -/
@[expose] def withBoundaryReordering {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary : List (OrientedEdge vertexCount)) (ordering : EdgeReordering triangulation.boundary boundary) :
    Triangulation vertexCount faceCount :=
  ⟨triangulation.faces, boundary, triangulation.internalEdges,
    triangulation.incidence.trans (EdgeCancellation.EdgeReordering.append_right ordering _)⟩

/-- Reordering boundary occurrences retains every original bounded face literally. -/
theorem withBoundaryReordering_faces {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary : List (OrientedEdge vertexCount)) (ordering : EdgeReordering triangulation.boundary boundary)
    (index : Fin faceCount) :
    (triangulation.withBoundaryReordering boundary ordering).faces index = triangulation.faces index := rfl

/-- An exact boundary reordering stores precisely the supplied replacement word. -/
theorem withBoundaryReordering_boundary {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary : List (OrientedEdge vertexCount)) (ordering : EdgeReordering triangulation.boundary boundary) :
    (triangulation.withBoundaryReordering boundary ordering).boundary = boundary := rfl

/-- Sew the displayed boundary pairs while preserving the same face and internal-edge caches.

The exact occurrence reordering identifies every newly paired seam and
keeps the supplied exterior word in its original order. No edge search,
vertex identification or cancellation procedure is rerun.
-/
@[expose] def withBoundarySewing {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary seams : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering triangulation.boundary (boundary ++ pairedEdgeOccurrences seams)) :
    Triangulation vertexCount faceCount :=
  { faces := triangulation.faces
    boundary := boundary
    internalEdges := seams ++ triangulation.internalEdges
    incidence := triangulation.incidence.trans
      ((EdgeCancellation.EdgeReordering.append_right ordering _).trans (by
        rewrite [pairedEdgeOccurrences_append, ← Append.append_assoc]
        exact EdgeCancellation.EdgeReordering.refl _)) }

/-- Sewing the displayed boundary pairs preserves every original face. -/
theorem withBoundarySewing_faces {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary seams : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering triangulation.boundary (boundary ++ pairedEdgeOccurrences seams))
    (index : Fin faceCount) :
    (triangulation.withBoundarySewing boundary seams ordering).faces index = triangulation.faces index := rfl

/-- Sewing the displayed boundary pairs retains precisely the supplied exterior word. -/
theorem withBoundarySewing_boundary {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (boundary seams : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering triangulation.boundary (boundary ++ pairedEdgeOccurrences seams)) :
    (triangulation.withBoundarySewing boundary seams ordering).boundary = boundary := rfl

/-- Replace the boundary with its retained cancellation, appending the same new seam pairs to the original internals.

The supplied certificate belongs to this exact original boundary. Faces
are reused literally and no cancellation procedure is rerun.
-/
@[expose] def withBoundaryCancellation {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (cancellation : Mesh.EdgeCancellation triangulation.boundary) : Triangulation vertexCount faceCount :=
  triangulation.withBoundarySewing cancellation.boundary cancellation.internalEdges cancellation.incidence

/-- Boundary cancellation preserves the original complete bounded face table literally. -/
theorem withBoundaryCancellation_faces {faceCount : Nat} (triangulation : Triangulation vertexCount faceCount)
    (cancellation : Mesh.EdgeCancellation triangulation.boundary) (index : Fin faceCount) :
    (triangulation.withBoundaryCancellation cancellation).faces index = triangulation.faces index := rfl

/-- Retain one displayed triangle with its exact three-edge boundary and no internal edge. -/
@[expose] def triangle (face : OrientedTriangle vertexCount) : Triangulation vertexCount 1 :=
  { faces := fun _ => face
    boundary := face.boundary
    internalEdges := []
    incidence := by
      change EdgeReordering (face.boundary ++ []) (face.boundary ++ [])
      exact EdgeReordering.refl _ }

/-- The sole bounded face reads the same original displayed triangle. -/
theorem triangle_faces (face : OrientedTriangle vertexCount) (index : Fin 1) :
    (triangle face).faces index = face := rfl

/-- The single-triangle constructor retains its original directed boundary word. -/
theorem triangle_boundary (face : OrientedTriangle vertexCount) :
    (triangle face).boundary = face.boundary := rfl

/-- The single-triangle constructor stores no internal edge. -/
theorem triangle_internalEdges (face : OrientedTriangle vertexCount) :
    (triangle face).internalEdges = [] := rfl

/-- Replacing one selected boundary occurrence by two sides retains that same edge and its reverse internally.

Adjacent swaps preserve the prefix, suffix and every old internal pair.
Only the original selected occurrence moves into the new opposite pair.
-/
private theorem corner_ordering (before after internal : List (OrientedEdge vertexCount))
    (edge : OrientedEdge vertexCount) (corner : Fin vertexCount) :
    EdgeReordering
      ((⟨edge.finish, edge.start, corner⟩ : OrientedTriangle vertexCount).boundary ++
        ((before ++ edge :: after) ++ internal))
      (((before ++ [⟨edge.start, corner⟩, ⟨corner, edge.finish⟩]) ++ after) ++
        pairedEdgeOccurrences [edge] ++ internal) := by
  let first : OrientedEdge vertexCount := ⟨edge.start, corner⟩
  let last : OrientedEdge vertexCount := ⟨corner, edge.finish⟩
  have leading : EdgeReordering (edge.reverse :: first :: last :: (before ++ edge :: (after ++ internal)))
      (before ++ edge.reverse :: first :: last :: edge :: (after ++ internal)) := by
    simpa only [-eq_self, -iff_self, Append.append_assoc, List.cons_append, List.nil_append] using
      EdgeReordering.append_swap [edge.reverse, first, last] before (edge :: (after ++ internal))
  have middle : EdgeReordering (before ++ edge.reverse :: first :: last :: edge :: (after ++ internal))
      (before ++ first :: last :: edge :: edge.reverse :: (after ++ internal)) := by
    simpa only [-eq_self, -iff_self, Append.append_assoc, List.cons_append, List.nil_append] using
      EdgeReordering.append_left before
        (EdgeReordering.move_head edge.reverse [first, last, edge] (after ++ internal))
  have ending : EdgeReordering (before ++ first :: last :: edge :: edge.reverse :: (after ++ internal))
      (before ++ first :: last :: (after ++ edge :: edge.reverse :: internal)) := by
    simpa only [-eq_self, -iff_self, Append.append_assoc, List.cons_append, List.nil_append] using
      EdgeReordering.append_left before (.cons first (.cons last
        (EdgeReordering.append_swap [edge, edge.reverse] after internal)))
  simpa only [-eq_self, -iff_self, OrientedTriangle.boundary, pairedEdgeOccurrences,
    Append.append_assoc, List.cons_append, List.nil_append, first, last, OrientedEdge.reverse] using
      leading.trans (middle.trans ending)

/-- Adding the displayed triangle preserves every old face incidence and inserts exactly one opposite seam pair. -/
theorem insertCorner_incidence {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) :
    EdgeReordering
      (triangleEdgeOccurrences (Fin.cases ⟨split.edge.finish, split.edge.start, corner⟩ mesh.faces))
      ((split.before ++ ⟨split.edge.start, corner⟩ :: ⟨corner, split.edge.finish⟩ :: split.after) ++
        pairedEdgeOccurrences (split.edge :: mesh.internalEdges)) := by
  have leading := EdgeReordering.append_left
    (⟨split.edge.finish, split.edge.start, corner⟩ : OrientedTriangle vertexCount).boundary mesh.incidence
  have boundaryEq := congrArg (fun boundary =>
    (⟨split.edge.finish, split.edge.start, corner⟩ : OrientedTriangle vertexCount).boundary ++
      (boundary ++ pairedEdgeOccurrences mesh.internalEdges)) split.equation
  have transported := Eq.mp (congrArg (fun edges => EdgeReordering
    ((⟨split.edge.finish, split.edge.start, corner⟩ : OrientedTriangle vertexCount).boundary ++
      triangleEdgeOccurrences mesh.faces) edges) boundaryEq) leading
  have ordering := transported.trans
    (corner_ordering split.before split.after (pairedEdgeOccurrences mesh.internalEdges) split.edge corner)
  have readings :
      triangleEdgeOccurrences (Fin.cases ⟨split.edge.finish, split.edge.start, corner⟩ mesh.faces) =
        (⟨split.edge.finish, split.edge.start, corner⟩ : OrientedTriangle vertexCount).boundary ++
          triangleEdgeOccurrences mesh.faces := by
    unfold triangleEdgeOccurrences
    rewrite [OfFn.Basic.ofFn_succ]
    rfl
  rewrite [readings]
  simpa only [-eq_self, -iff_self, pairedEdgeOccurrences, List.cons_append,
    List.nil_append, Append.append_assoc] using ordering

/-- Insert one original corner into a selected boundary edge and retain the added triangle as the new first face.

The old face function is the exact successor tail. The original boundary
prefix and suffix stay in place, with two directed sides replacing the
selected occurrence. That occurrence becomes the new first internal seam;
every previously cached internal edge remains in its original tail.
-/
@[expose] def insertCorner {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) : Triangulation vertexCount (faceCount + 1) :=
  { faces := Fin.cases ⟨split.edge.finish, split.edge.start, corner⟩ mesh.faces
    boundary := split.before ++ ⟨split.edge.start, corner⟩ :: ⟨corner, split.edge.finish⟩ :: split.after
    internalEdges := split.edge :: mesh.internalEdges
    incidence := insertCorner_incidence mesh split corner }

/-- The inserted triangle uses the reversed original seam followed by the retained new corner. -/
theorem insertCorner_zero {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) :
    (mesh.insertCorner split corner).faces 0 = ⟨split.edge.finish, split.edge.start, corner⟩ := rfl

/-- Every successor face reuses its same original bounded face and complete ordered vertex triple. -/
theorem insertCorner_succ {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) (index : Fin faceCount) :
    (mesh.insertCorner split corner).faces index.succ = mesh.faces index := rfl

/-- The exact selected boundary occurrence is replaced in place without rotating its original prefix or suffix. -/
theorem insertCorner_boundary {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) :
    (mesh.insertCorner split corner).boundary =
      split.before ++ ⟨split.edge.start, corner⟩ :: ⟨corner, split.edge.finish⟩ :: split.after := rfl

/-- The selected original edge precedes the unchanged original internal-edge cache. -/
theorem insertCorner_internalEdges {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) :
    (mesh.insertCorner split corner).internalEdges = split.edge :: mesh.internalEdges := rfl

/-- Reinserting one original corner increases the complete boundary word by exactly one occurrence. -/
theorem insertCorner_boundary_length {faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (split : BoundarySplit mesh.boundary) (corner : Fin vertexCount) :
    (mesh.insertCorner split corner).boundary.length = mesh.boundary.length + 1 := by
  have originalLength := congrArg List.length split.equation
  have newLength := congrArg List.length (insertCorner_boundary mesh split corner)
  simp only [-eq_self, -iff_self, Append.length_append,
    List.length_cons] at originalLength newLength
  omega0

end Triangulation

end Purelib.Topology.Polygon.Stokes
