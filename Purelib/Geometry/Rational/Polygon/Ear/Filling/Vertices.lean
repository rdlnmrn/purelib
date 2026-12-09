module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Fin.Remove
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Remove
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary

/-!
# Connected vertex stars in retained ear fillings

The original embedded word has distinct vertex labels. Every child face
uses surviving original occurrences, so the removed tip occurs only in its
new ear. The same closing chord joins the two retained endpoint stars.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)

variable {vertexCount : Nat}

/-- No retained child face contains the original deleted label as an indexed corner.

Every child face is supported on its same reduced word. Restoring each
bounded occurrence avoids the deleted position, and injectivity of the
original embedded coordinate word distinguishes its original label.
-/
private theorem child_not_removed {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    (step : Clip coordinates budget) {child : Certificate coordinates step.reduced}
    (trace : Trace coordinates step.reduced (some child))
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 3))
      (fun index => coordinates (step.vertices index))) (face : Fin (budget + 1)) :
    ¬CornerWalks.OrientedTriangle.ContainsVertex (child.val.faces face) (step.vertices step.selected.1) := by
  have absent (index : Fin (budget + 3)) : step.reduced index ≠ step.vertices step.selected.1 := by
    have reading := (congrArg (fun word : Vec (Fin vertexCount) (budget + 3) => word index)
      step.reduced_eq).trans (Data.Vector.Remove.erase_apply step.vertices step.selected.1 index)
    intro same
    have original := embedded.vertex_injective (congrArg coordinates (reading.symm.trans same))
    exact Data.Fin.Remove.restoreFinIndex_ne step.selected.1 index original
  obtain ⟨first, second, third, reading⟩ := trace.face_vertices_supported face
  intro member
  rewrite [reading] at member
  rcases member with same | same | same
  · exact absent first same.symm
  · exact absent second same.symm
  · exact absent third same.symm

/-- Attach both original endpoint stars of a reconstructed ear to the same retained child face.

The stored new face supplies its closing chord, and one bounded child-edge
owner is located before any vertex query. Child walks lift through the
original successor face readbacks. A queried common vertex is a chord
endpoint because the removed original tip occurs in no child face.
The original supporting face and connection are returned together so that
preparation remains separate from subsequent vertex queries.
-/
@[noinline] private def reinserted_vertex_connection {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    (step : Clip coordinates budget) {child : Certificate coordinates step.reduced}
    (trace : Trace coordinates step.reduced (some child))
    {filled : Certificate coordinates step.vertices} (readback : Reinserted step child filled)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 3))
      (fun index => coordinates (step.vertices index)))
    (connection : CornerWalks.VertexConnection child.val.faces) :
    Fin (budget + 2) × CornerWalks.VertexConnection filled.val.faces := by
  let chord := ((filled.val.faces 0).edge 0).reverse
  have chordRead : chord = (VertexWord.eraseSplit step.vertices step.selected.1).edge := by
    change ((filled.val.faces 0).edge 0).reverse = _
    rewrite [readback.1]
    rfl
  have chordMember : chord ∈ child.val.boundary := by
    rewrite [chordRead, child.property.1, step.reduced_eq]
    exact (VertexWord.eraseSplit step.vertices step.selected.1).edge_mem
  have occurrence : chord ∈ (List.ofFn child.val.faces).flatMap OrientedTriangle.boundary :=
    (EdgeReordering.mem_iff child.val.incidence chord).mpr
      (Membership.mem_append.mpr (.inl chordMember))
  let owner := TriangleEdgeOwner.find chord (List.ofFn child.val.faces) occurrence
  let host : Fin (budget + 1) :=
    ⟨owner.position.val, owner.position.isLt.trans_eq OfFn.Basic.length_ofFn⟩
  have hostRead := OfFn.Basic.getElem_ofFn child.val.faces host owner.position.isLt
  have hostMember : chord ∈ (child.val.faces host).boundary :=
    Eq.mp (congrArg (fun triangle : OrientedTriangle vertexCount => chord ∈ triangle.boundary) hostRead)
      owner.boundary_mem
  have newMember : chord.reverse ∈ (filled.val.faces 0).boundary := by
    rewrite [chordRead, readback.1]
    exact List.mem_cons_self
  let crossing : DualWalk filled.val.faces 0 host.succ :=
    .cons chord.reverse newMember
      (by
        change chord ∈ (filled.val.faces host.succ).boundary
        rewrite [readback.2.1 host]
        exact hostMember)
      (.nil _)
  let crossingBack := crossing.reverse
  have endpoint (vertex : Fin vertexCount) (face : Fin (budget + 1))
      (newAt : CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces 0) vertex)
      (oldAt : CornerWalks.OrientedTriangle.ContainsVertex (child.val.faces face) vertex) :
      vertex = chord.start ∨ vertex = chord.finish := by
    rcases newAt with first | second | third
    · exact .inr first
    · exact .inl second
    · have tipRead : (filled.val.faces 0).third = step.vertices step.selected.1 := by
        rewrite [readback.1]
        rfl
      have atTip := Eq.mp (congrArg (fun label =>
        CornerWalks.OrientedTriangle.ContainsVertex (child.val.faces face) label) (third.trans tipRead)) oldAt
      exact (child_not_removed step trace embedded face atTip).elim
  have retained (vertex : Fin vertexCount) (face : Fin (budget + 1))
      (member : CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces face.succ) vertex) :
      CornerWalks.OrientedTriangle.ContainsVertex (child.val.faces face) vertex :=
    Eq.mp (congrArg (fun triangle : OrientedTriangle vertexCount =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle vertex) (readback.2.1 face)) member
  let lift (vertex : Fin vertexCount) {first last : Fin (budget + 1)}
      (route : {path : DualWalk child.val.faces first last // CornerWalks.DualWalk.AtVertex vertex path}) :
      {path : DualWalk filled.val.faces first.succ last.succ // CornerWalks.DualWalk.AtVertex vertex path} :=
    ⟨route.val.map filled.val.faces (fun label => label) Fin.succ (fun old => readback.2.1 old),
      route.property.map filled.val.faces (fun label => label) Fin.succ (fun old => readback.2.1 old)⟩
  refine ⟨host.succ, ?_⟩
  intro vertex first last
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun last => ?_) last
    · intro _ _
      exact ⟨.nil 0, trivial⟩
    · intro newAt lastAt
      have ends := endpoint vertex last newAt (retained vertex last lastAt)
      have hostAt := CornerWalks.OrientedTriangle.edge_contains hostMember ends
      let route := lift vertex (connection vertex host last hostAt (retained vertex last lastAt))
      have crossingAt : CornerWalks.DualWalk.AtVertex vertex crossing := ⟨ends.symm, trivial⟩
      exact ⟨crossing.append route.val, crossingAt.append route.property⟩
  · refine Fin.cases ?_ (fun last => ?_) last
    · intro firstAt newAt
      have ends := endpoint vertex first newAt (retained vertex first firstAt)
      have hostAt := CornerWalks.OrientedTriangle.edge_contains hostMember ends
      let route := lift vertex (connection vertex first host (retained vertex first firstAt) hostAt)
      have crossingAt : CornerWalks.DualWalk.AtVertex vertex crossing := ⟨ends.symm, trivial⟩
      exact ⟨route.val.append crossingBack, route.property.append crossingAt.reverse⟩
    · intro firstAt lastAt
      exact lift vertex (connection vertex first last
        (retained vertex first firstAt) (retained vertex last lastAt))

/-- Prepare original vertex-star routes while retaining the same supporting face at every reconstruction.

The original embedded word distinguishes its deleted tip from every child
corner. The pair retains the sole terminal face or the original supporting
child face at its same successor position beside the connected vertex stars.
Each original child connection is materialized before its parent prepares
the retained chord occurrence. Returning the original face index beside
the same connection preserves this preparation boundary during execution.
-/
@[noinline] def prepareVertices {coordinates : Fin vertexCount → Canonical} :
    {budget : Nat} → {vertices : Vec (Fin vertexCount) (budget + 3)} →
    {filled : Certificate coordinates vertices} →
    (trace : Trace coordinates vertices (some filled)) →
    Boundary.Embedded (Nat.zero_lt_succ (budget + 2)) (fun index => coordinates (vertices index)) →
      Fin (budget + 1) × CornerWalks.VertexConnection filled.val.faces
  | _, _, _, .terminal _ _ _ _ _ _ => by
      intro _embedded
      refine ⟨0, ?_⟩
      intro _vertex first last _ _
      have singleton : ∀ index : Fin 1, index = 0 := by decide
      have firstZero := singleton first
      have lastZero := singleton last
      cases firstZero
      cases lastZero
      exact ⟨.nil 0, trivial⟩
  | budget + 1, _, _, .reinsert _ step _ child _ readback => fun embedded =>
      let prepared := prepareVertices child (step.reduced_embedded embedded)
      reinserted_vertex_connection step child readback embedded
        prepared.2
termination_by structural budget _ _ _ => budget

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace
