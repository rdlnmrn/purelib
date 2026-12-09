module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling
public import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary

/-!
# Dual connectivity of retained ear fillings

A successful trace connects its original faces across the same closing
chords used during reconstruction. Each child chord occurrence is located
once in that retained child's original finite face bank.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)

variable {vertexCount : Nat}

/-- Attach the inserted ear to the same connected child across its original chord.

The child's original incidence admits the closing chord. Its retained
bounded owner supplies one original child face, and the pointwise face
readbacks lift every child walk to the unchanged successor face tail.
The new face supplies the stored chord, and the route to the child root
is materialized once before individual face queries.
-/
private def reinserted_connection {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    (step : Clip coordinates budget) {child : Certificate coordinates step.reduced}
    {filled : Certificate coordinates step.vertices} (readback : Reinserted step child filled)
    (connection : DualConnection child.val.faces) : DualConnection filled.val.faces := by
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
  let toRoot := crossing.append
    ((connection.paths host).reverse.map filled.val.faces (fun vertex => vertex) Fin.succ
      (fun old => readback.2.1 old))
  exact
    { root := 0
      paths := Fin.cases (.nil 0) fun index =>
        toRoot.append ((connection.paths index).map filled.val.faces (fun vertex => vertex) Fin.succ
          (fun old => readback.2.1 old)) }

/-- Connect every original face of the same successful retained filling trace.

The terminal trace has one face. Each reconstruction prepends its original
ear and connects it across the same closing chord to a retained child face;
the recursively constructed child walks reuse that child's exact mesh.
No embeddedness or additional orientation hypothesis is required.
-/
def dualConnection {coordinates : Fin vertexCount → Canonical} :
    {budget : Nat} → {vertices : Vec (Fin vertexCount) (budget + 3)} →
    {filled : Certificate coordinates vertices} →
      Trace coordinates vertices (some filled) → DualConnection filled.val.faces
  | _, _, _, .terminal _ _ _ _ _ _ =>
      { root := 0
        paths := fun index => by
          have singleton : ∀ index : Fin 1, index = 0 := by decide
          exact (singleton index).symm ▸ .nil 0 }
  | _, _, _, .reinsert _ step _ child _ readback =>
      reinserted_connection step readback (dualConnection child)

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace
