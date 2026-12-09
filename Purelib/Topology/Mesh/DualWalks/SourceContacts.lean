module

public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-!
# Original signed source contacts of a retained dual walk

Each crossing retains both original face indices and the ordered local
corners on those two faces. The contacts are read in walk order, with
their original crossing edge and its opposite on the next face.
-/

namespace Purelib.Topology.Mesh.DualWalks.DualWalk

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Read the actual signed edge crossed by each step of the original walk. -/
@[expose] public def crossedEdges : {first last : Fin faceCount} → DualWalk faces first last →
    List (OrientedEdge vertexCount)
  | _, _, .nil _ => []
  | _, _, .cons edge _ _ tail => edge :: crossedEdges tail

/-- Read the original bounded face and its exact ordered boundary corners. -/
private def sourceAt (index : Fin faceCount) (edge : OrientedEdge vertexCount)
    (member : edge ∈ (faces index).boundary) :
    {source : SourceEdge faceCount // source.source = index ∧ source.project faces = edge} :=
  let singleton := [faces index]
  let owner := TriangleEdgeOwner.head (faces index) [] member
  have position : owner.position = (0 : Fin singleton.length) :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ owner.position.isLt))
  have triangle : singleton[owner.position.val]'owner.position.isLt = faces index :=
    congrArg (fun place : Fin singleton.length => singleton[place.val]'place.isLt) position
  have first := (congrArg (fun face => corner face owner.first) triangle).symm.trans owner.start_eq
  have last := (congrArg (fun face => corner face owner.last) triangle).symm.trans owner.finish_eq
  ⟨⟨index, owner.first, owner.last⟩, rfl, congrArg₂ OrientedEdge.mk first last⟩

/-- Read both original ordered source corners at every exact crossing of a retained dual walk.

The result retains the walk's initial and final face and its complete
ordered crossing word. Each projected right source is the reverse of
the same left source, so existing signed face queries use both original
chart owners without introducing a new face lookup.
-/
public def sourceContacts : {first last : Fin faceCount} → (walk : DualWalk faces first last) →
    {contacts : List (SourceContact faces) //
      PathEndpoints (fun contact => contact.left.source) (fun contact => contact.right.source)
        contacts first last ∧ contacts.map (fun contact => contact.left.project faces) = walk.crossedEdges}
  | _, _, .nil index => ⟨[], .nil index, rfl⟩
  | first, _, .cons (next := next) edge firstMember nextMember tail =>
    let left := sourceAt first edge firstMember
    let right := sourceAt next edge.reverse nextMember
    let contact : SourceContact faces :=
      ⟨left.val, right.val, right.property.2.trans (congrArg OrientedEdge.reverse left.property.2).symm⟩
    let rest := sourceContacts tail
    have nextPath := rest.property.1.castStart right.property.1.symm
    have exactPath := (PathEndpoints.cons (edge := contact) nextPath).castStart left.property.1
    ⟨contact :: rest.val, exactPath, congrArg₂ List.cons left.property.2 rest.property.2⟩

end Purelib.Topology.Mesh.DualWalks.DualWalk
