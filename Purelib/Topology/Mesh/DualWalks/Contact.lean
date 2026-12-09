module

public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Mesh.TriangleSourceUniqueness

/-! # One dual crossing along a retained positive source contact -/

namespace Purelib.Topology.Mesh.DualWalks

open Purelib.Topology.Polygon.Stokes (OrientedTriangle OrientedEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open TriangleSourceUniqueness

variable {faceCount vertexCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Cross an original source contact whose two ordered occurrences are positive on their own faces. -/
public def DualWalk.ofContact (contact : SourceContact faces)
    (first : SourceEdge.Positive contact.left faces) (last : SourceEdge.Positive contact.right faces) :
    DualWalk faces contact.left.source contact.right.source :=
  let span := contact.left.project faces
  let member := fun edge : OrientedEdge vertexCount => edge ∈ (faces contact.right.source).boundary
  .cons span first (Eq.mp (congrArg member contact.opposite) last) (.nil _)

end Purelib.Topology.Mesh.DualWalks
