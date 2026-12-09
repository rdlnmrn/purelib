module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Signed source contacts under pointwise indexed-face readbacks -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open SewnPrimitiveFaces (corner)

variable {vertexCount faceCount : Nat}
  {faces other : Fin faceCount → OrientedTriangle vertexCount}

/-- Keep both original signed sides when a second face table reads the same indexed triangles.

The projected reversal is transported at the two actual source indices.
The original source faces and their ordered corner indices are retained.
-/
@[expose] public def onFaces (contact : SourceContact faces) (same : ∀ index, faces index = other index) :
    SourceContact other := by
  have projection (side : SourceEdge faceCount) : side.project faces = side.project other :=
    congrArg (fun face => (⟨corner face side.first, corner face side.last⟩ : OrientedEdge vertexCount))
      (same side.source)
  exact ⟨contact.left, contact.right, (projection contact.right).symm.trans
    (contact.opposite.trans (congrArg OrientedEdge.reverse (projection contact.left)))⟩

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact
