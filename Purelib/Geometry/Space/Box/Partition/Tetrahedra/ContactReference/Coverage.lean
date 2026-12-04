module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Coincident
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Facet.Forward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Facet.Backward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Edge
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Corner.Forward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Corner.Backward

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference

/-- The original finite unit reference satisfies every required sign for every original cell pair.

The checked cases are the three-axis relation patterns of two closed
unit boxes. Every pair uses the unchanged candidate computation.
-/
public theorem proposal_signed (x y z : Fin 3) (left right : Fin 6) :
    signed x y z left right := by
  have tags : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases tags x with read | read | read <;> subst x <;>
    rcases tags y with read | read | read <;> subst y <;>
    rcases tags z with read | read | read <;> subst z
  · exact coincident left right
  · exact thirdForwardFacet left right
  · exact thirdBackwardFacet left right
  · exact secondForwardFacet left right
  · exact firstEdge 0 0 left right
  · exact firstEdge 0 1 left right
  · exact secondBackwardFacet left right
  · exact firstEdge 1 0 left right
  · exact firstEdge 1 1 left right
  · exact firstForwardFacet left right
  · exact secondEdge 0 0 left right
  · exact secondEdge 0 1 left right
  · exact thirdEdge 0 0 left right
  · exact cornerForward 0 0 left right
  · exact cornerForward 0 1 left right
  · exact thirdEdge 0 1 left right
  · exact cornerForward 1 0 left right
  · exact cornerForward 1 1 left right
  · exact firstBackwardFacet left right
  · exact secondEdge 1 0 left right
  · exact secondEdge 1 1 left right
  · exact thirdEdge 1 0 left right
  · exact cornerBackward 0 0 left right
  · exact cornerBackward 0 1 left right
  · exact thirdEdge 1 1 left right
  · exact cornerBackward 1 0 left right
  · exact cornerBackward 1 1 left right

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
