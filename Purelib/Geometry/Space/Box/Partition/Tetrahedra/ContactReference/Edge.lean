module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Edge.ForwardForward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Edge.ForwardBackward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Edge.BackwardForward
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Edge.BackwardBackward

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference

/-- The exact unit signs when the shared edge runs along the first axis. -/
public theorem firstEdge (y z : Fin 2) (left right : Fin 6) :
    signed 0 y.succ z.succ left right := by
  have offsets : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide +kernel
  rcases offsets y with read | read <;> subst y <;>
    rcases offsets z with read | read <;> subst z
  · exact firstEdgeForwardForward left right
  · exact firstEdgeForwardBackward left right
  · exact firstEdgeBackwardForward left right
  · exact firstEdgeBackwardBackward left right

/-- The exact unit signs when the shared edge runs along the second axis. -/
public theorem secondEdge (x z : Fin 2) (left right : Fin 6) :
    signed x.succ 0 z.succ left right := by
  have offsets : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide +kernel
  rcases offsets x with read | read <;> subst x <;>
    rcases offsets z with read | read <;> subst z
  · exact secondEdgeForwardForward left right
  · exact secondEdgeForwardBackward left right
  · exact secondEdgeBackwardForward left right
  · exact secondEdgeBackwardBackward left right

/-- The exact unit signs when the shared edge runs along the third axis. -/
public theorem thirdEdge (x y : Fin 2) (left right : Fin 6) :
    signed x.succ y.succ 0 left right := by
  have offsets : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide +kernel
  rcases offsets x with read | read <;> subst x <;>
    rcases offsets y with read | read <;> subst y
  · exact thirdEdgeForwardForward left right
  · exact thirdEdgeForwardBackward left right
  · exact thirdEdgeBackwardForward left right
  · exact thirdEdgeBackwardBackward left right

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
