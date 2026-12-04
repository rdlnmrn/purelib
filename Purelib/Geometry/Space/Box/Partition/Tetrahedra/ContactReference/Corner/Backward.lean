module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
-- Kernel replay needs the exact unit reference generator and the definitions it reduces.
import Purelib.Geometry.Space.Box.Tetrahedra -- shake: keep
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic -- shake: keep
import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane.Search -- shake: keep
import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane -- shake: keep
import Purelib.Geometry.Space.Tetrahedron.CommonFace -- shake: keep
import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement -- shake: keep
import Purelib.Data.List.Deduplicate -- shake: keep

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference

/-- The exact original corner-contact sign checks for this triple of side directions. -/
private theorem forwardforward : ∀ left right : Fin 6, signed 2 1 1 left right := by decide +kernel

/-- The exact original corner-contact sign checks for this triple of side directions. -/
private theorem forwardbackward : ∀ left right : Fin 6, signed 2 1 2 left right := by decide +kernel

/-- The exact original corner-contact sign checks for this triple of side directions. -/
private theorem backwardforward : ∀ left right : Fin 6, signed 2 2 1 left right := by decide +kernel

/-- The exact original corner-contact sign checks for this triple of side directions. -/
private theorem backwardbackward : ∀ left right : Fin 6, signed 2 2 2 left right := by decide +kernel

/-- Every original pair has the required signs for these three touching axes. -/
public theorem cornerBackward (y z : Fin 2) (left right : Fin 6) :
    signed 2 y.succ z.succ left right := by
  have offsets : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide +kernel
  rcases offsets y with read | read <;> subst y <;>
    rcases offsets z with read | read <;> subst z
  · exact forwardforward left right
  · exact forwardbackward left right
  · exact backwardforward left right
  · exact backwardbackward left right

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
