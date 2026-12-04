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

/-- The unit tetrahedra in one original box have all their required exact signs. -/
public theorem coincident : ∀ left right : Fin 6, signed 0 0 0 left right := by decide +kernel

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
