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

/-- Every original pair has the required signs across the following facet on the first axis. -/
public theorem firstForwardFacet : ∀ left right : Fin 6, signed 1 0 0 left right := by decide +kernel

/-- Every original pair has the required signs across the following facet on the second axis. -/
public theorem secondForwardFacet : ∀ left right : Fin 6, signed 0 1 0 left right := by decide +kernel

/-- Every original pair has the required signs across the following facet on the third axis. -/
public theorem thirdForwardFacet : ∀ left right : Fin 6, signed 0 0 1 left right := by decide +kernel

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
