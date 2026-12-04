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

/-- Every original pair has the required signs across the preceding facet on the first axis. -/
public theorem firstBackwardFacet : ∀ left right : Fin 6, signed 2 0 0 left right := by decide +kernel

/-- Every original pair has the required signs across the preceding facet on the second axis. -/
public theorem secondBackwardFacet : ∀ left right : Fin 6, signed 0 2 0 left right := by decide +kernel

/-- Every original pair has the required signs across the preceding facet on the third axis. -/
public theorem thirdBackwardFacet : ∀ left right : Fin 6, signed 0 0 2 left right := by decide +kernel

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
