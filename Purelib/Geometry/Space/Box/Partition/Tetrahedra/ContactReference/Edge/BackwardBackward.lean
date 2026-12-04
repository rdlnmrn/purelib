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

/-- The original unit signs with the edge along the first axis and the two fixed offsets. -/
public theorem firstEdgeBackwardBackward : ∀ left right : Fin 6, signed 0 2 2 left right := by decide +kernel

/-- The original unit signs with the edge along the second axis and the two fixed offsets. -/
public theorem secondEdgeBackwardBackward : ∀ left right : Fin 6, signed 2 0 2 left right := by decide +kernel

/-- The original unit signs with the edge along the third axis and the two fixed offsets. -/
public theorem thirdEdgeBackwardBackward : ∀ left right : Fin 6, signed 2 2 0 left right := by decide +kernel

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
