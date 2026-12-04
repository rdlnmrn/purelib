module

import Purelib.Examples.Geometry.HighValenceDisk.Topology

/-! A direct client of the retained eight-triangle disk topology. -/

namespace TestPurelib.Geometry.HighValenceDiskTopology

open Purelib.Examples.Geometry.HighValenceDisk

/-- The original prepared disk has its independently computed cell counts. -/
private theorem counts : Topology.owner.boundary.length = 8 ∧
    Topology.owner.internalEdges.length = 8 := Topology.cell_counts

/-- The same original disk has Euler characteristic one. -/
private theorem euler : Topology.owner.eulerCharacteristic = 1 := Topology.euler

/-- The retained center is the unique interior vertex of the prepared disk. -/
private theorem interior : Topology.surface.interiorVertices = [0] := Topology.interior_vertices

end TestPurelib.Geometry.HighValenceDiskTopology
