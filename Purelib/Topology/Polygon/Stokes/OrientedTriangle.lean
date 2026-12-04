module

public import Purelib.Topology.Polygon.Stokes

/-!
# Original cyclic triangle order

Reversal and cyclic rotation act on the original three vertex occurrences.
Their boundary laws keep the actual signed edge occurrences in their exact
new traversal order; no topology or metric owner is substituted.
-/

public section

namespace Purelib.Topology.Polygon.Stokes.OrientedTriangle

variable {vertexCount : Nat}

/-- Reverse the original cyclic triangle while retaining its first vertex occurrence. -/
@[expose] def reverse (triangle : OrientedTriangle vertexCount) : OrientedTriangle vertexCount :=
  ⟨triangle.first, triangle.third, triangle.second⟩

/-- Cyclically rotate the original three vertex occurrences once. -/
@[expose] def cycle (triangle : OrientedTriangle vertexCount) : OrientedTriangle vertexCount :=
  ⟨triangle.second, triangle.third, triangle.first⟩

/-- Reversing the original cyclic order twice recovers the same original triangle. -/
theorem reverse_reverse (triangle : OrientedTriangle vertexCount) : triangle.reverse.reverse = triangle := by
  cases triangle
  rfl

/-- Three original cyclic rotations recover the same original triangle. -/
theorem cycle_three (triangle : OrientedTriangle vertexCount) : triangle.cycle.cycle.cycle = triangle := by
  cases triangle
  rfl

/-- The reversed triangle starts at the same original vertex. -/
theorem reverse_first (triangle : OrientedTriangle vertexCount) : triangle.reverse.first = triangle.first := rfl

/-- The reversed second vertex is the same original third occurrence. -/
theorem reverse_second (triangle : OrientedTriangle vertexCount) : triangle.reverse.second = triangle.third := rfl

/-- The reversed third vertex is the same original second occurrence. -/
theorem reverse_third (triangle : OrientedTriangle vertexCount) : triangle.reverse.third = triangle.second := rfl

/-- The reversed cyclic boundary is the actual reverse traversal of all original signed edge occurrences. -/
theorem reverse_boundary (triangle : OrientedTriangle vertexCount) :
    triangle.reverse.boundary = triangle.boundary.reverse.map OrientedEdge.reverse := rfl

/-- Cyclic rotation retains the original boundary occurrences and only changes their starting occurrence. -/
theorem cycle_boundary (triangle : OrientedTriangle vertexCount) :
    triangle.cycle.boundary = triangle.boundary.tail ++ [⟨triangle.first, triangle.second⟩] := rfl

/-- Reversal interchanges the two original directions of cyclic rotation. -/
theorem reverse_cycle (triangle : OrientedTriangle vertexCount) :
    triangle.cycle.reverse = triangle.reverse.cycle.cycle := rfl

end Purelib.Topology.Polygon.Stokes.OrientedTriangle
