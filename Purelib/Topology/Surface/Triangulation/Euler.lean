module

public import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega

/-!
# Independent Euler counts of original triangulated surfaces

The Euler count uses the unchanged original vertex, edge-cell and face banks.
The weighted vertex/face identities follow from actual checked occurrence
pairing and the original boundary correspondence, independently of any metric
corner or curvature construction.
-/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation

variable {vertexCount faceCount : Nat}

/-- The signed Euler count of the original finite vertex, edge-cell and face banks.

Boundary and internal cells each count once, including different original
cells with equal endpoint labels. No manifold or metric admission is assumed. -/
@[expose] def eulerCharacteristic (owner : Triangulation vertexCount faceCount) : Int :=
  (vertexCount : Int) - ((owner.boundary.length + owner.internalEdges.length : Nat) : Int) + (faceCount : Int)

end Purelib.Topology.Polygon.Stokes.Triangulation

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

namespace OccurrenceIncidence

variable {orders : Fin vertexCount → LinkOrder owner}

/-- Twice the interior-vertex count plus the boundary-vertex count minus the face count equals twice Euler. -/
theorem weighted_vertex_face_count (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    2 * ((checked.interiorVertices links).length : Int) +
      ((checked.boundaryVertices links).length : Int) - (faceCount : Int) =
        2 * owner.eulerCharacteristic := by
  have faceCountEq := checked.cell_count
  have vertexCountEq := checked.vertex_count links
  have boundaryCountEq := checked.boundary_count links
  unfold Stokes.Triangulation.eulerCharacteristic
  omega0

/-- An occurrence-checked surface with no original boundary cells satisfies `2V - F = 2χ`. -/
theorem closed_vertex_face_count (checked : OccurrenceIncidence gluing) (closed : owner.boundary.length = 0) :
    2 * (vertexCount : Int) - (faceCount : Int) = 2 * owner.eulerCharacteristic := by
  have faceCountEq := checked.cell_count
  unfold Stokes.Triangulation.eulerCharacteristic
  omega0

end OccurrenceIncidence

namespace Manifold

variable {orders : VectorData (LinkOrder owner) vertexCount}

/-- Twice the interior-vertex count plus the boundary-vertex count minus the face count equals twice Euler. -/
theorem weighted_vertex_face_count (surface : Manifold gluing orders) :
    2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) - (faceCount : Int) =
      2 * owner.eulerCharacteristic :=
  surface.incidence.toOccurrenceIncidence.weighted_vertex_face_count surface.links

/-- A surface with no original boundary cells has the closed coefficient twice vertices minus faces. -/
theorem closed_vertex_face_count (surface : Manifold gluing orders) (closed : owner.boundary.length = 0) :
    2 * (vertexCount : Int) - (faceCount : Int) = 2 * owner.eulerCharacteristic :=
  surface.incidence.toOccurrenceIncidence.closed_vertex_face_count closed

end Manifold

end Purelib.Topology.Surface.Triangulation
