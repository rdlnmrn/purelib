module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.OldVertexLink
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.CenterLink
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.InteriorMidpointLink
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.BoundaryMidpointLink
import Purelib.Data.Fin

/-! # Links at every occurrence-refinement vertex

The bounded target bank is split into the original vertices, boundary cells,
interior cells and faces. Each branch retains its original index and uses the
link constructed from the same incidence and original vertex orders.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Construct the target link order at every refined vertex.

Old vertices use the supplied original orders; each midpoint or center uses its
actual retained edge-cell or face index. Empty ranges need no special case.
-/
@[expose] def orders (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) :
    Fin (vertexCount' owner) → LinkOrder (triangulation checked) :=
  Purelib.Data.Fin.addCases
    (Purelib.Data.Fin.addCases
      (fun index => oldVertexOrder checked (original index))
      (Purelib.Data.Fin.addCases (boundaryMidpointOrder checked) (interiorMidpointOrder checked)))
    (centerOrder checked)

/-- The order at an original vertex expands its supplied original order. -/
theorem orders_vertex (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) (index : Fin vertexCount) :
    orders checked original (vertex owner index) = oldVertexOrder checked (original index) := by
  unfold orders vertex
  erw [Purelib.Data.Fin.addCases_left, Purelib.Data.Fin.addCases_left]

/-- The order at a boundary midpoint retains its original boundary-cell index. -/
theorem orders_boundary (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) (index : Fin owner.boundary.length) :
    orders checked original (midpoint (.boundary index)) = boundaryMidpointOrder checked index := by
  unfold orders midpoint cellIndex
  erw [Purelib.Data.Fin.addCases_left, Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.addCases_left]

/-- The order at an interior midpoint retains its original interior-cell index. -/
theorem orders_interior (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) (index : Fin owner.internalEdges.length) :
    orders checked original (midpoint (.interior index)) = interiorMidpointOrder checked index := by
  unfold orders midpoint cellIndex
  erw [Purelib.Data.Fin.addCases_left, Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.addCases_right]

/-- The order at a center retains its original face index. -/
theorem orders_center (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) (face : Fin faceCount) :
    orders checked original (center face) = centerOrder checked face := by
  unfold orders center
  rw [Purelib.Data.Fin.addCases_right]

/-- The constructed family is a target incidence link at every refined vertex.

The original link proofs apply to the actual supplied original order at each
original vertex; all other cases use the retained incidence of their cell or face.
-/
theorem links (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner)
    (originalLinks : ∀ index, checked.VertexLink index (original index))
    (index : Fin (vertexCount' owner)) :
    (targetIncidence checked).VertexLink index (orders checked original index) := by
  rcases Purelib.Data.Fin.addCases_split index with ⟨left, eq⟩ | ⟨face, eq⟩
  · rcases Purelib.Data.Fin.addCases_split left with ⟨old, oldEq⟩ | ⟨cell, cellEq⟩
    · subst left
      subst index
      change (targetIncidence checked).VertexLink (vertex owner old) (orders checked original (vertex owner old))
      rw [orders_vertex]
      exact oldVertexLink checked (original old) old (originalLinks old)
    · rcases Purelib.Data.Fin.addCases_split cell with ⟨boundary, cellIndexEq⟩ | ⟨interior, cellIndexEq⟩
      · subst cell
        subst left
        subst index
        change (targetIncidence checked).VertexLink (midpoint (.boundary boundary))
          (orders checked original (midpoint (.boundary boundary)))
        rw [orders_boundary]
        exact boundaryMidpointLink checked boundary
      · subst cell
        subst left
        subst index
        change (targetIncidence checked).VertexLink (midpoint (.interior interior))
          (orders checked original (midpoint (.interior interior)))
        rw [orders_interior]
        exact interiorMidpointLink checked interior
  · subst index
    change (targetIncidence checked).VertexLink (center face) (orders checked original (center face))
    rw [orders_center]
    exact centerLink checked face

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
