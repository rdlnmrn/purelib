module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Links
public import Purelib.Topology.Surface.Triangulation.Preparation

/-! # Manifold of an occurrence refinement

The same target gluing and the links constructed from the original occurrence
orders yield the ordinary simplicial incidence and manifold. The finite vector
stores those exact target orders at their bounded vertex indices.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The ordinary incidence uses the same target gluing and checked occurrence tables. -/
theorem incidence (checked : OccurrenceIncidence gluing) : Incidence (targetGluing checked) :=
  ⟨targetIncidence checked, faces_distinct checked⟩

/-- Store the constructed target orders in the ordinary bounded vector. -/
@[expose] def orderVector (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) :
    VectorData (LinkOrder (triangulation checked)) (vertexCount' owner) :=
  vectorOfFn (orders checked original)

/-- Each stored order is the exact order constructed at that target vertex. -/
theorem orderVector_apply (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner) (index : Fin (vertexCount' owner)) :
    orderVector checked original index = orders checked original index :=
  vectorOfFn_apply (orders checked original) index

/-- The occurrence link gives the ordinary link on the same incidence and order.

Both step operations read the same retained gluing tables; the distinct-face
certificate only adds the simplicial condition and does not change those steps.
-/
theorem simplicialLink (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner)
    (originalLinks : ∀ index, checked.VertexLink index (original index))
    (index : Fin (vertexCount' owner)) :
    VertexLink (incidence checked) index (orders checked original index) := by
  have link := links checked original originalLinks index
  exact ⟨link.nonempty, link.unique, link.atVertex, link.covered, link.adjacent, link.endpoints⟩

/-- Construct the ordinary manifold from the original occurrence link family.

The target gluing is unchanged and every vector entry is the corresponding
constructed target order, including its original vertex or cell index.
-/
theorem manifold (checked : OccurrenceIncidence gluing)
    (original : Fin vertexCount → LinkOrder owner)
    (originalLinks : ∀ index, checked.VertexLink index (original index)) :
    Manifold (targetGluing checked) (orderVector checked original) := by
  refine ⟨incidence checked, ?_⟩
  intro index
  rw [orderVector_apply]
  exact simplicialLink checked original originalLinks index

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
