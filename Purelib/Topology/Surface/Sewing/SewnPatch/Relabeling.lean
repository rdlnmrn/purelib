module

public import Purelib.Topology.Surface.Sewing.SewingTree
public import Purelib.Topology.Surface.Cut.Patch.Relabeling
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewingTree.Relabeling
import Purelib.Topology.Surface.Cut.Patch.Relabeling.Assembly
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # Retain an existing sewn patch under an inclusion of its original surface labels -/

public section

namespace Purelib.Topology.Surface.Sewing.SewingTree.SewnPatch

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Cut.Patch
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (sourceContacts)

variable {source target count : Nat} {faces : Fin count → Stokes.OrientedTriangle source}

/-- Retain the same actual patch and selected assembly while mapping its ambient vertex labels.

The original schedule, face occurrences, and materialized cut slots are
retained. Surface boundary and seam labels use the supplied projection.
The assembly transports the same exact selected joins.
-/
def relabel (patch : SewnPatch faces) (vertex : Fin source → Fin target)
    (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index)) :
    SewnPatch surface :=
  { tree := patch.tree
    faceIndices := patch.faceIndices
    faceIndices_eq := patch.faceIndices_eq
    boundary := patch.boundary.map (VertexSewing.OrientedEdge.map vertex)
    seams := patch.seams.map (VertexSewing.OrientedEdge.map vertex)
    history := patch.history.relabel vertex surface reading
    anchor := vertex patch.anchor
    closed := SewingProjection.pathEndpoints_map vertex patch.closed
    cut := patch.cut.relabel vertex surface reading
    assembly := CutPatch.Assembly.relabel vertex surface reading patch.assembly }

/-- The complete original ordered face indices are unchanged by relabeling ambient vertices. -/
theorem relabel_faceIndices (patch : SewnPatch faces) (vertex : Fin source → Fin target)
    (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index)) :
    (patch.relabel vertex surface reading).faceIndices = patch.faceIndices := (rfl)

/-- The same original cut projection is retained under the label map. -/
theorem relabel_cut (patch : SewnPatch faces) (vertex : Fin source → Fin target)
    (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index)) :
    HEq (patch.relabel vertex surface reading).cut (patch.cut.relabel vertex surface reading) := (HEq.rfl)

/-- Relabeling the retained patch preserves every original ordered source pair. -/
theorem sourceContact_pairs_relabel (patch : SewnPatch faces) (vertex : Fin source → Fin target)
    (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index)) :
    (sourceContacts (patch.relabel vertex surface reading).assembly).map
        (fun contact => (contact.left, contact.right)) =
      (sourceContacts patch.assembly).map (fun contact => (contact.left, contact.right)) :=
  CutPatch.Assembly.sourceContact_pairs_relabel vertex surface reading patch.assembly

end Purelib.Topology.Surface.Sewing.SewingTree.SewnPatch

end
