module

public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed
import Purelib.Topology.Surface.Cut.BoundaryVertices
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Topology.Surface.Sewing.SewingConnected

/-! # Exact face count and used-vertex coverage of the closed cut word -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Surface.Cut.BoundaryVertices.SewingForest.SinglePolygon (boundary_projection_mem_iff)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {forest : SewingForest faces} {polygon : SewingForest.SinglePolygon forest}

/-- The word of the original sole polygon has two more sides than original faces. -/
theorem letters_length_eq_faces (retained : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary) :
    retained.word.letters.length = faceCount + 2 :=
  retained.letters_length.trans polygon.boundaryCount

/-- Projected starts of the actual word entries cover exactly the vertices used by its original faces.

Both sides read the same retained polygon. The alphabet restores its
ordered cut boundary before projecting any vertex labels.
-/
theorem vertex_mem_iff (retained : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (vertex : Fin vertexCount) :
    vertex ∈ ((retained.word.alphabet.entries.map CutWordEntry.edge).map
      OrientedEdge.start).map polygon.patch.cut.vertexLabels ↔
    ∃ index, OrientedTriangle.ContainsVertex (faces index) vertex := by
  rw [retained.word.alphabet.edges_eq]
  exact boundary_projection_mem_iff polygon vertex

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

end
