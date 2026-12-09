module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Topology.Surface.Boundary.BoundaryCaps

/-!
# Indexed attachments on retained boundary words

An attachment retains original source faces, the actual cap faces, and
all remaining signed boundary occurrences in a common vertex bank.
Its incidence is independent of any coordinate chart or fan realization.
-/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

set_option genInjectivity false in
/-- Retain an indexed source mesh and cap faces on its selected boundary words.

The same source mesh and vertex inclusion identify every retained source
face. The cap incidence reverses precisely the selected words, retaining
all occurrence multiplicities. The remaining words and complete indexed
face bank are saved independently of any particular coordinate chart.
-/
structure Attachment {original sourceFaceCount : Nat}
    (source : Stokes.Triangulation original sourceFaceCount)
    (vertexBound : List (List (Stokes.OrientedEdge original)) → Nat)
    (vertex : (words : List (List (Stokes.OrientedEdge original))) →
      Fin original → Fin (vertexBound words))
    (selected remaining : List (List (Stokes.OrientedEdge original))) where
  /-- The actual selected source words, cached in their original order. -/
  words : List (List (Stokes.OrientedEdge original))
  /-- The cached words retain the supplied original source occurrences. -/
  words_eq : words = selected
  /-- The retained cap triangles in the common indexed vertex bank. -/
  caps : List (Stokes.OrientedTriangle (vertexBound words))
  /-- Original cap incidence reverses the selected boundary words exactly.

  The existential is only a proposition. No executable internal-edge bank
  is extracted from it or computed by a consumer.
  -/
  caps_incidence : ∃ internal : List (Stokes.OrientedEdge (vertexBound words)),
    Stokes.EdgeReordering (caps.flatMap Stokes.OrientedTriangle.boundary)
      (((words.flatten.map (VertexSewing.OrientedEdge.map (vertex words))).reverse.map
        Stokes.OrientedEdge.reverse) ++ Stokes.pairedEdgeOccurrences internal)
  /-- The original source faces followed by these same retained caps. -/
  triangles : List (Stokes.OrientedTriangle (vertexBound words))
  /-- The complete list preserves the original source and cap face order. -/
  triangles_eq : triangles = (List.ofFn source.faces).map
    (VertexSewing.OrientedTriangle.map (vertex words)) ++ caps
  /-- The remaining source boundary words in the common vertex bank. -/
  holes : List (Stokes.OrientedEdge (vertexBound words))
  /-- The residual cache retains the original remaining signed occurrences. -/
  holes_eq : holes = remaining.flatten.map (VertexSewing.OrientedEdge.map (vertex words))
  /-- The actual saved complete face table and original mesh incidence. -/
  indexed : BoundaryCaps.Indexed triangles

constructive_injectivity Attachment

namespace Attachment

/-- Retain a supplied cap mesh and complete indexed attachment without replay.

The cap's original boundary and face readbacks prove its intrinsic
incidence. The complete Indexed value is consumed directly; no fan,
face cancellation, sewing search or coordinate constructor is called.
Production clients derive the two readbacks from their retained meshes.
-/
def ofRetained {original target sourceFaceCount capFaceCount : Nat}
    (source : Stokes.Triangulation original sourceFaceCount)
    (vertex : Fin original → Fin target)
    (selected remaining : List (List (Stokes.OrientedEdge original)))
    (caps : List (Stokes.OrientedTriangle target))
    (capMesh : Stokes.Triangulation target capFaceCount)
    (cap_faces : List.ofFn capMesh.faces = caps)
    (cap_boundary : capMesh.boundary =
      ((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
        Stokes.OrientedEdge.reverse))
    (triangles : List (Stokes.OrientedTriangle target))
    (triangles_eq : triangles = (List.ofFn source.faces).map
      (VertexSewing.OrientedTriangle.map vertex) ++ caps)
    (holes : List (Stokes.OrientedEdge target))
    (holes_eq : holes = remaining.flatten.map (VertexSewing.OrientedEdge.map vertex))
    (indexed : BoundaryCaps.Indexed triangles) :
    Attachment source (fun _ => target) (fun _ => vertex) selected remaining := by
  have faceEdges : Stokes.triangleEdgeOccurrences capMesh.faces =
      caps.flatMap Stokes.OrientedTriangle.boundary :=
    congrArg (fun faces : List (Stokes.OrientedTriangle target) =>
      faces.flatMap Stokes.OrientedTriangle.boundary) cap_faces
  have boundaryEdges : capMesh.boundary ++ Stokes.pairedEdgeOccurrences capMesh.internalEdges =
      ((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
        Stokes.OrientedEdge.reverse) ++ Stokes.pairedEdgeOccurrences capMesh.internalEdges :=
    congrArg (fun boundary => boundary ++ Stokes.pairedEdgeOccurrences capMesh.internalEdges) cap_boundary
  have incidence : Stokes.EdgeReordering (caps.flatMap Stokes.OrientedTriangle.boundary)
      (((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
        Stokes.OrientedEdge.reverse) ++ Stokes.pairedEdgeOccurrences capMesh.internalEdges) :=
    Eq.mp (congrArg₂ Stokes.EdgeReordering faceEdges boundaryEdges) capMesh.incidence
  exact ⟨selected, rfl, caps, ⟨capMesh.internalEdges, incidence⟩,
    triangles, triangles_eq, holes, holes_eq, indexed⟩

section

variable {original target sourceFaceCount capFaceCount : Nat}
  (source : Stokes.Triangulation original sourceFaceCount)
  (vertex : Fin original → Fin target)
  (selected remaining : List (List (Stokes.OrientedEdge original)))
  (caps : List (Stokes.OrientedTriangle target))
  (capMesh : Stokes.Triangulation target capFaceCount)
  (cap_faces : List.ofFn capMesh.faces = caps)
  (cap_boundary : capMesh.boundary =
    ((selected.flatten.map (VertexSewing.OrientedEdge.map vertex)).reverse.map
      Stokes.OrientedEdge.reverse))
  (triangles : List (Stokes.OrientedTriangle target))
  (triangles_eq : triangles = (List.ofFn source.faces).map
    (VertexSewing.OrientedTriangle.map vertex) ++ caps)
  (holes : List (Stokes.OrientedEdge target))
  (holes_eq : holes = remaining.flatten.map (VertexSewing.OrientedEdge.map vertex))
  (indexed : BoundaryCaps.Indexed triangles)

/-- The retained-mesh constructor saves precisely the supplied cap list. -/
theorem ofRetained_caps :
    (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).caps = caps := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor saves precisely the supplied complete face list. -/
theorem ofRetained_triangles :
    (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).triangles = triangles := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor saves precisely the supplied residual word. -/
theorem ofRetained_holes :
    (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).holes = holes := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor preserves the complete supplied Indexed value.

Heterogeneous equality changes only the displayed triangle-list index;
the saved structural vector, triangulation and proofs are unchanged.
-/
theorem ofRetained_indexed :
    HEq (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).indexed indexed := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor preserves the actual supplied face-vector spine. -/
theorem ofRetained_faces :
    HEq (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).indexed.faces indexed.faces := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor preserves the actual supplied triangulation. -/
theorem ofRetained_mesh :
    HEq (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).indexed.triangulation indexed.triangulation := by
  unfold ofRetained
  rfl

/-- The retained-mesh constructor preserves the supplied indexed boundary word. -/
theorem ofRetained_boundary :
    (ofRetained source vertex selected remaining caps capMesh cap_faces cap_boundary
      triangles triangles_eq holes holes_eq indexed).indexed.triangulation.boundary =
        indexed.triangulation.boundary := by
  unfold ofRetained
  rfl

end

end Attachment

end Purelib.Topology.Surface.Boundary.BoundaryCaps
