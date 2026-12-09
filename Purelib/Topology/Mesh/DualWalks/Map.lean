module

public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.List.Map

/-!
# Relabeling retained dual walks

Original face positions and shared oriented edges transport through supplied
face readbacks. A connection transports to an entire target bank when the
original finite face positions are related by an explicit bijection.
-/

public section

namespace Purelib.Topology.Mesh.DualWalks

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
variable {faces : Fin faceCount → OrientedTriangle vertexCount}

namespace DualWalk

/-- Transport a retained dual walk through original vertex and face readbacks.

Each original shared edge keeps its orientation and its two retained face
occurrences after relabeling. The face-index map need not cover the target
bank because the resulting walk retains only its original endpoints.
-/
@[expose] def map {first last : Fin faceCount} (path : DualWalk faces first last)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount)
    (index : Fin faceCount → Fin targetFaceCount)
    (equations : ∀ old, targetFaces (index old) = VertexSewing.OrientedTriangle.map vertex (faces old)) :
    DualWalk targetFaces (index first) (index last) :=
  match path with
  | nil source => .nil (index source)
  | @cons _ _ _ first next _ edge firstMember nextMember tail =>
      .cons (VertexSewing.OrientedEdge.map vertex edge)
        (by
          rewrite [equations first, VertexSewing.OrientedTriangle.boundary_map]
          exact Map.mem_map_of_mem firstMember)
        (by
          change VertexSewing.OrientedEdge.map vertex edge.reverse ∈ (targetFaces (index next)).boundary
          rewrite [equations next, VertexSewing.OrientedTriangle.boundary_map]
          exact Map.mem_map_of_mem nextMember)
        (tail.map targetFaces vertex index equations)

/-- Relabeling reads the same original face word through the supplied index map. -/
theorem faceIndices_map {first last : Fin faceCount} (path : DualWalk faces first last)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount)
    (index : Fin faceCount → Fin targetFaceCount)
    (equations : ∀ old, targetFaces (index old) = VertexSewing.OrientedTriangle.map vertex (faces old)) :
    (path.map targetFaces vertex index equations).faceIndices = path.faceIndices.map index := by
  induction path with
  | nil source => rfl
  | @cons first _ _ _ _ _ tail previous =>
      change index first :: (tail.map targetFaces vertex index equations).faceIndices =
        index first :: tail.faceIndices.map index
      exact congrArg (List.cons (index first)) previous

end DualWalk

namespace DualConnection

/-- Transport a connection through an explicit bijection of its original face bank.

The same root and original root walks are relabeled. The retained inverse
supplies each target face's original index, and its scalar inverse law
identifies the target endpoint without searching or reconstructing faces.
-/
def map (connection : DualConnection faces)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount)
    (matching : Bijection faceCount targetFaceCount)
    (equations : ∀ old,
      targetFaces (matching.forward old) = VertexSewing.OrientedTriangle.map vertex (faces old)) :
    DualConnection targetFaces :=
  { root := matching.forward connection.root
    paths := fun target =>
      (matching.forward_backward target) ▸
        ((connection.paths (matching.backward target)).map targetFaces vertex matching.forward equations) }

/-- A transported connection retains the image of its same original root. -/
theorem map_root (connection : DualConnection faces)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount)
    (matching : Bijection faceCount targetFaceCount)
    (equations : ∀ old,
      targetFaces (matching.forward old) = VertexSewing.OrientedTriangle.map vertex (faces old)) :
    (connection.map targetFaces vertex matching equations).root = matching.forward connection.root := by
  unfold map
  rfl

end DualConnection

end Purelib.Topology.Mesh.DualWalks
