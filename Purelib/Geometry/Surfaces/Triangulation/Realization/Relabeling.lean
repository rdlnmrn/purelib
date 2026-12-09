module

public import Purelib.Geometry.Surfaces.Triangulation.FaceBank
public import Purelib.Topology.Surface.Triangulation.Relabeling
import Purelib.Data.List.Map

/-!
# Relabeling original intrinsic metric caches

Topology relabeling changes original endpoint labels and preserves all
original face/cell occurrences. The target metric bank adopts the source
faces through their certified original-parent maps, executing the same
triangle, direction and quadrance caches. Seam agreement is transported
through the actual original corner/slot maps, without preparing faces again.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner Slot Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List

variable {vertexCount targetVertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {inputs : VectorData FaceData faceCount}

namespace FaceBank

/-- Adopt the exact original face caches at the same original face positions under an explicit vertex relabeling. -/
@[expose] def relabel (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount) :
    FaceBank (owner.mapVertices vertices.forward) inputs :=
  ofFaces (fun index =>
    Face.reindex (owner.mapVertices vertices.forward) index vertices.forward rfl (original.get index))

/-- Every target bank lookup executes the exact source face caches through their actual original-parent transport. -/
theorem relabel_get (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin faceCount) :
    (original.relabel vertices).get index =
      Face.reindex (owner.mapVertices vertices.forward) index vertices.forward rfl (original.get index) :=
  ofFaces_get _ index

/-- Every target face retains the entire same original triangle dissection cache. -/
theorem relabel_triangle (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin faceCount) : ((original.relabel vertices).get index).triangle = (original.get index).triangle := by
  rewrite [relabel_get]
  rfl

/-- Every target face retains its exact original materialized normalized direction bank. -/
theorem relabel_directions (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin faceCount) : ((original.relabel vertices).get index).directions = (original.get index).directions := by
  rewrite [relabel_get]
  rfl

/-- Every target face retains its entire same original quadrance bank, not a recomputed equal bank. -/
theorem relabel_quadrances (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin faceCount) : ((original.relabel vertices).get index).quadrances = (original.get index).quadrances := by
  rewrite [relabel_get]
  rfl

end FaceBank

namespace Realization

variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders}

/-- The same actual original corner occurrence reads its exact original retained quadrance after relabeling. -/
theorem edgeQuadrance_relabel (original : FaceBank owner inputs) (vertices : Bijection vertexCount targetVertexCount)
    (corner : Corner owner) :
    edgeQuadrance (original.relabel vertices) (corner.map vertices.forward) = edgeQuadrance original corner := by
  unfold edgeQuadrance
  change ((original.relabel vertices).get corner.face).quadrances corner.position = _
  rewrite [FaceBank.relabel_quadrances]
  rfl

/-- Each actual relabeled slot reads the same original cached quadrance at its same original face-corner occurrence. -/
theorem edgeQuadrance_relabel_slot (original : FaceBank owner inputs)
    (surface : Manifold gluing orders) (vertices : Bijection vertexCount targetVertexCount) (slot : Slot owner) :
    edgeQuadrance (original.relabel vertices) ((surface.relabel vertices).incidence.corner
      (slot.map vertices.forward)) = edgeQuadrance original (surface.incidence.corner slot) := by
  rewrite [Incidence.relabel_corner surface.incidence vertices slot]
  exact edgeQuadrance_relabel original vertices (surface.incidence.corner slot)

/-- Every actual target paired cell derives its quadrance match from that same original retained cell's match. -/
theorem matched_relabel (original : Realization surface inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin (owner.mapVertices vertices.forward).internalEdges.length) :
    MatchedEdge (surface.relabel vertices) (original.bank.relabel vertices) index := by
  let sourceIndex : Fin owner.internalEdges.length := ⟨index.val, by
    have bound := index.isLt
    change index.val < (owner.internalEdges.map (Stokes.OrientedEdge.map vertices.forward)).length at bound
    rewrite [Map.length_map] at bound
    exact bound⟩
  have first := edgeQuadrance_relabel_slot original.bank surface vertices (.interior sourceIndex false)
  have last := edgeQuadrance_relabel_slot original.bank surface vertices (.interior sourceIndex true)
  exact first.trans ((original.matched sourceIndex).trans last.symm)

/-- Relabel the whole original metric realization by adopting its exact existing face caches and paired-cell matches.

The target surface is the actual original topology transport. Its metric bank
executes the original triangle/direction/quadrance records through the same
original face positions. The face procedure agreement is derived by the
existing cache uniqueness law, rather than by running preparation again.
-/
@[expose] def relabel (original : Realization surface inputs) (vertices : Bijection vertexCount targetVertexCount) :
    Realization (surface.relabel vertices) inputs :=
  ofBank (original.bank.relabel vertices) (matched_relabel original vertices)

/-- The whole target realization retains the exact adopted source-face bank. -/
theorem relabel_bank (original : Realization surface inputs) (vertices : Bijection vertexCount targetVertexCount) :
    (original.relabel vertices).bank = original.bank.relabel vertices := rfl

/-- Every whole-target face lookup executes the source face through its certified original-parent transport. -/
theorem relabel_face (original : Realization surface inputs) (vertices : Bijection vertexCount targetVertexCount)
    (index : Fin faceCount) :
    (original.relabel vertices).face index =
      Face.reindex (owner.mapVertices vertices.forward) index vertices.forward rfl (original.face index) :=
  FaceBank.relabel_get original.bank vertices index

end Realization

end Purelib.Geometry.Surfaces.Triangulation
