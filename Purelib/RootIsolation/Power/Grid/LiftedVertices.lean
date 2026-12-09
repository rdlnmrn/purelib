module

public import Purelib.RootIsolation.Power.Grid.EdgeBank
public import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Chain.PathBoundary

/-!
# Indexed actual power-root lifts of retained grid vertices and edges

The original coordinate bank is reused unchanged. Positive-count product
indices retain its exact base coordinate and the original power-frame
label. Actual edge lifts read the cached endpoint matching, and a reversed
edge reads the same stored path's inverse map.
-/

public section

namespace Purelib.RootIsolation.Power.Grid

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}

/-- The same original nominal coordinate bank used by the retained grid's lifted vertex indices. -/
abbrev VertexBank (grid : ClearGrid polynomial ambient) := SquareRoot.Grid.LiftedVertices.VertexBank grid

namespace FrameBank

/-- Read the actual cached power-root occurrence at the original coordinate and label of a lifted vertex index. -/
@[expose] def vertexOwner (frames : FrameBank grid degree) (vertices : VertexBank grid)
    (index : Fin (vertices.liftedCount degree)) : Occurrence (polynomial.eval (vertices.liftedCoordinate degree index))
      degree :=
  let point := vertices.liftedCoordinate degree index
  let member := vertices.liftedCoordinate_onGrid degree index
  (frames.rootFrame point member).owners (vertices.liftedSheet degree index)

/-- The lifted vertex occurrence is exactly the same cached frame's original bounded sheet occurrence. -/
theorem vertexOwner_eq (frames : FrameBank grid degree) (vertices : VertexBank grid)
    (index : Fin (vertices.liftedCount degree)) :
    frames.vertexOwner vertices index =
      (frames.rootFrame (vertices.liftedCoordinate degree index)
        (vertices.liftedCoordinate_onGrid degree index)).owners (vertices.liftedSheet degree index) := rfl

end FrameBank

namespace EdgeBank

variable {frames : FrameBank grid degree}

namespace Connection

/-- Index the same retained actual edge connection at its original source label and stored transported target label. -/
@[expose] def indexedEdge {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish)
    (vertices : VertexBank grid) (first : FromStates.ContainsVertex grid start)
    (last : FromStates.ContainsVertex grid finish) (sheet : Fin degree.value) :
    OrientedEdge (vertices.liftedCount degree) :=
  ⟨vertices.liftedIndex degree start first sheet,
    vertices.liftedIndex degree finish last (connection.matching.forward sheet)⟩

/-- Reversing the same stored path reverses its indexed lift at the actual transported sheet label. -/
theorem indexedEdge_reverse {start finish : Gaussian.Basic.Canonical} (connection : Connection frames start finish)
    (vertices : VertexBank grid) (first : FromStates.ContainsVertex grid start)
    (last : FromStates.ContainsVertex grid finish) (sheet : Fin degree.value) :
    connection.reverse.indexedEdge vertices last first (connection.matching.forward sheet) =
      (connection.indexedEdge vertices first last sheet).reverse := by
  unfold indexedEdge
  rewrite [connection.reverse_forward, connection.matching.backward_forward]
  rfl

end Connection

/-- Index an original grid edge using the same cached actual connection and both original endpoint witnesses. -/
@[expose] def indexedEdge (bank : EdgeBank frames) (vertices : VertexBank grid)
    {start finish : Gaussian.Basic.Canonical} (edge : Walks.Edge grid start finish) (sheet : Fin degree.value) :
    OrientedEdge (vertices.liftedCount degree) :=
  (bank.edge edge).indexedEdge vertices edge.vertices.1 edge.vertices.2 sheet

/-- A reverse grid query gives the exact reversed indexed lift on the original transported sheet. -/
theorem indexedEdge_reverse (bank : EdgeBank frames) (vertices : VertexBank grid)
    {start finish : Gaussian.Basic.Canonical} (edge : Walks.Edge grid start finish) (sheet : Fin degree.value) :
    bank.indexedEdge vertices (.reverse edge) ((bank.edge edge).matching.forward sheet) =
      (bank.indexedEdge vertices edge sheet).reverse :=
  (bank.edge edge).indexedEdge_reverse vertices edge.vertices.1 edge.vertices.2 sheet

/-- List the original walk's indexed lifts in order, passing each actual transported label to the retained tail.

Each head connection is looked up once. Its same cached matching supplies
both the indexed endpoint and the starting label of the recursive tail.
-/
@[expose] def indexedEdges (bank : EdgeBank frames) (vertices : VertexBank grid) :
    {start finish : Gaussian.Basic.Canonical} → Walks.Walk grid start finish → Fin degree.value →
      List (OrientedEdge (vertices.liftedCount degree))
  | _, _, .nil _, _ => []
  | _, _, .cons edge remaining, sheet =>
      let connection := bank.edge edge
      connection.indexedEdge vertices edge.vertices.1 edge.vertices.2 sheet ::
        bank.indexedEdges vertices remaining (connection.matching.forward sheet)

/-- Each original walk edge contributes exactly one actual indexed lift. -/
theorem indexedEdges_length (bank : EdgeBank frames) (vertices : VertexBank grid) :
    {start finish : Gaussian.Basic.Canonical} → (walk : Walks.Walk grid start finish) → (sheet : Fin degree.value) →
      (bank.indexedEdges vertices walk sheet).length = walk.edgeCount
  | _, _, .nil _, _ => rfl
  | _, _, .cons edge remaining, sheet =>
      congrArg Nat.succ (bank.indexedEdges_length vertices remaining ((bank.edge edge).matching.forward sheet))

/-- The actual indexed lift preserves the original endpoints and complete cached walk transport. -/
theorem indexedEdges_endpoints (bank : EdgeBank frames) (vertices : VertexBank grid) :
    {start finish : Gaussian.Basic.Canonical} → (walk : Walks.Walk grid start finish) →
    (first : FromStates.ContainsVertex grid start) → (last : FromStates.ContainsVertex grid finish) →
    (sheet : Fin degree.value) →
    PathEndpoints OrientedEdge.start OrientedEdge.finish (bank.indexedEdges vertices walk sheet)
      (vertices.liftedIndex degree start first sheet)
      (vertices.liftedIndex degree finish last ((bank.along walk).forward sheet))
  | _, _, .nil _, _, _, _ => .nil _
  | _, _, .cons edge remaining, _, last, sheet =>
      .cons (bank.indexedEdges_endpoints vertices remaining edge.vertices.2 last
        ((bank.edge edge).matching.forward sheet))

end EdgeBank

end Purelib.RootIsolation.Power.Grid
