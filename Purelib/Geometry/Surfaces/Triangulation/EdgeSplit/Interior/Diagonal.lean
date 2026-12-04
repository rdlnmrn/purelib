module

public import Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior.Turning
import Purelib.Geometry.Surfaces.Triangulation.Turning.MetricComparison

/-! # Intrinsic signed contribution comparison across two interior diagonals -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing LinkOrder Manifold)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (manifold ofEdge orders orders_oldVertex)
open Purelib.Topology.Surface.Triangulation.Insertion (newVertex oldVertex)

variable {vertexCount sourceCount targetCount : Nat}
  {source : Stokes.Triangulation vertexCount (sourceCount + 1)}
  {target : Stokes.Triangulation vertexCount (targetCount + 1)}
  {sourceInputs : VectorData FaceData (sourceCount + 1)}
  {targetInputs : VectorData FaceData (targetCount + 1)}
  {sourceGluing : Gluing source} {targetGluing : Gluing target}
  {sourceOrders : VectorData (LinkOrder source) vertexCount}
  {targetOrders : VectorData (LinkOrder target) vertexCount}
  {sourceSurface : Manifold sourceGluing sourceOrders} {targetSurface : Manifold targetGluing targetOrders}
  {sourceOriginal : Realization sourceSurface sourceInputs} {targetOriginal : Realization targetSurface targetInputs}
  {sourceEdge : Fin source.internalEdges.length} {targetEdge : Fin target.internalEdges.length}
  {sourceRequest : Segment sourceInputs sourceSurface.incidence sourceEdge}
  {targetRequest : Segment targetInputs targetSurface.incidence targetEdge}
  {parameter : Rational}

/-- Two interior diagonal subdivisions with matching actual intrinsic triangles preserve each original contribution.

The two original manifolds and their two actual subdivision requests remain
operands. The subdivided corner bijection preserves vertex labels, cyclic
successors and the retained squared edge lengths. Original boundary
conventions are preserved. Matching subdivided stars and the two actual
interior edge split laws give every original vertex comparison. The two
appended center contributions are each zero by those same split laws.
-/
theorem diagonalContributions
    (leftSplit : Interior sourceOriginal.bank sourceSurface.incidence sourceEdge sourceRequest)
    (rightSplit : Interior targetOriginal.bank targetSurface.incidence targetEdge targetRequest)
    (leftCommon : CommonParameter sourceOriginal.bank parameter)
    (rightCommon : CommonParameter targetOriginal.bank parameter)
    (map : Corner (ofEdge sourceSurface.incidence sourceEdge) → Corner (ofEdge targetSurface.incidence targetEdge))
    (inverse : Corner (ofEdge targetSurface.incidence targetEdge) → Corner (ofEdge sourceSurface.incidence sourceEdge))
    (leftInverse : ∀ corner, inverse (map corner) = corner)
    (rightInverse : ∀ corner, map (inverse corner) = corner)
    (mapsVertex : ∀ corner, (map corner).vertex = corner.vertex)
    (mapsNext : ∀ corner, map corner.next = (map corner).next)
    (metric : ∀ corner, Realization.edgeQuadrance (leftSplit.realization sourceOriginal).bank corner =
      Realization.edgeQuadrance (rightSplit.realization targetOriginal).bank (map corner))
    (closed : ∀ vertex, (sourceOrders vertex).closed = (targetOrders vertex).closed) :
    (∀ vertex, (Expression.vertexContribution (realization := sourceOriginal.bank)
        (orders := sourceOrders) vertex).evaluate leftCommon =
      (Expression.vertexContribution (realization := targetOriginal.bank)
        (orders := targetOrders) vertex).evaluate rightCommon) ∧
    (Expression.vertexContribution (realization := (leftSplit.realization sourceOriginal).bank)
      (orders := orders sourceSurface.incidence sourceOrders sourceEdge) (newVertex vertexCount)).evaluate
      (leftSplit.commonParameter leftCommon) = Lifted.zero leftCommon.positive ∧
    (Expression.vertexContribution (realization := (rightSplit.realization targetOriginal).bank)
      (orders := orders targetSurface.incidence targetOrders targetEdge) (newVertex vertexCount)).evaluate
      (rightSplit.commonParameter rightCommon) = Lifted.zero rightCommon.positive := by
  refine ⟨?_, leftSplit.commonParameter_newVertex leftCommon, rightSplit.commonParameter_newVertex rightCommon⟩
  intro vertex
  have refinedClosed :
      ((orders sourceSurface.incidence sourceOrders sourceEdge) (oldVertex vertex)).closed =
        ((orders targetSurface.incidence targetOrders targetEdge) (oldVertex vertex)).closed := by
    rewrite [orders_oldVertex, orders_oldVertex]
    exact closed vertex
  have refined := Expression.vertexContribution_eq_of_metric
    (manifold sourceSurface sourceEdge) (manifold targetSurface targetEdge)
    (leftSplit.commonParameter leftCommon) (rightSplit.commonParameter rightCommon)
    map inverse leftInverse rightInverse mapsVertex mapsNext metric (oldVertex vertex) refinedClosed
  exact (leftSplit.commonParameter_oldVertex leftCommon vertex).symm.trans
    (refined.trans (rightSplit.commonParameter_oldVertex rightCommon vertex))

end Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior
