module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Face.Spatial
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original spatial coordinate banks as metric surfaces

The original global vertices determine every face's two spatial edges. A
retained dependent chart bank keeps those exact edges as indices. Face
preparation materializes its original outcomes once, and original paired-edge
endpoint laws derive seam agreement from the actual global displacement
readbacks. No supplied seam or triangle-angle equality is needed.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {positions : VectorData (Vector3 Rational) vertexCount}

namespace Spatial

/-- The stored face chart family retains every original face and its original global spatial edge pair. -/
abbrev Charts (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) :=
  DependentVector (fun index => Chart (firstEdge owner positions index) (secondEdge owner positions index))

set_option genInjectivity false in
/-- An ordered finite bank of spatial edges either has all its charts or an indexed degenerate pair. -/
inductive ChartPreparation {size : Nat} (first second : Fin size → Vector3 Rational) where
  /-- Each chart is retained at its original index. -/
  | charts (charts : DependentVector (fun index => Chart (first index) (second index)))
  /-- The indicated original edge pair has zero cross product. -/
  | degenerate (index : Fin size) (violation : Vector3.cross (first index) (second index) = ⟨0, 0, 0⟩)

constructive_injectivity ChartPreparation

/-- Prepare spatial charts in increasing index order, retaining each successful chart once.

The first degenerate pair stops the traversal. The empty bank succeeds with
the empty dependent spine; no edge or chart is computed for it. -/
@[expose] def prepareCharts : {size : Nat} → (first second : Fin size → Vector3 Rational) →
    ChartPreparation first second
  | 0, _, _ => .charts .nil
  | _ + 1, first, second =>
    match Chart.prepare (first 0) (second 0) with
    | .degenerate violation => .degenerate 0 violation
    | .regular chart =>
      match prepareCharts (fun index => first index.succ) (fun index => second index.succ) with
      | .charts tail => .charts (.cons chart tail)
      | .degenerate index violation => .degenerate index.succ violation

/-- Prepare every original face from the original global position bank. -/
@[expose] def prepare (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) :
    ChartPreparation (firstEdge owner positions) (secondEdge owner positions) :=
  prepareCharts (firstEdge owner positions) (secondEdge owner positions)

/-- Materialize the same retained spatial charts as original intrinsic face inputs once. -/
@[expose] def inputs (charts : Charts owner positions) : VectorData FaceData faceCount :=
  vectorOfFn fun index => FaceData.ofSpatial (charts.get index)

/-- Every retained original face input reads its same stored original spatial chart. -/
theorem inputs_eq (charts : Charts owner positions) (index : Fin faceCount) :
    inputs charts index = FaceData.ofSpatial (charts.get index) :=
  vectorOfFn_apply (fun index => FaceData.ofSpatial (charts.get index)) index

/-- Each original spatial input keeps the positivity of its same retained chart form. -/
theorem positive (charts : Charts owner positions) (index : Fin faceCount) : (inputs charts index).form.Positive := by
  rewrite [inputs_eq]
  exact (charts.get index).positive

/-- Each original spatial input has its actual positively oriented ordered unit coordinate bank. -/
theorem oriented (charts : Charts owner positions) (index : Fin faceCount) : 0 < (inputs charts index).area := by
  rewrite [inputs_eq]
  exact FaceData.ofSpatial_oriented (charts.get index)

/-- The original face procedure succeeds from its retained spatial metric and actual unit-coordinate orientation. -/
theorem admitted (charts : Charts owner positions) (index : Fin faceCount) :
    (Face.prepare owner index (inputs charts index)).Accepted := by
  rewrite [Face.prepare_of_conditions (positive charts index) (oriented charts index)]
  exact True.intro

/-- Materialize the same original admitted face outcomes once from the retained spatial chart bank. -/
@[expose] def faceBank (charts : Charts owner positions) : FaceBank owner (inputs charts) :=
  FaceBank.ofConditions owner (inputs charts) (admitted charts)

/-- Each actual cached face quadrance reads the same original spatial edge endpoints at every original position. -/
theorem faceBank_quadrance (charts : Charts owner positions) (index : Fin faceCount) (position : Fin 3) :
    ((faceBank charts).get index).quadrances position =
      (edge positions (⟨index, position⟩ : Corner owner)).quadrance := by
  let triangle := Dissection.ofVertices (inputs charts index).form (positive charts index)
    ((inputs charts index).points 0) ((inputs charts index).points 1) ((inputs charts index).points 2)
    (oriented charts index)
  let prepared := Face.ofTriangle (owner := owner) (index := index)
    (positive charts index) (oriented charts index) triangle
  have retained := congrArg (fun face : Face owner index (inputs charts index) => face.quadrances position)
    ((faceBank charts).get_of_prepared index prepared
      (Face.prepare_of_conditions (positive charts index) (oriented charts index)))
  exact retained.trans ((prepared.quadrance_eq position).trans
    (FaceData.ofSpatial_quadrance owner positions index (charts.get index) (inputs_eq charts index) triangle position))

/-- Original paired endpoints derive seam equality between the same retained spatial face quadrance caches. -/
theorem matched {gluing : Surface.Triangulation.Gluing owner}
    {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
    (surface : Surface.Triangulation.Manifold gluing orders) (charts : Charts owner positions)
    (index : Fin owner.internalEdges.length) : Realization.MatchedEdge surface (faceBank charts) index := by
  unfold Realization.MatchedEdge Realization.edgeQuadrance
  rewrite [faceBank_quadrance, faceBank_quadrance]
  have reversed := surface.incidence.mate_edge _ _ (surface.incidence.mate_internal_corner index false)
  have startEq := congrArg Stokes.OrientedEdge.start reversed
  have finishEq := congrArg Stokes.OrientedEdge.finish reversed
  change (surface.incidence.corner (.interior index true)).vertex =
    (surface.incidence.corner (.interior index false)).next.vertex at startEq
  change (surface.incidence.corner (.interior index true)).next.vertex =
    (surface.incidence.corner (.interior index false)).vertex at finishEq
  unfold edge
  rewrite [startEq, finishEq]
  exact Vector3.quadrance_displacement_comm _ _

end Spatial

namespace Realization

variable {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}

/-- Construct the same original metric surface from its retained global positions and original positive spatial charts.

The face outcomes are computed once. Actual original paired endpoints derive
all seam equalities from those exact cached quadrances. -/
@[expose] def ofSpatial (surface : Surface.Triangulation.Manifold gluing orders)
    (positions : VectorData (Vector3 Rational) vertexCount) (charts : Spatial.Charts owner positions) :
    Realization surface (Spatial.inputs charts) :=
  ofBank (Spatial.faceBank charts) (Spatial.matched surface charts)

/-- Every original spatial realization edge reads its actual global endpoint quadrance from the retained face cache. -/
theorem ofSpatial_quadrance (surface : Surface.Triangulation.Manifold gluing orders)
    (positions : VectorData (Vector3 Rational) vertexCount) (charts : Spatial.Charts owner positions)
    (index : Fin faceCount) (position : Fin 3) :
    ((ofSpatial surface positions charts).face index).quadrances position =
      (Spatial.edge positions (⟨index, position⟩ : Corner owner)).quadrance :=
  Spatial.faceBank_quadrance charts index position

/-- The original executable metric procedure returns this same retained spatial realization and derived seam checks. -/
theorem prepare_of_spatial (surface : Surface.Triangulation.Manifold gluing orders)
    (positions : VectorData (Vector3 Rational) vertexCount) (charts : Spatial.Charts owner positions) :
    prepare surface (Spatial.inputs charts) = .realization (ofSpatial surface positions charts) :=
  prepare_of_conditions (Spatial.admitted charts) (Spatial.matched surface charts)

end Realization

end Purelib.Geometry.Surfaces.Triangulation
