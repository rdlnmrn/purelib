module

public import Purelib.Geometry.Surfaces.Triangulation.Spatial
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Preparing a spatial realization from original surface inputs

The topology check precedes spatial chart preparation. Its original diagnostic
is retained on failure; on success the original chart bank and metric
realization share the same original surface and position bank.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Spatial

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- The original topology and spatial inputs produce a realization or their first actual diagnostic. -/
inductive SurfacePreparation (gluing : Surface.Triangulation.Gluing owner)
    (orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount) where
  /-- The checked original surface and its original chart bank retain the derived realization. -/
  | realization (surface : Surface.Triangulation.Manifold gluing orders) (charts : Charts owner positions)
      (value : Realization surface (inputs charts)) (value_eq : value = Realization.ofSpatial surface positions charts)
  /-- The topology check retains its original rejected incidence result. -/
  | incidence (result : Surface.Triangulation.Preparation gluing) (violation : result.Rejected)
  /-- The topology check retains its original rejected vertex-link result. -/
  | link (incidence : Surface.Triangulation.Incidence gluing) (vertex : Fin vertexCount)
      (result : Surface.Triangulation.VertexLink.Preparation incidence vertex (orders vertex))
      (violation : result.Rejected)
  /-- The spatial check identifies an original face whose two original edges have zero cross product. -/
  | degenerate (surface : Surface.Triangulation.Manifold gluing orders) (index : Fin faceCount)
      (violation : Vector3.cross (firstEdge owner positions index) (secondEdge owner positions index) = ⟨0, 0, 0⟩)

constructive_injectivity SurfacePreparation

namespace SurfacePreparation

variable {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {positions : VectorData (Vector3 Rational) vertexCount}

/-- The original topology and spatial checks returned a realization. -/
@[expose] def Accepted : SurfacePreparation gluing orders positions → Prop
  | .realization _ _ _ _ => True
  | _ => False

/-- Read the original checked surface from a successful preparation. -/
theorem surface (result : SurfacePreparation gluing orders positions) (accepted : result.Accepted) :
    Surface.Triangulation.Manifold gluing orders :=
  match result with
  | .realization surface _ _ _ => surface
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .degenerate _ _ _ => False.elim accepted

/-- Read the original spatial chart bank from a successful preparation. -/
@[expose] def charts (result : SurfacePreparation gluing orders positions) (accepted : result.Accepted) :
    Charts owner positions :=
  match result with
  | .realization _ charts _ _ => charts
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .degenerate _ _ _ => False.elim accepted

/-- Read the retained realization over the same checked surface and chart bank. -/
@[expose] def value (result : SurfacePreparation gluing orders positions) (accepted : result.Accepted) :
    Realization (result.surface accepted) (inputs (result.charts accepted)) :=
  match result with
  | .realization _ _ value _ => value
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .degenerate _ _ _ => False.elim accepted

/-- The retained realization is built from those same original charts and surface. -/
theorem value_eq (result : SurfacePreparation gluing orders positions) (accepted : result.Accepted) :
    result.value accepted = Realization.ofSpatial (result.surface accepted) positions (result.charts accepted) := by
  cases result with
  | realization _ _ _ same => exact same
  | incidence _ _ => exact False.elim accepted
  | link _ _ _ _ => exact False.elim accepted
  | degenerate _ _ _ => exact False.elim accepted

end SurfacePreparation

/-- Check the original topology and positions, retaining each successful result for realization.

The topology and spatial procedures each run once. A successful chart bank
is used directly to construct the metric faces and derive seam matching from
the checked original incidence.
-/
@[expose] def prepareSurface (gluing : Surface.Triangulation.Gluing owner)
    (orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount) : SurfacePreparation gluing orders positions :=
  match Surface.Triangulation.Manifold.prepare gluing orders with
  | .incidence result violation => .incidence result violation
  | .link incidence vertex result violation => .link incidence vertex result violation
  | .surface surface =>
    match prepare owner positions with
    | .degenerate index violation => .degenerate surface index violation
    | .charts charts => .realization surface charts (Realization.ofSpatial surface positions charts) rfl

/-- Valid topology and noncollinear original spatial faces make the preparation succeed.

The conclusion concerns the result of the original procedure. Its topology
and chart checks are not replaced by separate constructed caches.
-/
theorem prepareSurface_accepted (gluing : Surface.Triangulation.Gluing owner)
    (orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount)
    (surface : Surface.Triangulation.Manifold gluing orders)
    (noncollinear : ∀ index, Vector3.cross (firstEdge owner positions index)
      (secondEdge owner positions index) ≠ ⟨0, 0, 0⟩) :
    (prepareSurface gluing orders positions).Accepted := by
  unfold prepareSurface
  rewrite [Surface.Triangulation.Manifold.prepare_of_manifold surface]
  cases prepare owner positions with
  | charts charts => exact True.intro
  | degenerate index violation => exact False.elim (noncollinear index violation)

end Purelib.Geometry.Surfaces.Triangulation.Spatial
