module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples
public import Purelib.Topology.Surface.Triangulation.Subdivision
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget

/-! # Comparing actual rational atlas observations through their common Euler count -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.PeriodSamples

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount lastVertices lastFaces : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {lastOwner : Stokes.Triangulation lastVertices lastFaces}
  {gluing : Gluing owner} {lastGluing : Gluing lastOwner}
  {orders : VectorData (LinkOrder owner) vertexCount} {lastOrders : VectorData (LinkOrder lastOwner) lastVertices}
  {surface : Manifold gluing orders} {lastSurface : Manifold lastGluing lastOrders}

/-- The retained squared-error allowance for each original participant in a two-reading comparison. -/
public abbrev comparisonRequest := Plane.Metric.Turning.Period.Budget.quarterRequest

/-- Squared error at two quarter requests pays the comparison through one common Euler characteristic. -/
private theorem compareTotals (first : PeriodSamples surface) (last : PeriodSamples lastSurface)
    (counts : owner.eulerCharacteristic = lastOwner.eulerCharacteristic) (request : Request)
    (firstPaid : (first.total - (owner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq)
    (lastPaid : (last.total - (lastOwner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq) :
    (first.total - last.total) ^ 2 < request.targetSq := by
  rw [← counts] at lastPaid
  exact Plane.Metric.Turning.Period.Budget.quarter_sq_sub_lt firstPaid lastPaid

/-- Two original metric observations on the same checked geometry agree to the original request.

Each original sample bank pays its own quarter request. The common
Euler value depends only on the original checked incidence.
-/
public theorem compareMetrics (first last : PeriodSamples surface) (request : Request)
    (firstPaid : (first.total - (owner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq)
    (lastPaid : (last.total - (owner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq) :
    (first.total - last.total) ^ 2 < request.targetSq :=
  compareTotals first last rfl request firstPaid lastPaid

/-- Original readings with a common checked subdivision agree to the original request.

The input paths establish equality of Euler characteristics using only
the original incidence and the actual midpoint or insertion choices.
Both samples keep their original curvature and boundary readings.
-/
public theorem compareRefinements (first : PeriodSamples surface) (last : PeriodSamples lastSurface)
    {commonVertices commonFaces : Nat} {common : Stokes.Triangulation commonVertices commonFaces}
    (firstPath : Subdivision owner common) (lastPath : Subdivision lastOwner common) (request : Request)
    (firstPaid : (first.total - (owner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq)
    (lastPaid : (last.total - (lastOwner.eulerCharacteristic : Rational)) ^ 2 < (comparisonRequest request).targetSq) :
    (first.total - last.total) ^ 2 < request.targetSq :=
  compareTotals first last (Subdivision.euler_eq_of_common firstPath lastPath) request firstPaid lastPaid

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.PeriodSamples
