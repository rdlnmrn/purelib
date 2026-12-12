module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Integration.Rectangular.RectangularSheetGauge

import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Topology.Grid.Signs
import Purelib.Curves.Hyperelliptic.Paths.RectangularTraceMagnitude
public import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
public import Purelib.Integration.Readings.RectangularSeamBounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Integration.InverseModel.RectangularInverseModels
import Mathlib.Order.Basic

open Purelib.Integration.Periods
open Purelib.Integration.Rectangular

open Purelib.Data.Rat

@[expose] public section

/-! Centered paired traces read the supplied shared mesh banks directly. -/
namespace Purelib.Curves.Hyperelliptic.Paths.RectangularCenteredTrace
open Purelib.Approximation.InverseRootPolynomial (Polynomial Box)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (RegionClearance PrimitiveOverlapBounds)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry Bank Transitions)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveGluing (PrimitiveAnchors)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (ModelTriangle OwnedTriangulation)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives (SharedPrimitiveValues)
open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)

variable {polynomial firstNumerator secondNumerator : Polynomial} {ambient : Box}
  {clearance : RegionClearance polynomial ambient}
  {firstBounds : PrimitiveOverlapBounds clearance firstNumerator}
  {secondBounds : PrimitiveOverlapBounds clearance secondNumerator}
  {columns rows : Nat} {firstTarget secondTarget : Purelib.Data.Rat.Fraction.Rational}
  {geometry : Geometry columns rows} {bank : Bank polynomial geometry}
  (firstRequest : GridPrimitiveAccuracy firstBounds columns firstTarget)
  (secondRequest : GridPrimitiveAccuracy secondBounds columns secondTarget)
  {firstTransitions : Transitions (bank.refine firstRequest.index)}
  {secondTransitions : Transitions (bank.refine secondRequest.index)}
  {firstGauge : Purelib.Topology.Grid.Signs.Gauge firstTransitions.flatGrid}
  {secondGauge : Purelib.Topology.Grid.Signs.Gauge secondTransitions.flatGrid}
  {firstPrimitives : Primitives (RectangularSheetGauge.Transitions.oriented firstTransitions
    firstGauge) firstNumerator}
  {secondPrimitives : Primitives (RectangularSheetGauge.Transitions.oriented secondTransitions
    secondGauge) secondNumerator}
  (firstAnchors : PrimitiveAnchors firstPrimitives) (secondAnchors : PrimitiveAnchors secondPrimitives)
  (firstOffsets : LinearAlgebra.Grid.Offsets firstAnchors.edges)
  (secondOffsets : LinearAlgebra.Grid.Offsets secondAnchors.edges)
  (refines : ∀ column row, (geometry.box column row).Refines ambient)

include refines

open Purelib.Curves.Hyperelliptic.Paths in
/-- Bound both coordinates of a centered paired primitive trace.

When both primitive requests have global bound at most one and the trace stays in one rectangle, the maximum of the two
boundary-slope bounds controls every centered vertex. -/
theorem paired_trace_magnitude {triangles : List (ModelTriangle geometry)}
    {surface : OwnedTriangulation triangles}
    (left : SharedPrimitiveValues firstAnchors firstOffsets surface)
    (right : SharedPrimitiveValues secondAnchors secondOffsets surface)
    (firstSmall : firstRequest.globalBound ≤ 1) (secondSmall : secondRequest.globalBound ≤ 1)
    {count : Nat} (trace : Fin (count + 1) → Fin surface.mesh.vertices.length)
    (sample : Sample (fun vertex => ⟨left.values (trace vertex), right.values (trace vertex)⟩))
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    (inside : ∀ vertex, (geometry.box column row).Contains (surface.mesh.coordinate (trace vertex)))
    (vertex : Fin (count + 1)) :
    Bounded (sample.centered vertex)
      (max (32 + 2 * boundarySlope firstBounds) (32 + 2 * boundarySlope secondBounds)) := by
  rw [sample.centered_eq]
  exact ⟨(RectangularTraceMagnitude.shared_centered_bound
    firstRequest left refines firstSmall column row (trace 0) (trace vertex)
      (inside 0) (inside vertex)).trans (Fraction.Order.Basic.le_max_left _ _),
    (RectangularTraceMagnitude.shared_centered_bound
      secondRequest right refines secondSmall column row (trace 0) (trace vertex)
      (inside 0) (inside vertex)).trans (Fraction.Order.Basic.le_max_right _ _)⟩

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Periods in
open Purelib.Topology.Polygon in
/-- Bound the area change of two centered paired traces.

For a nonnegative perturbation at most one, separates the endpoint correction and bounds the squared area error by the
vertex-count square, retained slope magnitude and perturbation. -/
theorem paired_trace_comparison {triangles : List (ModelTriangle geometry)}
    {surface : OwnedTriangulation triangles}
    (left : SharedPrimitiveValues firstAnchors firstOffsets surface)
    (right : SharedPrimitiveValues secondAnchors secondOffsets surface)
    (firstSmall : firstRequest.globalBound ≤ 1) (secondSmall : secondRequest.globalBound ≤ 1)
    {count : Nat} (trace : Fin (count + 1) → Fin surface.mesh.vertices.length)
    (sample : Sample (fun vertex => ⟨left.values (trace vertex), right.values (trace vertex)⟩))
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    (inside : ∀ vertex, (geometry.box column row).Contains (surface.mesh.coordinate (trace vertex)))
    {changedValues : Fin (count + 1) → PrimitivePoint} (changed : Sample changedValues)
    {error : Fraction.Rational} (errorNonnegative : 0 ≤ error) (small : error ≤ 1)
    (accurate : ∀ vertex, Bounded
      (Stokes.PrimitivePoint.sub
        (changed.centered vertex) (sample.centered vertex)) error) :
    Data.Gaussian.Norm.Basic.normSq
      ((changed.originalArea - sample.originalArea) - (changed.endpoint - sample.endpoint)) ≤
      (count : Fraction.Rational) ^ 2 *
        (32 * (max (32 + 2 * boundarySlope firstBounds) (32 + 2 * boundarySlope secondBounds) + 1) * error) := by
  have bounded := paired_trace_magnitude firstRequest secondRequest firstAnchors secondAnchors
    firstOffsets secondOffsets refines left right firstSmall secondSmall trace sample column row inside
  have magnitudeNonnegative : 0 ≤ max (32 + 2 * boundarySlope firstBounds) (32 + 2 * boundarySlope secondBounds) :=
    (Basic.Canonical.normSq_nonneg _).trans (bounded 0).1
  exact CenteredBilinearPath.Sample.comparison changed sample
    magnitudeNonnegative errorNonnegative small bounded accurate

end Purelib.Curves.Hyperelliptic.Paths.RectangularCenteredTrace
