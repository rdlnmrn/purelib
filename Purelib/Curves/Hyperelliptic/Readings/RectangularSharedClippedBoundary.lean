module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Topology.Polygon.Stokes

import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Topology.Grid.Signs
import Purelib.Curves.Hyperelliptic.Periods.RectangularSharedBilinearError
public import Purelib.Integration.Readings.RectangularClippedLocalBoundary
public import Purelib.Integration.Readings.RectangularSeamBounds
public import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives

open Purelib.Integration.Rectangular

public section

/-! Shared paired mesh boundary compared with the actual clipped local sides. -/
namespace Purelib.Curves.Hyperelliptic.Readings.RectangularSharedClippedBoundary
open Purelib.Approximation.InverseRootPolynomial
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (RegionClearance PrimitiveOverlapBounds)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry Bank Transitions)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveGluing (PrimitiveAnchors)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (ModelTriangle)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives (SharedPrimitiveValues)
open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Periods.RectangularSharedBilinearError (shared_boundary_bilinear_error)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

variable {polynomial firstNumerator secondNumerator : Polynomial} {ambient : Box}
  {clearance : RegionClearance polynomial ambient}
  {firstBounds : PrimitiveOverlapBounds clearance firstNumerator}
  {secondBounds : PrimitiveOverlapBounds clearance secondNumerator}
  {columns rows : Nat} {firstTarget secondTarget : Coordinate}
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

open Purelib.Data.Gaussian.Norm in
open Purelib.Integration.Readings.RectangularClippedLocalBoundary in
open Purelib.Topology in
/-- Bound the shared paired mesh boundary against its actual clipped local side readings.

The original primitive requests, ambient containment and unit-sized common ownership error give the squared
triangle-count bound, with the retained clipped-boundary readback. -/
theorem shared_clipped_boundary_bilinear_error {cuts : GridCuts geometry} {box : Box}
    (mesh : ObservationMesh cuts box)
    (left : SharedPrimitiveValues firstAnchors firstOffsets mesh.surface)
    (right : SharedPrimitiveValues secondAnchors secondOffsets mesh.surface)
    (small : 16 * max firstRequest.globalBound secondRequest.globalBound ≤ 1) :
    Data.Gaussian.Norm.Basic.normSq (Polygon.Stokes.edgeListArea
        (fun vertex : Fin mesh.surface.mesh.vertices.length => ⟨left.values vertex, right.values vertex⟩)
        mesh.surface.mesh.triangulation.boundary -
      mesh.pieces.localBoundary
        (fun column row point => ⟨firstPrimitives.value column row point, secondPrimitives.value column row point⟩)
        mesh.depth) ≤
      ((mesh.triangles.map ModelTriangle.triangle).length : Coordinate) ^ 2 *
        (32 * (max (boundarySlope firstBounds) (boundarySlope secondBounds) + 1) *
          (16 * max firstRequest.globalBound secondRequest.globalBound)) := by
  have estimate := shared_boundary_bilinear_error firstRequest secondRequest firstAnchors secondAnchors
    firstOffsets secondOffsets refines left right small
  let values := fun column row point =>
    (⟨firstPrimitives.value column row point, secondPrimitives.value column row point⟩ : PrimitivePoint)
  have readback := OwnedTriangulation.localWedges_eq_indexed mesh.surface values
  rw [mesh.localWedges_eq_boundary] at readback
  rw [← readback] at estimate
  simpa only [Basic.normSq_eq_canonical] using estimate

end Purelib.Curves.Hyperelliptic.Readings.RectangularSharedClippedBoundary
