module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.BoundarySourceRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedBoundaryClosure
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedClosedBoundary
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentBoundaries
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentCharts
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Path.JoinedTraceIncrements
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathGluing
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedCachedParentRoots
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedChartTrace
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonChartBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRequestedBoundary
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CommonRibbonOrigins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPrimitiveRibbon
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Path.Dyadic.DyadicPairedPrimitivePaths
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots

open Purelib.Topology.Surface.Boundary

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedChartTrace.BoundaryBankRequest

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

public section

/-! The actual root-closed exterior component consumes the paired boundary
comparison. No terminal radial term or caller root-return proof remains. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
namespace ExteriorProgram
namespace SurfacePreparation

open Purelib.Algebra
open Purelib.Approximation
open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib
open Purelib.Integration
open Purelib.Curves.Hyperelliptic

open Purelib.Integration.Path.JoinedTraceIncrements
open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} (prepared :
    SurfacePreparation
    regular domains program)

/-- Cover identity, chart-loop area decomposition and boundedness laws for `OddClosedBoundaryComparison`. -/
structure OddClosedBoundaryComparisonLaws {other : Differentials.Basic.Differential genus}
    (requested : InverseRootPolynomial.Coordinate) {minimum : Nat}
    (original : PairedParentRequest.Request regular other program.cache.parents (requested / 128) minimum)
    {request : PairedParentBoundaries.BoundaryBankRequest original (requested / 128)}
    {closed : PairedClosedBoundary.ClosedRequest request (requested / 128)}
    (certified : closed.Certificate)
    (sources : BoundarySourceRequests.Sources certified.retained.boundary)
    (chartLoop : Path.PairedIncrementArea.Summary
      (VertexTrace.increments
        (Evaluation.closedChartTrace certified.retained.boundary) id)) : Prop where
  /-- The first original covers are exactly the surface preparation's source covers. -/
  original_left : original.left = prepared.sourceCovers
  /-- The cached chart-loop area equals all original chart areas, internal connectors, parent connectors and the closing
    connector. -/
  chartLoop_area : chartLoop.areaValue = FiniteSum.Fin.sumFin (fun i =>
    (certified.retained.boundary.entries.get i).chartArea) +
    (PairedBoundaryClosure.Evaluation.internalConnectors
      certified.retained.boundary) +
    FiniteSum.Fin.sumFin (PairedBoundaryClosure.Evaluation.parentConnector
      certified.retained.boundary) +
    certified.closing.connector
  /-- The complete cached chart-loop area meets the requested tolerance. -/
  chartLoop_bounded : Gaussian.Norm.Basic.normSq chartLoop.areaValue < requested
  /-- The retained complete source-path area meets the requested tolerance. -/
  source_bounded : Gaussian.Norm.Basic.normSq sources.path.areaValue < requested
  /-- Both retained source-path totals meet the requested component bound. -/
  source_total_bounded : PrimitiveAreaBounds.PrimitivePoint.Bounded sources.path.totalValue requested
  /-- The certified closed boundary area meets the requested tolerance. -/
  bounded : Gaussian.Norm.Basic.normSq certified.area < requested

/-- The actual closed exterior comparison with original paired sources and the full joined chart loop.

Its root-closing certificate retains both source and chart area bounds, component totals and all connector
contributions. -/
structure OddClosedBoundaryComparison (other : Differentials.Basic.Differential genus)
    (requested : InverseRootPolynomial.Coordinate) (minimum : Nat) where
  /-- The original paired parent request on the complete exterior program cache. -/
  original : PairedParentRequest.Request regular other program.cache.parents (requested / 128) minimum
  /-- The allocated paired boundary request on the original parent plan. -/
  request : PairedParentBoundaries.BoundaryBankRequest original (requested / 128)
  /-- The actual closing-root request on that same boundary request. -/
  closed : PairedClosedBoundary.ClosedRequest request (requested / 128)
  /-- The retained successful closed-boundary certificate. -/
  certified : closed.Certificate
  /-- The original source primitives retained by the certified boundary evaluation. -/
  sources : BoundarySourceRequests.Sources certified.retained.boundary
  /-- The comparison of those exact retained sources with their chart paths. -/
  charts : sources.ChartComparison certified.retained.boundary
  /-- The cached total and area of the complete closed chart trace increments. -/
  chartLoop : Path.PairedIncrementArea.Summary
    (VertexTrace.increments
      (Evaluation.closedChartTrace certified.retained.boundary) id)
  /-- Cover identity, chart-loop area decomposition and boundedness laws for this comparison. -/
  laws : OddClosedBoundaryComparisonLaws prepared requested original certified sources chartLoop

constructive_injectivity OddClosedBoundaryComparison

namespace OddClosedBoundaryComparison

/-- The first original covers are exactly the surface preparation's source covers. -/
theorem original_left {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    comparison.original.left = prepared.sourceCovers :=
  comparison.laws.original_left

/-- The cached chart-loop area equals all original chart areas, internal connectors, parent connectors and the closing
connector. -/
theorem chartLoop_area {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    comparison.chartLoop.areaValue = FiniteSum.Fin.sumFin (fun i =>
      (comparison.certified.retained.boundary.entries.get i).chartArea) +
      (PairedBoundaryClosure.Evaluation.internalConnectors
        comparison.certified.retained.boundary) +
      FiniteSum.Fin.sumFin (PairedBoundaryClosure.Evaluation.parentConnector
        comparison.certified.retained.boundary) +
      comparison.certified.closing.connector :=
  comparison.laws.chartLoop_area

/-- The complete cached chart-loop area meets the requested tolerance. -/
theorem chartLoop_bounded {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq comparison.chartLoop.areaValue < requested :=
  comparison.laws.chartLoop_bounded

/-- The retained complete source-path area meets the requested tolerance. -/
theorem source_bounded {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq comparison.sources.path.areaValue < requested :=
  comparison.laws.source_bounded

/-- Both retained source-path totals meet the requested component bound. -/
theorem source_total_bounded {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded comparison.sources.path.totalValue requested :=
  comparison.laws.source_total_bounded

/-- The certified closed boundary area meets the requested tolerance. -/
theorem bounded {other : Differentials.Basic.Differential genus}
    {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq comparison.certified.area < requested :=
  comparison.laws.bounded

end OddClosedBoundaryComparison

/-- Reuse the surface's first-differential covers and the original period
cache. Recasting the second numerator preserves that cache's root geometry.
The original program supplies its own root return, including both odd laps. -/
@[expose] def oddClosedBoundaryComparison (other : Differentials.Basic.Differential genus)
    (right : Charts.Reciprocal.UniformReciprocalCover.ParentCovers
      (program.cache.parents.map (Integration.PreparedEdgeRecasting.recastCenteredEdge other)))
    (requested : InverseRootPolynomial.Coordinate) (positive : 0 < requested)
    (minimum : Nat) (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :
    prepared.OddClosedBoundaryComparison other requested minimum := by
  have localPositive := Field.div_pos_direct positive (by
      decide +kernel : (0 : InverseRootPolynomial.Coordinate) < 128)
  let original := PairedParentRequest.Request.build regular other
    prepared.sourceCovers right program.cache.proper
    (requested / 128) localPositive minimum
  let request := PairedParentBoundaries.BoundaryBankRequest.build original
    (requested / 128) localPositive
  let closed := PairedClosedBoundary.ClosedRequest.build request (requested / 128)
    localPositive
    (match program.cache.chain with | ⟨chain⟩ => ⟨chain.toDirectPathChain⟩)
    (RootContinuation.PreparedCachedParentRoots.ParentCache.rootChain program.cache) rfl (by
      change Gaussian.Equivalence.NamedEquivalent
        (OwnerTraceReadings.ownerName
          (Paths.PreparedPathGluing.finishOwner program.period.closed.traced.prepared))
        (OwnerTraceReadings.ownerName (PeriodPrograms.exteriorOwner
          lifted program.sheet))
      rw [← program.period.closed.traced.finishOwner_eq]
      exact program.period.closed.rootReturn)
  let certified := closed.acquire branch
  have paid : 2 * (2 * (requested / 128 + requested / 128) + requested / 128) ≤ requested := by
    calc
      _ = 10 * (requested / 128) := by ring1
      _ ≤ 128 * (requested / 128) := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
        localPositive.le
      _ = requested := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  let sources := BoundarySourceRequests.sources certified.retained.boundary
  let boundary := certified.retained.boundary
  let discrepancy := FiniteSum.Fin.sumFin (fun i => (boundary.entries.get i).sourceArea -
    (boundary.entries.get i).chartArea - (boundary.entries.get i).correction)
  have discrepancyBound : Gaussian.Norm.Basic.normSq discrepancy < requested / 128 := by
    have each (i : Fin original.plans.length) : Gaussian.Norm.Basic.normSq ((boundary.entries.get i).sourceArea
      -
        (boundary.entries.get i).chartArea - (boundary.entries.get i).correction) ≤ request.allowance := by
      have smaller : (request.plans.get i).allowance ≤ request.allowance := by
        calc
          _ ≤ request.allowance / 32 := (request.plans.get i).allowance_eq.trans_le (Basic.min_le_left _
            _)
          _ = 1 * (request.allowance / 32) := (Fraction.Field.one_mul _).symm
          _ ≤ 32 * (request.allowance / 32) := Arithmetic.mul_le_mul_of_nonneg_right_direct
            (by decide +kernel)
            (Field.div_nonneg_direct request.positive.le (by decide +kernel))
          _ = request.allowance := by rw [Fraction.Field.mul_comm]; exact Fraction.Field.div_mul_cancel_of_ne _ _ (by
            decide +kernel)
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] using
        (boundary.entries.get i).bounded.le.trans smaller
    have aggregate := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le _ request.allowance each
    have paid := request.paid
    rw [show (original.plans.length : InverseRootPolynomial.Coordinate) * ((original.plans.length :
      InverseRootPolynomial.Coordinate) * request.allowance) =
      (original.plans.length : InverseRootPolynomial.Coordinate)^2 * request.allowance by ring1] at paid
    exact aggregate.trans_lt paid
  let chartBoundary := certified.area - discrepancy
  have chartEq : chartBoundary = FiniteSum.Fin.sumFin (fun i => (boundary.entries.get i).chartArea) +
      (PairedBoundaryClosure.Evaluation.internalConnectors boundary) +
        FiniteSum.Fin.sumFin (PairedBoundaryClosure.Evaluation.parentConnector
        boundary) + certified.closing.connector := by
    dsimp only [chartBoundary, discrepancy, -eq_self, -iff_self]
    rw [certified.boundary_eq, certified.closing.connector_eq]
    unfold PairedClosedBoundary.ClosedRequest.Boundary
    rw [boundary.sourceArea_eq, boundary.correction_eq, FiniteSum.Fin.sumFin_sub, FiniteSum.Fin.sumFin_sub]
    ring1
  have chartBound := (Gaussian.Norm.Bounds.normSq_sub_le_two certified.area discrepancy).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by
        decide : (0 : InverseRootPolynomial.Coordinate) < 2)
      (Arithmetic.add_lt_add_direct certified.bounded discrepancyBound))
  have chartPaid : 2 * (2 * (2 * (requested / 128 + requested / 128) + requested / 128) + requested / 128) ≤ requested
    := by
    calc
      _ = 22 * (requested / 128) := by ring1
      _ ≤ 128 * (requested / 128) := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
        localPositive.le
      _ = requested := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have loopArea : chartBoundary = Path.PairedIncrementArea.area ((Path.JoinedTraceIncrements.VertexTrace.increments
    (Evaluation.closedChartTrace boundary)
    id)) := by
    rw
      [Evaluation.closedChartTrace_increment_area
      boundary,
      ClosingPlan.closedChartTrace_area
        boundary closed.closing branch,
      chartEq, certified.closing.connector_eq]
  let chartLoop : Path.PairedIncrementArea.Summary ((Path.JoinedTraceIncrements.VertexTrace.increments
    (Evaluation.closedChartTrace boundary)
    id)) :=
    ⟨Topology.Polygon.Stokes.PrimitivePoint.zero,
      (Evaluation.closedChartTrace_total
        boundary).symm,
      chartBoundary, loopArea⟩
  let charts := BoundarySourceRequests.Sources.compareCharts boundary sources
  have inserted :=
    BoundarySourceRequests.Sources.ChartComparison.insertion_accurate
    certified.retained sources charts
  rw [Evaluation.chartTrace_closing_area
    boundary, ← loopArea] at inserted
  have sourceLoop := (Gaussian.Norm.Bounds.normSq_sub_le_via sources.path.areaValue charts.chart.areaValue
    chartBoundary).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 :
      InverseRootPolynomial.Coordinate) < 2) (Arithmetic.add_lt_add_direct charts.accurate
      inserted))
  have sourceSum := (Gaussian.Norm.Bounds.normSq_add_le_two
    (sources.path.areaValue - chartBoundary) chartBoundary).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 :
      InverseRootPolynomial.Coordinate) < 2) (Arithmetic.add_lt_add_direct sourceLoop
      chartBound))
  rw [sub_add_cancel] at sourceSum
  have sourcePaid : 2 * (2 * (requested / 128 + requested / 128) +
      2 * (2 * (2 * (requested / 128 + requested / 128) + requested / 128) + requested / 128)) ≤ requested := by
    calc
      _ = 52 * (requested / 128) := by ring1
      _ ≤ 128 * (requested / 128) := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel)
        localPositive.le
      _ = requested := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have insertedTotal :=
    BoundarySourceRequests.Sources.ChartComparison.insertion_total_accurate
    certified.retained sources charts
  have closingTotal :=
    ClosingPlan.trace_total_bounded boundary
    closed.closing
    ((Nat.Order.le_max_right _ _).trans_eq closed.index_eq.symm) localPositive.le branch
  have scalar (a b c : InverseRootPolynomial.Gaussian) (source : Gaussian.Basic.Canonical.normSq (a - b) ≤
    requested / 128)
      (inserted : Gaussian.Basic.Canonical.normSq (b - c) ≤ requested / 128) (closing : Gaussian.Basic.Canonical.normSq
        c ≤ requested / 128) :
      Gaussian.Basic.Canonical.normSq a ≤ requested := by
    have first := Gaussian.Norm.Bounds.normSq_sub_le_via a b c
    simp only [Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at first
    have difference := first.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct source
        inserted) (by decide))
    have second := Gaussian.Norm.Bounds.normSq_add_le_two (a - c) c
    simp only [Gaussian.Norm.Basic.normSq_eq_canonical, -eq_self, -iff_self] at second
    have total := second.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
        difference closing) (by decide))
    rw [sub_add_cancel] at total
    exact total.trans paid
  have sourceTotal : PrimitiveAreaBounds.PrimitivePoint.Bounded sources.path.totalValue requested :=
    ⟨scalar _ _ _ charts.total_accurate.1 insertedTotal.1 closingTotal.1,
      scalar _ _ _ charts.total_accurate.2 insertedTotal.2 closingTotal.2⟩
  exact ⟨original, request, closed, certified, sources, charts, chartLoop,
    ⟨rfl, chartEq, chartBound.trans_le chartPaid, sourceSum.trans_le sourcePaid,
      sourceTotal, certified.bounded.trans_le paid⟩⟩

/-- The constructed closed comparison's slope is the maximum of the two original retained cover maxima. -/
theorem oddClosedBoundaryComparison_slope (other : Differentials.Basic.Differential genus)
    (right : Charts.Reciprocal.UniformReciprocalCover.ParentCovers
      (program.cache.parents.map (Integration.PreparedEdgeRecasting.recastCenteredEdge other)))
    (requested : InverseRootPolynomial.Coordinate) (positive : 0 < requested) (minimum : Nat)
    (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :
    (prepared.oddClosedBoundaryComparison other right requested positive minimum branch).original.slope =
      max (PairedParentRequest.sourceMaximum prepared.sourceCovers)
        (PairedParentRequest.sourceMaximum right) := by
  let comparison := prepared.oddClosedBoundaryComparison other right requested positive minimum branch
  have slope := comparison.original.slope_eq
  rw [comparison.original_left] at slope
  exact slope

/-- The actual exterior source path is compared with the joined parent chart
paths, paying both levels of polygons of totals. -/
theorem OddClosedBoundaryComparison.chart_path_bounded {other : Differentials.Basic.Differential genus}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
      (BoundarySourceRequests.Evaluation.sourcePaths
      comparison.certified.retained.boundary).flatten -
      Path.PairedIncrementArea.area (BoundarySourceRequests.Evaluation.chartPaths
        comparison.certified.retained.boundary).flatten) < requested / 128 := by
  rw [← comparison.sources.path.area_eq, ← comparison.charts.chart.area_eq]
  exact comparison.charts.accurate

/-- The joined chart path already has the bounded full increment area;
adding its closing edge changes neither that area nor the retained excursions. -/
theorem OddClosedBoundaryComparison.joined_chart_path_bounded {other : Differentials.Basic.Differential
  genus} {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
      ((Path.JoinedTraceIncrements.VertexTrace.increments
      (Evaluation.chartTrace
      comparison.certified.retained.boundary) id))) < requested := by
  rw [Evaluation.chartTrace_closing_area
    comparison.certified.retained.boundary, ← comparison.chartLoop.area_eq]
  exact comparison.chartLoop_bounded

/-- Each original parent now pays insertion of all its common-cover
junctions in the full source-to-chart path area comparison. -/
theorem OddClosedBoundaryComparison.parent_joined_chart_path_bounded {other :
  Differentials.Basic.Differential genus} {requested : InverseRootPolynomial.Coordinate}
  {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) (i : Fin
      comparison.original.plans.length) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
      (comparison.certified.retained.boundary.entries.get i).sourceBlocks.flatten -
      Path.PairedIncrementArea.area (Path.JoinedTraceIncrements.VertexTrace.increments
        (PairedChartTrace.Evaluation.chartTrace
          (comparison.certified.retained.boundary.entries.get i)) id)) <
      comparison.request.allowance := by
  let planned := comparison.request.plans.get i
  have small : planned.allowance ≤ 1 := by
    have divided : comparison.request.allowance / 32 ≤ comparison.request.allowance := by
      calc
        _ = 1 * (comparison.request.allowance / 32) := (Fraction.Field.one_mul _).symm
        _ ≤ 32 * (comparison.request.allowance / 32) := Arithmetic.mul_le_mul_of_nonneg_right_direct (by
          decide +kernel)
          (Field.div_nonneg_direct comparison.request.positive.le (by decide +kernel))
        _ = comparison.request.allowance := by
          rw [Fraction.Field.mul_comm]; exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    exact (planned.allowance_eq.trans_le (Basic.min_le_left _ _)).trans (divided.trans
      comparison.request.small)
  rw [← (comparison.certified.retained.boundary.certificates.get i).blocks.source.area_eq]
  exact PairedChartTrace.Evaluation.joined_source_accurate planned
    (comparison.certified.retained.boundary.entries.get i) (comparison.certified.retained.boundary.certificates.get i)
      small

/-- Requested bound on the full actual source increment path. All interval
and parent junctions have been paid; no origin or chord correction remains. -/
theorem OddClosedBoundaryComparison.path_bounded {other : Differentials.Basic.Differential genus}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    Gaussian.Norm.Basic.normSq (Path.PairedIncrementArea.area
      (BoundarySourceRequests.Evaluation.sourcePaths
      comparison.certified.retained.boundary).flatten) < requested :=
  comparison.sources.path.area_eq ▸ comparison.source_bounded

/-- Extract one original controlled source pair with its retained combined depth and paid dyadic reference error. -/
@[expose] def OddClosedBoundaryComparison.sourceEntry {other : Differentials.Basic.Differential genus}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) (i : Fin
      comparison.original.plans.length) :
    SourceComparison.SourceReferenceEntry comparison.original i := by
  let entry := comparison.certified.retained.boundary.entries.get i
  let controlled := comparison.sources.entries.get i
  let planned := comparison.request.plans.get i
  let depth := (PairedParentCharts.ChartParent comparison.original i).common.depth
    + planned.depth
  have rate : 16 * (max (PairedParentCharts.ChartParent comparison.original
    i).data.sourceSlope
      (PairedParentCharts.ChartParent comparison.original
        i).otherData.sourceSlope)^2 *
      ((1 / 2 : InverseRootPolynomial.Coordinate)^depth)^2 ≤ planned.allowance := by
    have decreasing := quarterRadius_antitone
      (Arithmetic.mul_nonneg_direct (by decide : (0 : InverseRootPolynomial.Coordinate) ≤
        16) (Arithmetic.sq_nonneg_direct
        (max (PairedParentCharts.ChartParent comparison.original
          i).data.sourceSlope
          (PairedParentCharts.ChartParent comparison.original
            i).otherData.sourceSlope)))
      (Nat.le_add_left planned.depth
        (PairedParentCharts.ChartParent comparison.original i).common.depth)
    rw [← pow_mul, Nat.mul_comm depth 2, pow_mul,
      show (1 / 2 : InverseRootPolynomial.Coordinate)^2 = 1 / 4 by decide, ←
        quarterRadius_eq_mul_pow]
    exact decreasing.trans planned.source_accurate.le
  exact ⟨comparison.request.index, entry.samples.source, entry.samples.otherSource,
    controlled.first, controlled.second, controlled.first_eq, controlled.second_eq, depth, planned.allowance, rate⟩

/-- Keep the odd proof's source samples and cached path while exposing only
the data needed by the parity-independent physical-source comparison. -/
@[expose] def OddClosedBoundaryComparison.toSourceComparison {other : Differentials.Basic.Differential
  genus} {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (comparison : prepared.OddClosedBoundaryComparison other requested minimum) :
    prepared.ClosedBoundaryComparison other requested minimum := by
  let entries := Vector.DependentVector.ofFn (comparison.sourceEntry prepared)
  have paths : SourceComparison.sourceReferencePaths entries =
    (BoundarySourceRequests.Evaluation.sourcePaths
    comparison.certified.retained.boundary) := by
    apply List.OfFn.Basic.ofFn_congr
    intro i
    dsimp only [SourceComparison.sourceReferencePaths, entries, -eq_self,
      -iff_self]
    rw [Vector.DependentVector.ofFn_get]
    rfl
  let old := comparison.sources.path
  let path : Path.PairedIncrementArea.Summary
    (SourceComparison.sourceReferencePaths entries).flatten :=
    ⟨old.totalValue, old.total_eq.trans (congrArg (fun paths => Path.PairedIncrementArea.total paths.flatten)
      paths.symm),
      old.areaValue, old.area_eq.trans (congrArg (fun paths => Path.PairedIncrementArea.area paths.flatten) paths.symm)⟩
  refine ⟨comparison.original, comparison.original_left, entries, comparison.request.allowance,
    comparison.request.positive, ?_, comparison.request.paid, path, comparison.source_bounded,
      comparison.source_total_bounded⟩
  intro i
  dsimp only [entries, -eq_self, -iff_self]
  rw [Vector.DependentVector.ofFn_get]
  change (comparison.request.plans.get i).allowance ≤ comparison.request.allowance
  have divided : comparison.request.allowance / 32 ≤ comparison.request.allowance := by
    apply (Field.div_le_iff_pos (by
        decide +kernel : (0 : InverseRootPolynomial.Coordinate) < 32)).mpr
    exact (show comparison.request.allowance = comparison.request.allowance * 1 by ring1).le.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) comparison.request.positive.le)
  exact ((comparison.request.plans.get i).allowance_eq.trans_le (Basic.min_le_left _ _)).trans divided

end SurfacePreparation
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
