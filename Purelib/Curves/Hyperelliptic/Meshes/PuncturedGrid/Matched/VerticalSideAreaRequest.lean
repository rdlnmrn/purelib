module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TraceContactBanks
import Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex
import Purelib.Riemann.Comparison.PrimitiveEdgeComparison
import Purelib.Riemann.Integration.RectangularPrimitiveAccuracy
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Riemann.Meshes.RectangularObservationMesh
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Periods.CenteredBilinearPath
import Purelib.Riemann.Readings.PreparedPrimitiveSamples
import Purelib.Riemann.Readings.RectangularMatchedObservationSides
public import Purelib.Riemann.Readings.RectangularSeamBounds
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.TraceRequest
import Purelib.Riemann.Integration.RectangularWholeVerticalSideMagnitude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.Branches.RectangularSheetGauge
import Purelib.Riemann.Integration.RectangularPrimitiveGluing
import Purelib.Riemann.Integration.RectangularRefinementSigns
import Purelib.Riemann.Meshes.RectangularFaceModels
import Purelib.Riemann.Normalization.RectangularInverseModels
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Riemann.Readings.RectangularObservationAssembly
import Purelib.Riemann.Readings.RectangularPointReadings
import Purelib.Riemann.RootContinuation.RootOwnerFrames

open Purelib.Data.Rat.Fraction.Order

public section

/-! A complete finite area request from cached common trace preparation.
Bounds and both differential contact banks are retained before numerical evaluation. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest

open Purelib.Algebra
open Purelib.Approximation
open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Riemann
open Purelib.RootIsolation
open Purelib

attribute [local congr] FiniteSum.Fin.sumFin_congr

open Purelib.Riemann.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {firstFace lastFace :
      Meshes.PuncturedGridFaces.RegularFace
    bank}
  {firstModels : Face.InverseModels.BranchCellBank.FaceModels frames firstFace}
    {lastModels : Face.InverseModels.BranchCellBank.FaceModels frames lastFace}
  {start : Gaussian.Basic.Canonical} {owner : Topology.SquareRootContinuationChain.Owner (curve.polynomial.eval start)}
  {leftEntry : Face.Entries.FaceModels.Entry firstModels start owner} {rightEntry :
    Face.Entries.FaceModels.Entry lastModels start owner}
  {leftDomain : Face.Periods.PeriodDomain firstModels leftEntry.sheet} {rightDomain :
    Face.Periods.PeriodDomain lastModels rightEntry.sheet}
  {firstDifferential secondDifferential : Differentials.Basic.Differential genus} {firstSheet secondSheet
    : Fin 2}

variable {leftBox rightBox : Rational.Box}
  {leftMesh : Meshes.RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : Meshes.RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {leftColumn : Fin leftMesh.partition.x.intervals.length} {rightColumn : Fin rightMesh.partition.x.intervals.length}
  {horizontal : Fraction.Rational} {depth : Nat}
  {side : Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide leftMesh rightMesh leftColumn
    rightColumn horizontal}
  {trace : side.Trace depth}

namespace MatchedVerticalSidePreparation

/-- The retained whole-vertical-side magnitude allowance from the original row count and boundary slope. -/
@[expose] def wholeMagnitude (count : Nat) (slope : Fraction.Rational) : Fraction.Rational :=
  2 * (slope + (Rational.Budget.Aggregate.countCoordinate count) ^ 2 * (2 * (4 + slope)))

set_option genInjectivity false in
/-- Overlap bounds, grid accuracy request, and cached trace-contact bank for one differential of `AreaRequest`. -/
structure AreaRequestSide (preparation : VerticalSidePreparation.MatchedVerticalSidePreparation trace)
    (differential : Differentials.Basic.Differential genus) (sheet : Fin 2) where
  /-- The differential's original primitive-overlap bounds. -/
  bounds : Comparison.PrimitiveEdgeComparison.PrimitiveOverlapBounds lastFace.clearance
    (Readings.PreparedPrimitiveSamples.differentialNumerator differential)
  /-- The original grid accuracy request for the retained right domain. -/
  grid : Integration.RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds rightDomain.steps 1
  /-- The differential's actual original trace-contact bank. -/
  bank : TraceContactBanks.TraceContactBank leftEntry rightEntry leftDomain rightDomain
    (fun vertex => trace.point (trace.vertices.indexed vertex)) differential sheet
  /-- The bank is exactly the contact cache of the retained original preparation. -/
  bank_eq : bank = preparation.contacts differential sheet

set_option genInjectivity false in
/-- Stage-readiness laws for `AreaRequest`. -/
structure AreaRequestLaws {preparation : VerticalSidePreparation.MatchedVerticalSidePreparation trace}
    {firstDifferential secondDifferential : Differentials.Basic.Differential genus}
    {firstSheet secondSheet : Fin 2} {target : Normalization.InverseRootPolynomial.Coordinate} {floor : Nat}
    (first : AreaRequestSide preparation firstDifferential firstSheet)
    (second : AreaRequestSide preparation secondDifferential secondSheet)
    (request : Paired.TraceRequest.PairedTraceRequest first.bank second.bank
      (max (MatchedVerticalSidePreparation.wholeMagnitude leftMesh.boundaryRows
          (Readings.RectangularSeamBounds.boundarySlope first.bounds))
        (MatchedVerticalSidePreparation.wholeMagnitude leftMesh.boundaryRows
          (Readings.RectangularSeamBounds.boundarySlope second.bounds))) target floor)
    (index : Nat) : Prop where
  /-- The original paired request is ready by the retained common stage. -/
  request_le : request.index ≤ index
  /-- The first original grid accuracy request is ready by the retained stage. -/
  first_le : first.grid.index ≤ index
  /-- The second original grid accuracy request is ready by the retained stage. -/
  second_le : second.grid.index ≤ index

set_option genInjectivity false in
/-- A paid complete comparison of the original matched vertical traces.

Cache both differential bounds, original contact banks and a stage sufficient for every magnitude and accuracy request.
-/
structure AreaRequest
    (preparation : VerticalSidePreparation.MatchedVerticalSidePreparation trace)
    (firstDifferential secondDifferential : Differentials.Basic.Differential genus)
    (firstSheet secondSheet : Fin 2)
    (target : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- Retained bounds, grid accuracy request, and contact bank for the first differential. -/
  first : AreaRequestSide preparation firstDifferential firstSheet
  /-- Retained bounds, grid accuracy request, and contact bank for the second differential. -/
  second : AreaRequestSide preparation secondDifferential secondSheet
  /-- The paid paired-trace request using both original banks and their common magnitude bound. -/
  request : Paired.TraceRequest.PairedTraceRequest first.bank second.bank
    (max (MatchedVerticalSidePreparation.wholeMagnitude leftMesh.boundaryRows
        (Readings.RectangularSeamBounds.boundarySlope first.bounds))
      (MatchedVerticalSidePreparation.wholeMagnitude leftMesh.boundaryRows
        (Readings.RectangularSeamBounds.boundarySlope second.bounds))) target floor
  /-- The common sufficient stage for all original bounds and contact requests. -/
  index : Nat
  /-- Stage-readiness laws for the paired request and both grid accuracy requests. -/
  laws : AreaRequestLaws first second request index

constructive_injectivity AreaRequest

namespace AreaRequest

variable {preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation
  trace}
  {target : Normalization.InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The first differential's original primitive-overlap bounds. -/
abbrev firstBounds (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    Comparison.PrimitiveEdgeComparison.PrimitiveOverlapBounds lastFace.clearance
      (Readings.PreparedPrimitiveSamples.differentialNumerator firstDifferential) :=
  assembled.first.bounds

/-- The second differential's original primitive-overlap bounds. -/
abbrev secondBounds (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    Comparison.PrimitiveEdgeComparison.PrimitiveOverlapBounds lastFace.clearance
      (Readings.PreparedPrimitiveSamples.differentialNumerator secondDifferential) :=
  assembled.second.bounds

/-- The first original grid accuracy request for the retained right domain. -/
abbrev firstGrid (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    Integration.RectangularPrimitiveAccuracy.GridPrimitiveAccuracy assembled.firstBounds rightDomain.steps 1 :=
  assembled.first.grid

/-- The second original grid accuracy request for the retained right domain. -/
abbrev secondGrid (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    Integration.RectangularPrimitiveAccuracy.GridPrimitiveAccuracy assembled.secondBounds rightDomain.steps 1 :=
  assembled.second.grid

/-- The first differential's actual original trace-contact bank. -/
abbrev firstBank (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    TraceContactBanks.TraceContactBank leftEntry rightEntry leftDomain rightDomain
      (fun vertex => trace.point (trace.vertices.indexed vertex)) firstDifferential firstSheet :=
  assembled.first.bank

/-- The second differential's actual original trace-contact bank. -/
abbrev secondBank (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    TraceContactBanks.TraceContactBank leftEntry rightEntry leftDomain rightDomain
      (fun vertex => trace.point (trace.vertices.indexed vertex)) secondDifferential secondSheet :=
  assembled.second.bank

/-- The first bank is exactly the contact cache of the retained original preparation. -/
theorem firstBank_eq (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    assembled.firstBank = preparation.contacts firstDifferential firstSheet :=
  assembled.first.bank_eq

/-- The second bank is exactly the contact cache of the retained original preparation. -/
theorem secondBank_eq (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    assembled.secondBank = preparation.contacts secondDifferential secondSheet :=
  assembled.second.bank_eq

/-- The original paired request is ready by the retained common stage. -/
theorem request_le (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    assembled.request.index ≤ assembled.index :=
  assembled.laws.request_le

/-- The first original grid accuracy request is ready by the retained stage. -/
theorem first_le (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    assembled.firstGrid.index ≤ assembled.index :=
  assembled.laws.first_le

/-- The second original grid accuracy request is ready by the retained stage. -/
theorem second_le (assembled : AreaRequest preparation firstDifferential secondDifferential
    firstSheet secondSheet target floor) :
    assembled.secondGrid.index ≤ assembled.index :=
  assembled.laws.second_le

/-- Prepare both original differential bounds and contact banks on the retained vertical trace, then select a common
sufficient stage. -/
@[expose] def build (preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation
  trace)
    (firstDifferential secondDifferential : Differentials.Basic.Differential genus) (firstSheet
      secondSheet : Fin 2)
    (target : Normalization.InverseRootPolynomial.Coordinate) (positive : 0 < target) (floor : Nat) :
    AreaRequest
      preparation firstDifferential secondDifferential firstSheet secondSheet target floor := by
  let firstBounds := Comparison.PrimitiveEdgeComparison.PrimitiveOverlapBounds.build lastFace.clearance
    (Readings.PreparedPrimitiveSamples.differentialNumerator firstDifferential)
  let secondBounds := Comparison.PrimitiveEdgeComparison.PrimitiveOverlapBounds.build lastFace.clearance
    (Readings.PreparedPrimitiveSamples.differentialNumerator secondDifferential)
  let firstBank := preparation.contacts firstDifferential firstSheet
  let secondBank := preparation.contacts secondDifferential secondSheet
  have nonnegative : 0 ≤ Readings.RectangularSeamBounds.boundarySlope firstBounds :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct firstBounds.numeratorUpper_nonnegative
      firstBounds.inverseUpper_positive.le)) lastFace.cell.box.diagonalSq_nonneg
  let firstGrid := Integration.RectangularPrimitiveAccuracy.GridPrimitiveAccuracy.build firstBounds rightDomain.steps 1
    (by decide)
  let secondGrid := Integration.RectangularPrimitiveAccuracy.GridPrimitiveAccuracy.build secondBounds rightDomain.steps
    1 (by decide)
  have magnitudeNonnegative : 0 ≤
    MatchedVerticalSidePreparation.wholeMagnitude
    leftMesh.boundaryRows (Readings.RectangularSeamBounds.boundarySlope firstBounds) :=
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg nonnegative
      (Arithmetic.mul_nonneg_direct
      (Arithmetic.sq_nonneg_direct _) (Arithmetic.mul_nonneg_direct (by decide)
        (add_nonneg (by decide) nonnegative))))
  let request := Paired.TraceRequest.PairedTraceRequest.build firstBank secondBank _
    target
    (magnitudeNonnegative.trans (Basic.le_max_left _
      (MatchedVerticalSidePreparation.wholeMagnitude
      leftMesh.boundaryRows (Readings.RectangularSeamBounds.boundarySlope secondBounds)))) positive floor
  exact ⟨⟨firstBounds, firstGrid, firstBank, rfl⟩, ⟨secondBounds, secondGrid, secondBank, rfl⟩,
    request, max request.index (max firstGrid.index secondGrid.index),
    ⟨Nat.Order.le_max_left _ _,
      (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _),
      (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)⟩⟩

/-- The original vertical trace areas differ by less than the target after subtracting their actual endpoint correction.
-/
theorem accurate (assembled :
  AreaRequest
  preparation firstDifferential secondDifferential firstSheet secondSheet target floor)
    {stage : Nat} (later : assembled.index ≤ stage)
    (firstLeft : Face.PrimitiveData.DomainPrimitives leftDomain firstDifferential
      stage)
    (firstRight : Face.PrimitiveData.DomainPrimitives rightDomain firstDifferential
      stage)
    (secondLeft : Face.PrimitiveData.DomainPrimitives leftDomain secondDifferential
      stage)
    (secondRight : Face.PrimitiveData.DomainPrimitives rightDomain secondDifferential
      stage)
    (left : Periods.CenteredBilinearPath.Sample (fun vertex => ⟨(trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex,
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : Periods.CenteredBilinearPath.Sample (fun vertex => ⟨(trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex,
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩)) :
    Gaussian.Norm.Basic.normSq ((left.originalArea - right.originalArea) - (left.endpoint - right.endpoint)) <
      target :=
open Purelib.Integration in by
  apply assembled.request.accurate (assembled.request_le.trans later) firstLeft firstRight secondLeft secondRight
    (trace.leftReadings firstLeft.anchors firstLeft.offsets) (trace.rightReadings firstRight.anchors firstRight.offsets)
    (trace.leftReadings secondLeft.anchors secondLeft.offsets) (trace.rightReadings secondRight.anchors
      secondRight.offsets) left right
  intro vertex
  rw [right.centered_eq]
  let first := Polynomial.Rectangle.Accuracy.FragmentIndex.GridPrimitiveAccuracy.atIndex assembled.firstGrid stage
    (assembled.first_le.trans later)
  let second := Polynomial.Rectangle.Accuracy.FragmentIndex.GridPrimitiveAccuracy.atIndex assembled.secondGrid stage
    (assembled.second_le.trans later)
  have firstBound := Integration.RectangularWholeVerticalSideMagnitude.matched_vertical_readings_magnitude first
    firstRight.anchors firstRight.offsets rightDomain.patch.cell_refines first.accurate.le trace vertex
  have secondBound := Integration.RectangularWholeVerticalSideMagnitude.matched_vertical_readings_magnitude second
    secondRight.anchors secondRight.offsets rightDomain.patch.cell_refines second.accurate.le trace vertex
  simp only
    [Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest.MatchedVerticalSidePreparation.wholeMagnitude,
    Rational.Budget.Aggregate.countCoordinate_eq]
  exact ⟨firstBound.trans (Fraction.Order.Basic.le_max_left _ _), secondBound.trans (Fraction.Order.Basic.le_max_right _
    _)⟩

/-- The original matched vertical side areas and joins satisfy the paid comparison with the endpoint correction
retained. -/
theorem boundary_accurate (assembled :
  AreaRequest
  preparation firstDifferential secondDifferential firstSheet secondSheet target floor)
    {stage : Nat} (later : assembled.index ≤ stage)
    (firstLeft : Face.PrimitiveData.DomainPrimitives leftDomain firstDifferential
      stage)
    (firstRight : Face.PrimitiveData.DomainPrimitives rightDomain firstDifferential
      stage)
    (secondLeft : Face.PrimitiveData.DomainPrimitives leftDomain secondDifferential
      stage)
    (secondRight : Face.PrimitiveData.DomainPrimitives rightDomain secondDifferential
      stage)
    (left : Periods.CenteredBilinearPath.Sample (fun vertex => ⟨(trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex,
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : Periods.CenteredBilinearPath.Sample (fun vertex => ⟨(trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex,
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩)) :
    let leftValue := fun column row point => (⟨firstLeft.anchors.alignedValue firstLeft.offsets column row point,
      secondLeft.anchors.alignedValue secondLeft.offsets column row point⟩ : Topology.Polygon.Stokes.PrimitivePoint)
    let rightValue := fun column row point => (⟨firstRight.anchors.alignedValue firstRight.offsets column row point,
      secondRight.anchors.alignedValue secondRight.offsets column row point⟩ : Topology.Polygon.Stokes.PrimitivePoint)
    Gaussian.Norm.Basic.normSq (((side.leftArea leftValue depth + side.leftJoins leftValue) -
      (side.rightArea rightValue depth + side.rightJoins rightValue)) - (left.endpoint - right.endpoint)) < target := by
  intro leftValue rightValue
  have leftArea : left.originalArea = side.leftArea leftValue depth + side.leftJoins leftValue := by
    rw [left.originalArea_eq]
    have equal := trace.left_area leftValue
    unfold Periods.CenteredBilinearPath.area at equal ⊢
    simp only [trace.leftReadings_value]
    exact equal
  have rightArea : right.originalArea = side.rightArea rightValue depth + side.rightJoins rightValue := by
    rw [right.originalArea_eq]
    have equal := trace.right_area rightValue
    unfold Periods.CenteredBilinearPath.area at equal ⊢
    simp only [trace.rightReadings_value]
    exact equal
  have estimate := assembled.accurate later firstLeft firstRight secondLeft secondRight left right
  rw [leftArea, rightArea] at estimate
  exact estimate

end AreaRequest
end MatchedVerticalSidePreparation
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest

end
