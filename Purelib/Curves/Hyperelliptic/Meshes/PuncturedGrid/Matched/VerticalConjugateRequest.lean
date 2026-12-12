module
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
import Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex
import Purelib.Curves.Hyperelliptic.Integration.RectangularWholeVerticalSideMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateTraceRequest
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Tactic.Ring

open Purelib.Integration.Periods
open Purelib.Integration.Readings

open Purelib.Geometry.Rectangle.Partition

open Purelib

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateTraceRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest

open Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Topology.Polygon

public section

/-! Conjugate energy comparisons for matched subrectangle boundaries,
including all retained owner joins and endpoint chords. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateRequest

open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)

attribute [local congr] Purelib.Algebra.FiniteSum.Fin.sumFin_congr

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation (MatchedVerticalSidePreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest.MatchedVerticalSidePreparation
  (AreaRequest)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {firstFace lastFace :
    RegularFace bank}
  {firstModels : FaceModels frames
    firstFace} {lastModels :
    FaceModels frames lastFace}
  {start : Purelib.Data.Gaussian.Basic.Canonical} {owner : Owner
    (curve.polynomial.eval start)}
  {leftEntry : Entry firstModels start owner}
    {rightEntry : Entry lastModels start
    owner}
  {leftDomain : PeriodDomain firstModels leftEntry.sheet}
    {rightDomain : PeriodDomain lastModels
    rightEntry.sheet}
  {firstDifferential secondDifferential : Differential genus}
    {firstSheet secondSheet : Fin 2}

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)

variable {leftBox rightBox : Purelib.Geometry.Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {leftColumn : Fin leftMesh.partition.x.intervals.length} {rightColumn : Fin rightMesh.partition.x.intervals.length}
  {horizontal : Purelib.Data.Rat.Fraction.Rational} {depth : Nat}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide leftMesh
    rightMesh leftColumn rightColumn horizontal}
  {trace : side.Trace depth}

namespace MatchedVerticalSidePreparation.AreaRequest

variable {preparation :
  MatchedVerticalSidePreparation
  trace}
  {target : Coordinate} {floor : Nat}
open _root_.Purelib.Data.Gaussian.Basic (conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq_conj)

/-- Gaussian conjugation distributes over the original ordered difference. -/
private theorem conjugate_sub (first last : Data.Gaussian.Basic.Canonical) : Data.Gaussian.Basic.conj (first -
  last) = Data.Gaussian.Basic.conj first - Data.Gaussian.Basic.conj last := by
  apply Data.Gaussian.Basic.ext
  · rfl
  · simp only [-eq_self, -iff_self, Data.Gaussian.Basic.conj, Data.Gaussian.Basic.sub_im]; ring1

/-- The paid vertical matched-side request bounds the conjugate area discrepancy with its original endpoint chords
retained. -/
theorem conjugate_accurate (assembled : MatchedVerticalSidePreparation.AreaRequest preparation firstDifferential
  secondDifferential firstSheet secondSheet target floor)
    {stage : Nat} (later : assembled.index ≤ stage)
    (firstLeft : PrimitiveData.DomainPrimitives leftDomain firstDifferential stage)
    (firstRight : PrimitiveData.DomainPrimitives rightDomain firstDifferential stage)
    (secondLeft : PrimitiveData.DomainPrimitives leftDomain secondDifferential stage)
    (secondRight : PrimitiveData.DomainPrimitives rightDomain secondDifferential stage)
    (left : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex),
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex),
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩)) :
    Data.Gaussian.Norm.Basic.normSq ((left.originalArea - right.originalArea) - (left.endpoint -
      right.endpoint)) < target :=
by
  apply PairedTraceRequest.conjugate_accurate assembled.request (assembled.request_le.trans later) firstLeft firstRight
    secondLeft secondRight
    (trace.leftReadings firstLeft.anchors firstLeft.offsets) (trace.rightReadings firstRight.anchors firstRight.offsets)
    (trace.leftReadings secondLeft.anchors secondLeft.offsets) (trace.rightReadings secondRight.anchors
      secondRight.offsets) left right
  intro vertex
  rw [right.centered_eq]
  let first := GridPrimitiveAccuracy.atIndex assembled.firstGrid stage (assembled.first_le.trans later)
  let second := GridPrimitiveAccuracy.atIndex assembled.secondGrid stage (assembled.second_le.trans later)
  have firstBound := RectangularWholeVerticalSideMagnitude.matched_vertical_readings_magnitude first firstRight.anchors
    firstRight.offsets rightDomain.patch.cell_refines first.accurate.le trace vertex
  have secondBound := RectangularWholeVerticalSideMagnitude.matched_vertical_readings_magnitude second
    secondRight.anchors secondRight.offsets rightDomain.patch.cell_refines second.accurate.le trace vertex
  simp only [-eq_self, -iff_self, MatchedVerticalSidePreparation.wholeMagnitude, Aggregate.countCoordinate_eq]
  refine ⟨?_, secondBound.trans (Purelib.Data.Rat.Fraction.Order.Basic.le_max_right _ _)⟩
  change Data.Gaussian.Basic.Canonical.normSq (Data.Gaussian.Basic.conj ((trace.rightReadings
    firstRight.anchors firstRight.offsets).values vertex) -
    Data.Gaussian.Basic.conj ((trace.rightReadings firstRight.anchors firstRight.offsets).values 0)) ≤ _
  rw [←
    conjugate_sub,
    ← Data.Gaussian.Norm.Basic.normSq_eq_canonical, Data.Gaussian.Norm.Basic.normSq_conj,
    Data.Gaussian.Norm.Basic.normSq_eq_canonical]
  exact firstBound.trans (Purelib.Data.Rat.Fraction.Order.Basic.le_max_left _ _)

/-- The actual vertical subrectangle boundary areas and retained owner joins satisfy the original conjugate comparison
target after the exact endpoint correction. -/
theorem conjugate_boundary_accurate (assembled : MatchedVerticalSidePreparation.AreaRequest preparation
  firstDifferential secondDifferential firstSheet secondSheet target floor)
    {stage : Nat} (later : assembled.index ≤ stage)
    (firstLeft : PrimitiveData.DomainPrimitives leftDomain firstDifferential stage)
    (firstRight : PrimitiveData.DomainPrimitives rightDomain firstDifferential stage)
    (secondLeft : PrimitiveData.DomainPrimitives leftDomain secondDifferential stage)
    (secondRight : PrimitiveData.DomainPrimitives rightDomain secondDifferential stage)
    (left : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex),
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex),
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩)) :
    let leftValue := fun column row point => (⟨conj (firstLeft.anchors.alignedValue firstLeft.offsets column row point),
      secondLeft.anchors.alignedValue secondLeft.offsets column row point⟩ : Stokes.PrimitivePoint)
    let rightValue := fun column row point => (⟨conj (firstRight.anchors.alignedValue firstRight.offsets column row
      point),
      secondRight.anchors.alignedValue secondRight.offsets column row point⟩ : Stokes.PrimitivePoint)
    Data.Gaussian.Norm.Basic.normSq (((side.leftArea leftValue depth + side.leftJoins leftValue) -
      (side.rightArea rightValue depth + side.rightJoins rightValue)) - (left.endpoint - right.endpoint)) < target := by
  intro leftValue rightValue
  have leftArea : left.originalArea = side.leftArea leftValue depth + side.leftJoins leftValue := by
    rw [left.originalArea_eq]
    have equal := trace.left_area leftValue
    unfold CenteredBilinearPath.area at equal ⊢
    simp only [-eq_self, -iff_self, trace.leftReadings_value]
    exact equal
  have rightArea : right.originalArea = side.rightArea rightValue depth + side.rightJoins rightValue := by
    rw [right.originalArea_eq]
    have equal := trace.right_area rightValue
    unfold CenteredBilinearPath.area at equal ⊢
    simp only [-eq_self, -iff_self, trace.rightReadings_value]
    exact equal
  have estimate :=
    conjugate_accurate
    assembled later firstLeft firstRight secondLeft secondRight left right
  rw [leftArea, rightArea] at estimate
  exact estimate

end MatchedVerticalSidePreparation.AreaRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateRequest
