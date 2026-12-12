module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SidePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
public import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugateEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateEnergy
import Purelib.Curves.Hyperelliptic.Integration.RectangularMatchedCenteredPerimeters
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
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
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames

open Purelib.Integration.Readings

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Geometry.Rectangle.Partition

open Purelib.Integration.Readings.RectangularMatchedObservationSides

open Purelib.Integration.Periods.CenteredBilinearPath

public section

/-! Homogeneous contact requests control the actual retained owned perimeter
samples, using the same local primitive banks and all endpoint corrections. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched

open Purelib.Algebra
open Purelib.Curves
open Purelib.Data
open Purelib.Geometry
open Purelib.Curves.Hyperelliptic
open Purelib.Roots
open Purelib
open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces (topOwned bottomOwned rightOwned leftOwned)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {firstFace lastFace :
      Meshes.PuncturedGridFaces.RegularFace
    bank}
  {firstModels : Face.InverseModels.BranchCellBank.FaceModels frames firstFace}
    {lastModels : Face.InverseModels.BranchCellBank.FaceModels frames lastFace}
  {start : Gaussian.Basic.Canonical} {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)}
  {leftEntry : Face.Entries.FaceModels.Entry firstModels start owner} {rightEntry :
    Face.Entries.FaceModels.Entry lastModels start owner}
  {leftDomain : Face.Periods.PeriodDomain firstModels leftEntry.sheet} {rightDomain :
    Face.Periods.PeriodDomain lastModels rightEntry.sheet}
  {firstDifferential secondDifferential : Differentials.Basic.Differential genus} {firstSheet secondSheet
    : Fin 2}

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

namespace OwnedEnergy.MatchedEnergy

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

/-- The homogeneous conjugate pair of aligned primitive readings on the same original domain and coefficient vector. -/
@[expose] def values {stage : Nat}
    (data : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives leftDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (coefficients : Fin genus → Gaussian.Basic.Canonical)
    (column row : Fin (leftDomain.steps + 1)) (point : Gaussian.Basic.Canonical) : PrimitivePoint :=
  ⟨sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj ((data
    i).anchors.alignedValue (data i).offsets column row point)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (data i).anchors.alignedValue (data i).offsets column row point)⟩

end OwnedEnergy.MatchedEnergy

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
attribute [local congr] FiniteSum.Fin.sumFin_congr

section
variable {leftBox rightBox : Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {coordinate : InverseRootPolynomial.Coordinate}
  {side : ObservationMesh.MatchedHorizontalSide leftMesh rightMesh
    (Fin.cast leftMesh.boundaryRows_eq (Fin.last leftMesh.boundaryRows))
    (Fin.cast rightMesh.boundaryRows_eq 0) coordinate}
  {depth : Nat} {trace : side.Trace depth}
  {preparation : SidePreparation.MatchedSidePreparation trace}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The original horizontal contact request bounds the actual owned top-minus-bottom centered energy difference with the
same homogeneous coefficient factor. -/
theorem
  ConjugateEnergy.MatchedSidePreparation.EnergyRequest.owned_accurate
    (request : ConjugateEnergy.MatchedSidePreparation.EnergyRequest
      preparation target floor)
    {stage : Nat} (later : request.index ≤ stage)
    (leftData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives leftDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (rightData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives rightDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (coefficients : Fin genus → Gaussian.Basic.Canonical)
    (leftTraces : Paths.RectangularPerimeterTraces.PerimeterTraces leftMesh)
    (rightTraces : Paths.RectangularPerimeterTraces.PerimeterTraces rightMesh)
    (left : Sample (fun vertex => let owner :=
      (Paths.RectangularOwnedPerimeterTraces.topOwned leftTraces).indexed vertex
      OwnedEnergy.MatchedEnergy.values leftData coefficients owner.column
        owner.row owner.point))
    (right : Sample (fun vertex => let owner :=
      (Paths.RectangularOwnedPerimeterTraces.bottomOwned rightTraces).indexed vertex
      OwnedEnergy.MatchedEnergy.values rightData coefficients owner.column
        owner.row owner.point))
    (leftAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly leftMesh
      (OwnedEnergy.MatchedEnergy.values leftData coefficients))
    (rightAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly rightMesh
      (OwnedEnergy.MatchedEnergy.values rightData coefficients))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter)
    (leftDepth : depth = leftMesh.depth) (rightDepth : depth = rightMesh.depth)
    (leftEdge : coordinate = leftBox.yUpper) (rightEdge : coordinate = rightBox.yLower) :
    Gaussian.Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : InverseRootPolynomial.Coordinate)^2 * (FiniteSum.Fin.sumFin (fun i =>
        Gaussian.Norm.Basic.normSq (coefficients i)))^2 * target := by
  let leftReading := Sample.build (fun vertex => (⟨
    FiniteSum.Fin.sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
      ((trace.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.leftReadings (leftData i).anchors (leftData
      i).offsets).values vertex)⟩ : PrimitivePoint))
  let rightReading := Sample.build (fun vertex => (⟨
    FiniteSum.Fin.sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
      ((trace.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.rightReadings (rightData i).anchors (rightData
      i).offsets).values vertex)⟩ : PrimitivePoint))
  let leftMatched := Sample.build (fun vertex => trace.leftValue
    (OwnedEnergy.MatchedEnergy.values leftData coefficients)
    (trace.vertices.indexed vertex))
  let rightMatched := Sample.build (fun vertex => trace.rightValue
    (OwnedEnergy.MatchedEnergy.values rightData coefficients)
    (trace.vertices.indexed vertex))
  have leftEq : leftReading.centeredArea = leftMatched.centeredArea := by
    apply Sample.centeredArea_congr
    intro vertex
    simp only [OwnedEnergy.MatchedEnergy.values,
      ObservationMesh.MatchedHorizontalSide.Trace.leftValue,
      trace.leftReadings_value, -eq_self, -iff_self]
    rfl
  have rightEq : rightReading.centeredArea = rightMatched.centeredArea := by
    apply Sample.centeredArea_congr
    intro vertex
    simp only [OwnedEnergy.MatchedEnergy.values,
      ObservationMesh.MatchedHorizontalSide.Trace.rightValue,
      trace.rightReadings_value, -eq_self, -iff_self]
    rfl
  have leftOwned := Integration.RectangularMatchedCenteredPerimeters.MatchedHorizontalSide.Trace.left_centered_top trace
    (OwnedEnergy.MatchedEnergy.values leftData coefficients) leftMatched
    leftTraces left leftAssembly leftPerimeter leftEdge leftDepth
  have rightOwned := Integration.RectangularMatchedCenteredPerimeters.MatchedHorizontalSide.Trace.right_centered_bottom
    trace (OwnedEnergy.MatchedEnergy.values rightData coefficients)
    rightMatched
    rightTraces right rightAssembly rightPerimeter rightEdge rightDepth
  have bound := request.accurate later leftData rightData coefficients
    (fun _ _ => Sample.build _) (fun _ _ => Sample.build _)
      leftReading rightReading
  rw [leftEq, rightEq, leftOwned, rightOwned] at bound
  exact bound

end

section
variable {leftBox rightBox : Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {coordinate : InverseRootPolynomial.Coordinate}
  {side : ObservationMesh.MatchedVerticalSide leftMesh rightMesh
    (Fin.cast leftMesh.boundaryColumns_eq (Fin.last leftMesh.boundaryColumns))
    (Fin.cast rightMesh.boundaryColumns_eq 0) coordinate}
  {depth : Nat} {trace : side.Trace depth}
  {preparation : VerticalSidePreparation.MatchedVerticalSidePreparation
    trace}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The original vertical contact request bounds the actual owned right-minus-left centered energy difference with the
same homogeneous coefficient factor. -/
theorem
  VerticalConjugateEnergy.MatchedVerticalSidePreparation.EnergyRequest.owned_accurate
    (request :
      VerticalConjugateEnergy.MatchedVerticalSidePreparation.EnergyRequest
      preparation target floor)
    {stage : Nat} (later : request.index ≤ stage)
    (leftData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives leftDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (rightData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives rightDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (coefficients : Fin genus → Gaussian.Basic.Canonical)
    (leftTraces : Paths.RectangularPerimeterTraces.PerimeterTraces leftMesh)
    (rightTraces : Paths.RectangularPerimeterTraces.PerimeterTraces rightMesh)
    (left : Sample (fun vertex => let owner := (rightOwned leftTraces).indexed vertex
      OwnedEnergy.MatchedEnergy.values leftData coefficients owner.column
        owner.row owner.point))
    (right : Sample (fun vertex => let owner := (leftOwned rightTraces).indexed vertex
      OwnedEnergy.MatchedEnergy.values rightData coefficients owner.column
        owner.row owner.point))
    (leftAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly leftMesh
      (OwnedEnergy.MatchedEnergy.values leftData coefficients))
    (rightAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly rightMesh
      (OwnedEnergy.MatchedEnergy.values rightData coefficients))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter)
    (leftDepth : depth = leftMesh.depth) (rightDepth : depth = rightMesh.depth)
    (leftEdge : coordinate = leftBox.xUpper) (rightEdge : coordinate = rightBox.xLower) :
    Gaussian.Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : InverseRootPolynomial.Coordinate)^2 * (FiniteSum.Fin.sumFin (fun i =>
        Gaussian.Norm.Basic.normSq (coefficients i)))^2 * target := by
  let leftReading := Sample.build (fun vertex => (⟨
    FiniteSum.Fin.sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
      ((trace.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.leftReadings (leftData i).anchors (leftData
      i).offsets).values vertex)⟩ : PrimitivePoint))
  let rightReading := Sample.build (fun vertex => (⟨
    FiniteSum.Fin.sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
      ((trace.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)),
    FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.rightReadings (rightData i).anchors (rightData
      i).offsets).values vertex)⟩ : PrimitivePoint))
  let leftMatched := Sample.build (fun vertex => trace.leftValue
    (OwnedEnergy.MatchedEnergy.values leftData coefficients)
    (trace.vertices.indexed vertex))
  let rightMatched := Sample.build (fun vertex => trace.rightValue
    (OwnedEnergy.MatchedEnergy.values rightData coefficients)
    (trace.vertices.indexed vertex))
  have leftEq : leftReading.centeredArea = leftMatched.centeredArea := by
    apply Sample.centeredArea_congr
    intro vertex
    simp only [OwnedEnergy.MatchedEnergy.values,
      ObservationMesh.MatchedVerticalSide.Trace.leftValue,
      trace.leftReadings_value, -eq_self, -iff_self]
    rfl
  have rightEq : rightReading.centeredArea = rightMatched.centeredArea := by
    apply Sample.centeredArea_congr
    intro vertex
    simp only [OwnedEnergy.MatchedEnergy.values,
      ObservationMesh.MatchedVerticalSide.Trace.rightValue,
      trace.rightReadings_value, -eq_self, -iff_self]
    rfl
  have leftOwned := Integration.RectangularMatchedCenteredPerimeters.MatchedVerticalSide.Trace.left_centered_right trace
    (OwnedEnergy.MatchedEnergy.values leftData coefficients) leftMatched
    leftTraces left leftAssembly leftPerimeter leftEdge leftDepth
  have rightOwned := Integration.RectangularMatchedCenteredPerimeters.MatchedVerticalSide.Trace.right_centered_left
    trace (OwnedEnergy.MatchedEnergy.values rightData coefficients)
    rightMatched
    rightTraces right rightAssembly rightPerimeter rightEdge rightDepth
  have bound := request.accurate later leftData rightData coefficients
    (fun _ _ => Sample.build _) (fun _ _ => Sample.build _)
      leftReading rightReading
  rw [leftEq, rightEq, leftOwned, rightOwned] at bound
  exact bound

end

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched
