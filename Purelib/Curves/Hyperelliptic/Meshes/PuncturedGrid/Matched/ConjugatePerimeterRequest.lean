module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SideAreaRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SidePreparation
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugateRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateRequest
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
public import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Curves.Hyperelliptic.Integration.RectangularMatchedPerimeter
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Integration.Periods
open Purelib.Integration.Readings

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

open Purelib

@[expose] public section

/-! Conjugate energy accuracy on actual cached subrectangle perimeters.
Owner jumps and endpoint corrections are retained in the comparison. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugatePerimeterRequest

open _root_.Purelib.Data.Gaussian.Basic (conj)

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

section
variable {leftBox rightBox : Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {height : Fraction.Rational}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide leftMesh rightMesh
    (Fin.cast leftMesh.boundaryRows_eq (Fin.last leftMesh.boundaryRows))
    (Fin.cast rightMesh.boundaryRows_eq 0) height}
  {trace : side.Trace leftMesh.depth}
  {preparation : SidePreparation.MatchedSidePreparation trace}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The actual top-minus-bottom perimeter difference satisfies the conjugate comparison target with both original
endpoint corrections retained. -/
theorem MatchedSidePreparation.AreaRequest.conjugate_top_sub_bottom_accurate
    (assembled : SideAreaRequest.MatchedSidePreparation.AreaRequest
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
    (left : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex),
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex),
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩))
    (depthEq : leftMesh.depth = rightMesh.depth)
    (leftEdge : height = leftMesh.partition.y.intervals[Fin.cast leftMesh.boundaryRows_eq (Fin.last
      leftMesh.boundaryRows)].upper)
    (rightEdge : height = rightMesh.partition.y.intervals[Fin.cast rightMesh.boundaryRows_eq 0].lower)
    (leftAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly leftMesh
      (fun column row point => ⟨conj (firstLeft.anchors.alignedValue firstLeft.offsets column row point),
        secondLeft.anchors.alignedValue secondLeft.offsets column row point⟩))
    (rightAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly rightMesh
      (fun column row point => ⟨conj (firstRight.anchors.alignedValue firstRight.offsets column row point),
        secondRight.anchors.alignedValue secondRight.offsets column row point⟩))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter) :
    Gaussian.Norm.Basic.normSq ((leftPerimeter.top - rightPerimeter.bottom) - (left.endpoint - right.endpoint))
      < target := by
  have estimate :=
    ConjugateRequest.MatchedSidePreparation.AreaRequest.conjugate_boundary_accurate
    assembled later firstLeft firstRight secondLeft secondRight left right
  dsimp only at estimate
  rw [side.left_boundary_eq_top _ leftAssembly leftPerimeter leftEdge] at estimate
  have depthReadback := congrArg (side.rightArea
    (fun column row point => (⟨conj (firstRight.anchors.alignedValue firstRight.offsets column row point),
      secondRight.anchors.alignedValue secondRight.offsets column row point⟩ : Topology.Polygon.Stokes.PrimitivePoint)))
        depthEq
  rw [depthReadback, side.right_boundary_eq_bottom _ rightAssembly rightPerimeter rightEdge] at estimate
  exact estimate

end

section
variable {leftBox rightBox : Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {horizontal : Fraction.Rational}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide leftMesh rightMesh
    (Fin.cast leftMesh.boundaryColumns_eq (Fin.last leftMesh.boundaryColumns))
    (Fin.cast rightMesh.boundaryColumns_eq 0) horizontal}
  {trace : side.Trace leftMesh.depth}
  {preparation : VerticalSidePreparation.MatchedVerticalSidePreparation
    trace}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The actual right-minus-left perimeter difference satisfies the conjugate comparison target with both original
endpoint corrections retained. -/
theorem MatchedVerticalSidePreparation.AreaRequest.conjugate_right_sub_left_accurate
    (assembled :
      VerticalSideAreaRequest.MatchedVerticalSidePreparation.AreaRequest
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
    (left : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex),
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : CenteredBilinearPath.Sample (fun vertex => ⟨conj ((trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex),
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩))
    (depthEq : leftMesh.depth = rightMesh.depth)
    (leftEdge : horizontal = leftMesh.partition.x.intervals[Fin.cast leftMesh.boundaryColumns_eq (Fin.last
      leftMesh.boundaryColumns)].upper)
    (rightEdge : horizontal = rightMesh.partition.x.intervals[Fin.cast rightMesh.boundaryColumns_eq 0].lower)
    (leftAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly leftMesh
      (fun column row point => ⟨conj (firstLeft.anchors.alignedValue firstLeft.offsets column row point),
        secondLeft.anchors.alignedValue secondLeft.offsets column row point⟩))
    (rightAssembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly rightMesh
      (fun column row point => ⟨conj (firstRight.anchors.alignedValue firstRight.offsets column row point),
        secondRight.anchors.alignedValue secondRight.offsets column row point⟩))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter) :
    Gaussian.Norm.Basic.normSq ((leftPerimeter.right - rightPerimeter.left) - (left.endpoint - right.endpoint))
      < target := by
  have estimate :=
    VerticalConjugateRequest.MatchedVerticalSidePreparation.AreaRequest.conjugate_boundary_accurate
    assembled later firstLeft firstRight secondLeft secondRight left right
  dsimp only at estimate
  rw [side.left_boundary_eq_right _ leftAssembly leftPerimeter leftEdge] at estimate
  have depthReadback := congrArg (side.rightArea
    (fun column row point => (⟨conj (firstRight.anchors.alignedValue firstRight.offsets column row point),
      secondRight.anchors.alignedValue secondRight.offsets column row point⟩ : Topology.Polygon.Stokes.PrimitivePoint)))
        depthEq
  rw [depthReadback, side.right_boundary_eq_left _ rightAssembly rightPerimeter rightEdge] at estimate
  exact estimate

end

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugatePerimeterRequest
