module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Roots.State.Raw

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
public import Purelib.Curves.Hyperelliptic.Integration.RectangularPerimeterLengths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Paths.RectangularHorizontalTraceLengths
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Paths.RectangularVerticalTraceLengths
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonSideArea
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PerimeterGeometry
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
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
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.Newton.Band.Basic

open Purelib.Roots.Newton

open Purelib.Geometry.Rectangle.Partition

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Integration.RectangularPerimeterLengths

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Roots.State

open Purelib.Topology.Polygon

@[expose] public section

/-! Full Newton bounds on retained domain perimeter traces. Both components
are read from the supplied domain primitives with their actual owner offsets. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonDomainPerimeterArea
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (SameSide)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation (SideGeometry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation.SideGeometry (Request)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation.SideGeometry (bottom top left right)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter (Centered)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {sheet : Fin 2} (domain : PeriodDomain models sheet)
  {cuts : GridCuts domain.geometry}
  {mesh : RectangularObservationMesh.ObservationMesh cuts face.cell.box}
  {left right : Differential genus}

namespace SideGeometry

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation.SideGeometry
/-- Construct the request from geometry before acquiring any numerical bank. -/
def bottomRequest (traces : PerimeterTraces mesh) (left right :
  Differential genus)
    {allowance : Fraction.Rational} (budget : LengthErrorBudget traces.bottom.vertices.rest.length
      allowance) :=
  Request.build (SideGeometry.bottom domain traces) domain left right budget.tolerance
    budget.tolerance_positive

/-- The actual bottom perimeter's centered paired area satisfies the retained Newton density and horizontal-length
budget. -/
theorem bottom_area_bound (traces : PerimeterTraces mesh) (lengths :
  Lengths traces)
    {allowance density : Fraction.Rational} (budget : LengthErrorBudget traces.bottom.vertices.rest.length
      allowance)
    (references : Request (SideGeometry.bottom domain traces) domain left right budget.tolerance)
    {bandAmbient : Box} {current : Raw.RawWindingState curve.polynomial bandAmbient}
    {profile : NewtonBandBounds.Profile curve.squarefree current.box}
    {leftProfile : NewtonBandDifferentials.DifferentialProfile profile left.exponent}
    {rightProfile : NewtonBandDifferentials.DifferentialProfile profile right.exponent}
    {leftTarget rightTarget : Fraction.Rational}
    (leftBand : PreparedBandRequest leftProfile leftTarget)
    (rightBand : PreparedBandRequest rightProfile rightTarget)
    (leftInside : ∀ vertex, leftBand.sample.output.box.Contains (traces.bottom.point vertex))
    (leftSide : ∀ first last, SameSide leftBand.sample.output.box (traces.bottom.point first)
      (traces.bottom.point last))
    (rightInside : ∀ vertex, rightBand.sample.output.box.Contains (traces.bottom.point vertex))
    (rightSide : ∀ first last, SameSide rightBand.sample.output.box (traces.bottom.point first)
      (traces.bottom.point last))
    (densityNonnegative : 0 ≤ density)
    (leftDensity : PreparedNewtonBandSamples.Sample.preparedDensity leftBand.sample leftProfile leftBand.error ≤
      density)
    (rightDensity : PreparedNewtonBandSamples.Sample.preparedDensity rightBand.sample rightProfile rightBand.error ≤
      density)
    {index : Nat} (later : references.index ≤ index)
    (leftData : DomainPrimitives domain left index) (rightData : DomainPrimitives domain
      right index)
    (samples : RectangularCenteredPerimeter.Centered traces (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))) :
    Basic.normSq samples.bottom.centeredArea ≤
      4 * (3 * budget.tolerance + 4 * density * leftBand.sample.output.box.diagonalSq) * (4 * density + 3) *
        (face.cell.box.xUpper - face.cell.box.xLower + allowance)^2 := by
  have bound := NewtonSideArea.area_bound budget references leftBand rightBand
    (fun vertex => leftInside (traces.bottom.vertices.indexed vertex))
    (fun first last => leftSide (traces.bottom.vertices.indexed first) (traces.bottom.vertices.indexed last))
    (fun vertex => rightInside (traces.bottom.vertices.indexed vertex))
    (fun first last => rightSide (traces.bottom.vertices.indexed first) (traces.bottom.vertices.indexed last))
    densityNonnegative leftDensity rightDensity later leftData rightData
    (traces.bottom.leftReadings leftData.anchors leftData.offsets)
    (traces.bottom.leftReadings rightData.anchors rightData.offsets)
    (values := fun vertex => traces.bottom.leftValue (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))
      (traces.bottom.vertices.indexed vertex))
    (fun vertex => by
      rw [traces.bottom.leftReadings_value, traces.bottom.leftReadings_value]
      rfl)
    samples.bottom lengths.bottom.values lengths.bottom.nonnegative (fun edge => by
      rw [Basic.normSq_eq_canonical]
      exact RectangularHorizontalTraceLengths.length_movement traces.bottom lengths.bottom edge)
  rw [← lengths.bottom.total_eq, Lengths.bottom_total lengths] at bound
  exact bound

/-- Construct the request from geometry before acquiring any numerical bank. -/
def topRequest (traces : PerimeterTraces mesh) (left right : Differential
  genus)
    {allowance : Fraction.Rational} (budget : LengthErrorBudget traces.top.vertices.rest.length allowance)
      :=
  Request.build (SideGeometry.top domain traces) domain left right budget.tolerance
    budget.tolerance_positive

/-- The actual top perimeter's centered paired area satisfies the retained Newton density and horizontal-length budget.
-/
theorem top_area_bound (traces : PerimeterTraces mesh) (lengths :
  Lengths traces)
    {allowance density : Fraction.Rational} (budget : LengthErrorBudget traces.top.vertices.rest.length
      allowance)
    (references : Request (SideGeometry.top domain traces) domain left right budget.tolerance)
    {bandAmbient : Box} {current : Raw.RawWindingState curve.polynomial bandAmbient}
    {profile : NewtonBandBounds.Profile curve.squarefree current.box}
    {leftProfile : NewtonBandDifferentials.DifferentialProfile profile left.exponent}
    {rightProfile : NewtonBandDifferentials.DifferentialProfile profile right.exponent}
    {leftTarget rightTarget : Fraction.Rational}
    (leftBand : PreparedBandRequest leftProfile leftTarget)
    (rightBand : PreparedBandRequest rightProfile rightTarget)
    (leftInside : ∀ vertex, leftBand.sample.output.box.Contains (traces.top.point vertex))
    (leftSide : ∀ first last, SameSide leftBand.sample.output.box (traces.top.point first)
      (traces.top.point last))
    (rightInside : ∀ vertex, rightBand.sample.output.box.Contains (traces.top.point vertex))
    (rightSide : ∀ first last, SameSide rightBand.sample.output.box (traces.top.point first)
      (traces.top.point last))
    (densityNonnegative : 0 ≤ density)
    (leftDensity : PreparedNewtonBandSamples.Sample.preparedDensity leftBand.sample leftProfile leftBand.error ≤
      density)
    (rightDensity : PreparedNewtonBandSamples.Sample.preparedDensity rightBand.sample rightProfile rightBand.error ≤
      density)
    {index : Nat} (later : references.index ≤ index)
    (leftData : DomainPrimitives domain left index) (rightData : DomainPrimitives domain
      right index)
    (samples : RectangularCenteredPerimeter.Centered traces (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))) :
    Basic.normSq samples.top.centeredArea ≤
      4 * (3 * budget.tolerance + 4 * density * leftBand.sample.output.box.diagonalSq) * (4 * density + 3) *
        (face.cell.box.xUpper - face.cell.box.xLower + allowance)^2 := by
  have bound := NewtonSideArea.area_bound budget references leftBand rightBand
    (fun vertex => leftInside (traces.top.vertices.indexed vertex))
    (fun first last => leftSide (traces.top.vertices.indexed first) (traces.top.vertices.indexed last))
    (fun vertex => rightInside (traces.top.vertices.indexed vertex))
    (fun first last => rightSide (traces.top.vertices.indexed first) (traces.top.vertices.indexed last))
    densityNonnegative leftDensity rightDensity later leftData rightData
    (traces.top.leftReadings leftData.anchors leftData.offsets)
    (traces.top.leftReadings rightData.anchors rightData.offsets)
    (values := fun vertex => traces.top.leftValue (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))
      (traces.top.vertices.indexed vertex))
    (fun vertex => by
      rw [traces.top.leftReadings_value, traces.top.leftReadings_value]
      rfl)
    samples.top lengths.top.values lengths.top.nonnegative (fun edge => by
      rw [Basic.normSq_eq_canonical]
      exact RectangularHorizontalTraceLengths.length_movement traces.top lengths.top edge)
  rw [← lengths.top.total_eq, Lengths.top_total lengths] at bound
  exact bound

/-- Construct the request from geometry before acquiring any numerical bank. -/
def leftRequest (traces : PerimeterTraces mesh) (left right :
  Differential genus)
    {allowance : Fraction.Rational} (budget : LengthErrorBudget traces.left.vertices.rest.length
      allowance) :=
  Request.build (SideGeometry.left domain traces) domain left right budget.tolerance
    budget.tolerance_positive

/-- The actual left perimeter's centered paired area satisfies the retained Newton density and vertical-length budget.
-/
theorem left_area_bound (traces : PerimeterTraces mesh) (lengths :
  Lengths traces)
    {allowance density : Fraction.Rational} (budget : LengthErrorBudget traces.left.vertices.rest.length
      allowance)
    (references : Request (SideGeometry.left domain traces) domain left right budget.tolerance)
    {bandAmbient : Box} {current : Raw.RawWindingState curve.polynomial bandAmbient}
    {profile : NewtonBandBounds.Profile curve.squarefree current.box}
    {leftProfile : NewtonBandDifferentials.DifferentialProfile profile left.exponent}
    {rightProfile : NewtonBandDifferentials.DifferentialProfile profile right.exponent}
    {leftTarget rightTarget : Fraction.Rational}
    (leftBand : PreparedBandRequest leftProfile leftTarget)
    (rightBand : PreparedBandRequest rightProfile rightTarget)
    (leftInside : ∀ vertex, leftBand.sample.output.box.Contains (traces.left.point vertex))
    (leftSide : ∀ first last, SameSide leftBand.sample.output.box (traces.left.point first)
      (traces.left.point last))
    (rightInside : ∀ vertex, rightBand.sample.output.box.Contains (traces.left.point vertex))
    (rightSide : ∀ first last, SameSide rightBand.sample.output.box (traces.left.point first)
      (traces.left.point last))
    (densityNonnegative : 0 ≤ density)
    (leftDensity : PreparedNewtonBandSamples.Sample.preparedDensity leftBand.sample leftProfile leftBand.error ≤
      density)
    (rightDensity : PreparedNewtonBandSamples.Sample.preparedDensity rightBand.sample rightProfile rightBand.error ≤
      density)
    {index : Nat} (later : references.index ≤ index)
    (leftData : DomainPrimitives domain left index) (rightData : DomainPrimitives domain
      right index)
    (samples : RectangularCenteredPerimeter.Centered traces (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))) :
    Basic.normSq samples.left.centeredArea ≤
      4 * (3 * budget.tolerance + 4 * density * leftBand.sample.output.box.diagonalSq) * (4 * density + 3) *
        (face.cell.box.yUpper - face.cell.box.yLower + allowance)^2 := by
  have bound := NewtonSideArea.area_bound budget references leftBand rightBand
    (fun vertex => leftInside (traces.left.vertices.indexed vertex))
    (fun first last => leftSide (traces.left.vertices.indexed first) (traces.left.vertices.indexed last))
    (fun vertex => rightInside (traces.left.vertices.indexed vertex))
    (fun first last => rightSide (traces.left.vertices.indexed first) (traces.left.vertices.indexed last))
    densityNonnegative leftDensity rightDensity later leftData rightData
    (traces.left.leftReadings leftData.anchors leftData.offsets)
    (traces.left.leftReadings rightData.anchors rightData.offsets)
    (values := fun vertex => traces.left.leftValue (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))
      (traces.left.vertices.indexed vertex))
    (fun vertex => by
      rw [traces.left.leftReadings_value, traces.left.leftReadings_value]
      rfl)
    samples.left lengths.left.values lengths.left.nonnegative (fun edge => by
      rw [Basic.normSq_eq_canonical]
      exact RectangularVerticalTraceLengths.length_movement traces.left lengths.left edge)
  rw [← lengths.left.total_eq, Lengths.left_total lengths] at bound
  exact bound

/-- Construct the request from geometry before acquiring any numerical bank. -/
def rightRequest (traces : PerimeterTraces mesh) (left right :
  Differential genus)
    {allowance : Fraction.Rational} (budget : LengthErrorBudget traces.right.vertices.rest.length
      allowance) :=
  Request.build (SideGeometry.right domain traces) domain left right budget.tolerance
    budget.tolerance_positive

/-- The actual right perimeter's centered paired area satisfies the retained Newton density and vertical-length budget.
-/
theorem right_area_bound (traces : PerimeterTraces mesh) (lengths :
  Lengths traces)
    {allowance density : Fraction.Rational} (budget : LengthErrorBudget traces.right.vertices.rest.length
      allowance)
    (references : Request (SideGeometry.right domain traces) domain left right budget.tolerance)
    {bandAmbient : Box} {current : Raw.RawWindingState curve.polynomial bandAmbient}
    {profile : NewtonBandBounds.Profile curve.squarefree current.box}
    {leftProfile : NewtonBandDifferentials.DifferentialProfile profile left.exponent}
    {rightProfile : NewtonBandDifferentials.DifferentialProfile profile right.exponent}
    {leftTarget rightTarget : Fraction.Rational}
    (leftBand : PreparedBandRequest leftProfile leftTarget)
    (rightBand : PreparedBandRequest rightProfile rightTarget)
    (leftInside : ∀ vertex, leftBand.sample.output.box.Contains (traces.right.point vertex))
    (leftSide : ∀ first last, SameSide leftBand.sample.output.box (traces.right.point first)
      (traces.right.point last))
    (rightInside : ∀ vertex, rightBand.sample.output.box.Contains (traces.right.point vertex))
    (rightSide : ∀ first last, SameSide rightBand.sample.output.box (traces.right.point first)
      (traces.right.point last))
    (densityNonnegative : 0 ≤ density)
    (leftDensity : PreparedNewtonBandSamples.Sample.preparedDensity leftBand.sample leftProfile leftBand.error ≤
      density)
    (rightDensity : PreparedNewtonBandSamples.Sample.preparedDensity rightBand.sample rightProfile rightBand.error ≤
      density)
    {index : Nat} (later : references.index ≤ index)
    (leftData : DomainPrimitives domain left index) (rightData : DomainPrimitives domain
      right index)
    (samples : RectangularCenteredPerimeter.Centered traces (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))) :
    Basic.normSq samples.right.centeredArea ≤
      4 * (3 * budget.tolerance + 4 * density * leftBand.sample.output.box.diagonalSq) * (4 * density + 3) *
        (face.cell.box.yUpper - face.cell.box.yLower + allowance)^2 := by
  have bound := NewtonSideArea.area_bound budget references leftBand rightBand
    (fun vertex => leftInside (traces.right.vertices.indexed vertex))
    (fun first last => leftSide (traces.right.vertices.indexed first) (traces.right.vertices.indexed last))
    (fun vertex => rightInside (traces.right.vertices.indexed vertex))
    (fun first last => rightSide (traces.right.vertices.indexed first) (traces.right.vertices.indexed last))
    densityNonnegative leftDensity rightDensity later leftData rightData
    (traces.right.leftReadings leftData.anchors leftData.offsets)
    (traces.right.leftReadings rightData.anchors rightData.offsets)
    (values := fun vertex => traces.right.leftValue (fun column row point =>
      (⟨leftData.anchors.alignedValue leftData.offsets column row point,
        rightData.anchors.alignedValue rightData.offsets column row point⟩ : PrimitivePoint))
      (traces.right.vertices.indexed vertex))
    (fun vertex => by
      rw [traces.right.leftReadings_value, traces.right.leftReadings_value]
      rfl)
    samples.right lengths.right.values lengths.right.nonnegative (fun edge => by
      rw [Basic.normSq_eq_canonical]
      exact RectangularVerticalTraceLengths.length_movement traces.right lengths.right edge)
  rw [← lengths.right.total_eq, Lengths.right_total lengths] at bound
  exact bound

end SideGeometry
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonDomainPerimeterArea
