module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
public import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerReadingBounds
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerReadingBounds

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide

@[expose] public section

/-! Perimeter endpoint owners compare to the fixed period corners, with no
factor depending on the number of trace subdivisions. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PerimeterCornerReadings
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners.FaceCorners
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {sheet : Fin 2} {domain : PeriodDomain models sheet}
    {differential : Differential genus}
  {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds face.clearance
    (Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator differential)}
  {target : InverseRootPolynomial.Coordinate}
  {mesh : ObservationMesh domain.cuts face.cell.box}

/-- The retained bottom perimeter's first owner reading differs from the fixed lower-left corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_bottom_first_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.bottom.leftReadings cached.anchors cached.offsets).values 0 -
      cached.corners.values 0) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.bottom (traces.bottom.vertices.indexed 0) =
    FaceCorners.point face.cell.box 0
  exact RectangularCenteredPerimeter.bottom_first_point traces

/-- The retained bottom perimeter's last owner reading differs from the fixed lower-right corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_bottom_last_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.bottom.leftReadings cached.anchors cached.offsets).values
      (Fin.last traces.bottom.vertices.rest.length) -
      cached.corners.values 1) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.bottom (traces.bottom.vertices.indexed (Fin.last traces.bottom.vertices.rest.length)) =
    FaceCorners.point face.cell.box 1
  exact RectangularCenteredPerimeter.bottom_last_point traces

/-- The retained top perimeter's first owner reading differs from the fixed upper-left corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_top_first_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.top.leftReadings cached.anchors cached.offsets).values 0 -
      cached.corners.values 3) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.top (traces.top.vertices.indexed 0) =
    FaceCorners.point face.cell.box 3
  exact RectangularCenteredPerimeter.top_first_point traces

/-- The retained top perimeter's last owner reading differs from the fixed upper-right corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_top_last_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.top.leftReadings cached.anchors cached.offsets).values (Fin.last
      traces.top.vertices.rest.length) -
      cached.corners.values 2) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.top (traces.top.vertices.indexed (Fin.last traces.top.vertices.rest.length)) =
    FaceCorners.point face.cell.box 2
  exact RectangularCenteredPerimeter.top_last_point traces

/-- The retained left perimeter's first owner reading differs from the fixed lower-left corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_left_first_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.left.leftReadings cached.anchors cached.offsets).values 0 -
      cached.corners.values 0) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.left (traces.left.vertices.indexed 0) =
    FaceCorners.point face.cell.box 0
  exact RectangularCenteredPerimeter.left_first_point traces

/-- The retained left perimeter's last owner reading differs from the fixed upper-left corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_left_last_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.left.leftReadings cached.anchors cached.offsets).values (Fin.last
      traces.left.vertices.rest.length) -
      cached.corners.values 3) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.left (traces.left.vertices.indexed (Fin.last traces.left.vertices.rest.length)) =
    FaceCorners.point face.cell.box 3
  exact RectangularCenteredPerimeter.left_last_point traces

/-- The retained right perimeter's first owner reading differs from the fixed lower-right corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_right_first_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.right.leftReadings cached.anchors cached.offsets).values 0 -
      cached.corners.values 1) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.right (traces.right.vertices.indexed 0) =
    FaceCorners.point face.cell.box 1
  exact RectangularCenteredPerimeter.right_first_point traces

/-- The retained right perimeter's last owner reading differs from the fixed upper-right corner value by at most four
times the paid global overlap bound. -/
theorem perimeter_right_last_bound
    (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds domain.steps target)
    (cached : PrimitiveData.DomainPrimitives domain differential request.index) (traces :
      PerimeterTraces mesh) :
    Basic.normSq ((traces.right.leftReadings cached.anchors cached.offsets).values (Fin.last
      traces.right.vertices.rest.length) -
      cached.corners.values 2) ≤ 4 * request.globalBound := by
  apply DomainPrimitives.reading_corner_bound request cached
  change Trace.point traces.right (traces.right.vertices.indexed (Fin.last traces.right.vertices.rest.length)) =
    FaceCorners.point face.cell.box 2
  exact RectangularCenteredPerimeter.right_last_point traces

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PerimeterCornerReadings
