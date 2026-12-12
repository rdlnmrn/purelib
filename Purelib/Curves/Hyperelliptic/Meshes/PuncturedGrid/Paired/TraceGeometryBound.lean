module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TraceContactBanks
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
public import Purelib.Curves.Hyperelliptic.Integration.RectangularPairedPointBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
public import Purelib.Integration.Readings.RectangularSeamBounds
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.TraceRequest
import Purelib.Curves.Hyperelliptic.Paths.RectangularPairedTraceMagnitude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Topology.Polygon.Stokes

open Purelib.Integration.Periods
open Purelib.Integration.Readings
open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Curves

open Purelib.Data

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

@[expose] public section

/-! The paired prefix request obtains its magnitude from the actual common
trace owners, so no numerical magnitude hypothesis remains. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.TraceGeometryBound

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
  {count : Nat} {firstDifferential secondDifferential : Differentials.Basic.Differential genus}
    {firstSheet secondSheet : Fin 2}

namespace PairedTraceRequest

variable {piece : RectangularPairedSegments.PairedSegmentPiece leftDomain.geometry rightDomain.geometry}
  {trace : Integration.RectangularPairedPointBanks.Trace piece count}
  {firstBank : TraceContactBanks.TraceContactBank leftEntry rightEntry leftDomain
    rightDomain
    (fun vertex => trace.points vertex) firstDifferential firstSheet}
  {secondBank : TraceContactBanks.TraceContactBank leftEntry rightEntry leftDomain
    rightDomain
    (fun vertex => trace.points vertex) secondDifferential secondSheet}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The original paired-trace area comparison is below the target after its actual endpoint correction.

The retained common-trace owners supply both magnitude bounds. -/
theorem trace_accurate
    (firstBounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds lastFace.clearance
      (Readings.PreparedPrimitiveSamples.differentialNumerator firstDifferential))
    (secondBounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds lastFace.clearance
      (Readings.PreparedPrimitiveSamples.differentialNumerator secondDifferential))
    (request : TraceRequest.PairedTraceRequest firstBank secondBank (max
      (RectangularSeamBounds.boundarySlope firstBounds) (RectangularSeamBounds.boundarySlope
      secondBounds)) target floor)
    {stage : Nat} (later : request.index ≤ stage)
    (firstLeft : Face.PrimitiveData.DomainPrimitives leftDomain firstDifferential
      stage)
    (firstRight : Face.PrimitiveData.DomainPrimitives rightDomain firstDifferential
      stage)
    (secondLeft : Face.PrimitiveData.DomainPrimitives leftDomain secondDifferential
      stage)
    (secondRight : Face.PrimitiveData.DomainPrimitives rightDomain secondDifferential
      stage)
    (left : CenteredBilinearPath.Sample (fun vertex => ⟨(trace.leftReadings firstLeft.anchors
      firstLeft.offsets).values vertex,
      (trace.leftReadings secondLeft.anchors secondLeft.offsets).values vertex⟩))
    (right : CenteredBilinearPath.Sample (fun vertex => ⟨(trace.rightReadings firstRight.anchors
      firstRight.offsets).values vertex,
      (trace.rightReadings secondRight.anchors secondRight.offsets).values vertex⟩)) :
    Gaussian.Norm.Basic.normSq ((left.originalArea - right.originalArea) - (left.endpoint - right.endpoint)) <
      target :=
  request.accurate later firstLeft firstRight secondLeft secondRight
    (trace.leftReadings firstLeft.anchors firstLeft.offsets) (trace.rightReadings firstRight.anchors firstRight.offsets)
    (trace.leftReadings secondLeft.anchors secondLeft.offsets) (trace.rightReadings secondRight.anchors
      secondRight.offsets)
    left right (Paths.RectangularPairedTraceMagnitude.paired_right_bound trace
      firstRight.anchors firstRight.offsets secondRight.anchors secondRight.offsets
      firstBounds secondBounds rightDomain.patch.cell_refines right)

end PairedTraceRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.TraceGeometryBound
