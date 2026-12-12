module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularObservationAssembly
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadings
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Polygon.Stokes

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadings

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Integration.Readings.RectangularObservationAssembly

@[expose] public section

/-! Read cached physical samples back to the actual retained perimeter, including endpoint chords. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadback
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences (PairedSourcePlan)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadings
  (Entries original)
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh (ClippedAssembly)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)

open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential other :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrence
    regular domains differential} {target : Coordinate} {minimum
    stage fine index : Nat}
  {box otherBox : Geometry.Rational.Box}
  {sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential stage box}
  {otherSample : Charts.Reciprocal.Cap.Primitives.Sample cap other stage otherBox}
  {plan : PairedSourcePlan occurrence
    other target minimum}

variable {firstBank : FacePrimitiveBank
  differential index domains} {secondBank :
  FacePrimitiveBank other index domains}

open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst)
variable {cuts : GridCuts ((domains.get
  occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).geometry} {meshBox :
  Geometry.Rational.Box}
  {mesh : ObservationMesh cuts meshBox} {depth : Nat}

namespace SharedPhysicalPerimeterReadings

/-- Read the original two face-bank values at the retained grid owner and point, conjugating the first coordinate. -/
def gridValues (firstBank : FacePrimitiveBank differential index domains) (secondBank :
  FacePrimitiveBank other index domains)
    (column row : Fin (((domains.get occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).steps +
      1))
    (point : Gaussian) : PrimitivePoint :=
  let first := (firstBank.get occurrence.sideOccurrence.position).atSheet occurrence.sideOccurrence.sheet
  let second := (secondBank.get occurrence.sideOccurrence.position).atSheet occurrence.sideOccurrence.sheet
  ConjugateIncrementComparison.conjugateFirst ⟨first.anchors.alignedValue first.offsets column row point,
    second.anchors.alignedValue second.offsets column row point⟩

/-- Read the selected rectangle side's already cached perimeter area. -/
def sideArea {assembly : ClippedAssembly mesh
  (gridValues
  firstBank secondBank)} (perimeter : assembly.Perimeter) : GridSide →
  Gaussian
  | .bottom => perimeter.bottom
  | .top => perimeter.top
  | .left => perimeter.left
  | .right => perimeter.right

/-- The sample uses the very owner values of the perimeter assembly. -/
theorem original_area (traces : PerimeterTraces mesh) {side : GridSide}
    (readings : SharedPhysicalPerimeterReadings.Entries traces firstBank secondBank side)
    (assembly : ClippedAssembly mesh
      (gridValues
      firstBank secondBank)) (perimeter : assembly.Perimeter) :
    (SharedPhysicalPerimeterReadings.original traces readings).originalArea =
      sideArea
      perimeter side := by
  have retained := (SharedPhysicalPerimeterReadings.original traces readings).originalArea_eq
  cases side with
  | bottom => exact retained.trans (traces.bottom_area _ assembly perimeter)
  | top => exact retained.trans (traces.top_area _ assembly perimeter)
  | left => exact retained.trans (traces.left_area _ assembly perimeter)
  | right => exact retained.trans (traces.right_area _ assembly perimeter)

/-- Centering removes an actual endpoint chord. Keep that term when transporting the cap estimate to the uncentered
physical boundary. -/
theorem centered_add_endpoint (traces : PerimeterTraces mesh) {side :
  GridSide}
    (readings : SharedPhysicalPerimeterReadings.Entries traces firstBank secondBank side)
    (assembly : ClippedAssembly mesh
      (gridValues
      firstBank secondBank)) (perimeter : assembly.Perimeter) :
    (SharedPhysicalPerimeterReadings.original traces readings).centeredArea + (SharedPhysicalPerimeterReadings.original
      traces readings).endpoint =
      sideArea
      perimeter side :=
  (SharedPhysicalPerimeterReadings.original traces readings).decomposition.symm.trans
    (original_area
    traces readings assembly perimeter)

end SharedPhysicalPerimeterReadings
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadback
