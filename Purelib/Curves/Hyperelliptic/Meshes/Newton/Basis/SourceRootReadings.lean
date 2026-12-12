module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceSurfaceAcquisition
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Curves

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

public section

/-! Acquire the root-side source readings and radial fan data at computed finite stages. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceRootReadings

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    InverseRootPolynomial.Coordinate}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured} {differential : Differentials.Basic.Differential
    genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedSurfaceRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes

variable {whole :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {previous :
  CommonCuts domains}
  {selected : SourceCuts whole previous}
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  {request : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget}
  {retained : Basis.Preparation.CommonBasisPreparation prepared} {index :
    Nat} {inputs : retained.Inputs index}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
  (schedules : Basis.SurfaceRunSchedules.RequestedSurfaceRuns.Schedules
    selected request retained inputs requested minimum)

variable {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original} {partitions :
  Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {surfaceCoarse : (sheet : Fin 2) → Topology.NewtonRequestedSurfaceEnergy.SurfaceMeshes partitions domains sheet}
  {surfaceFixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet}
    {surfaceTarget : InverseRootPolynomial.Coordinate}
  (initialSurface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests surfaceCoarse surfaceFixed
    surfaceTarget)

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  (basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds)
  (energyTarget coefficientTarget : InverseRootPolynomial.Coordinate) (traceFloor sourceFloor : Nat)

namespace SourceSurfaceAcquisition
variable {schedules initialSurface basis energyTarget coefficientTarget traceFloor sourceFloor}
  (acquired : SourceSurfaceAcquisition
    schedules initialSurface basis energyTarget coefficientTarget traceFloor sourceFloor)
  {box : Rational.Box}
  (capSample : Charts.Reciprocal.Cap.Primitives.Sample cap differential acquired.index box)
  (polynomials : CapBasisEnergy.RegularBasisPolynomials cap acquired.index
    box)
  (energyFloor : Nat)

/-- Retain the numerical source readings, radial fans and parameters at their computed stages. -/
structure RootReadings where
  /-- The original source plans using the retained cap sample, basis polynomials and minimum depth. -/ plans :
    acquired.request.Plans capSample polynomials minimum
  /-- The computed numerical stage paying the retained source plans. -/ readingIndex : Nat
  /-- The reading stage is exactly the stage calculated by the original source request. -/ reading_eq : readingIndex =
    acquired.request.readingStage plans
  /-- The acquired numerical source readings on the exact retained input bank and plans. -/ readings :
    Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    acquired.request.schedule.bank plans acquired.source.inputs readingIndex
  /-- The prepared radial fans indexed by the retained source readings and energy floor. -/ fans :
    Basis.Connection.CommonBasisRequest.FanPreparation acquired.request
    plans acquired.source.inputs readings energyFloor
  /-- The common radial depth computed from these exact prepared fans. -/ radialDepth : Nat
  /-- The radial depth is exactly the finite maximum computed by the retained fan bank. -/ radial_eq : radialDepth =
    fans.depth retained.anchors retained.sources acquired.request.schedule.bank plans acquired.source.inputs readings
  /-- The cached radial subdivision parameters at the computed common depth. -/ parameters :
    Path.Dyadic.RadialTriangles.Parameters radialDepth

constructive_injectivity RootReadings

namespace RootReadings

/-- Source and radial stages are computed once before any coefficient vector is evaluated. -/
@[expose] def build (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :
    RootReadings
      acquired capSample polynomials energyFloor := by
  let plans := acquired.request.plans capSample polynomials minimum
  let readingIndex := acquired.request.readingStage plans
  let readings := acquired.request.acquire capSample polynomials plans acquired.source.inputs branch acquired.request_le
    readingIndex (Nat.le_refl _)
  let fans := Basis.Connection.CommonBasisRequest.prepareFans
    acquired.request plans acquired.source.inputs readings energyFloor
  let radialDepth := fans.depth retained.anchors retained.sources acquired.request.schedule.bank plans
    acquired.source.inputs readings
  exact ⟨plans, readingIndex, rfl, readings, fans, radialDepth, rfl, Path.Dyadic.RadialTriangles.Parameters.build
    radialDepth⟩

variable {acquired capSample polynomials energyFloor}
  (readings :
    RootReadings
    acquired capSample polynomials energyFloor)

/-- Evaluate coefficients on the retained source bank and radial parameters. -/
@[expose] def sample (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
    (_branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :
    Basis.Connection.CommonBasisRequest.Sampled readings.fans coefficients
      readings.radialDepth :=
  Basis.Connection.CommonBasisRequest.sample acquired.request
    readings.plans acquired.source.inputs readings.readings readings.fans coefficients readings.parameters _branch
    readings.reading_eq.symm.le readings.radial_eq.symm.le

end RootReadings
end SourceSurfaceAcquisition
end RequestedSurfaceRuns
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceRootReadings
