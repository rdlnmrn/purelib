module
import Purelib.Data.Nat.Order
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.NumericalAcquisition
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceRootReadings
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceSurfaceAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PartitionBankCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceEnergy
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalContactRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.BandBoundary
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SpatialAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetRefinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

public section

/-! Compute a common tail for the source comparison, positive surface, contacts and remaining boundary. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Normalization

/-- Nominal six-component coercivity schedule payload, parameterized abstractly so structure generation does not
duplicate the ambient hyperelliptic telescope. -/
structure CoercivityBundle.{u₁, u₂, u₃, u₄, u₅, u₆} (Poly : Type u₁) (Roots : Poly → Type u₂)
    (Num : Type u₃) (Energy : Type u₄) (Contacts : Type u₅) (Rem : Type u₆) where
  /-- The cached reciprocal basis polynomials acquired at the retained source index and collar box. -/
  polynomials : Poly
  /-- The computed root-source readings and radial fans using these exact polynomial samples. -/
  roots : Roots polynomials
  /-- The shared physical and observation owner schedule for the acquired geometry. -/
  numerical : Num
  /-- The positive surface-energy request using the retained common allowance. -/
  energy : Energy
  /-- The original contact request on the retained mesh, compatibility witnesses and perimeter traces. -/
  contacts : Contacts
  /-- The retained remaining-boundary request on the original excision and perimeter traces. -/
  remaining : Rem

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {gridTarget radius :
    InverseRootPolynomial.Coordinate}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation gridTarget radius}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured} {firstIndex : Fin genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
  {component :
    PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceComponent
    regular domains (Periods.PeriodMatrix.standardDifferential firstIndex)}

section SourceSurfaceAcquisition

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : PuncturedGrid.Exterior.Basis.Preparation.CommonBasisPreparation component.prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {energyTarget coefficientTarget requested : InverseRootPolynomial.Coordinate} {traceFloor floor
    seedIndex minimum : Nat}
  {seedInputs : retained.Inputs seedIndex}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original}
  {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {preparations : PuncturedGrid.Exterior.BasisArcRequest.BasisArcPreparations regular domains}
  (shared : Branches.NewtonSharedExteriorCuts.SharedExteriorCuts partitions preparations)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.Preflights domains sheet}
  {meshTarget : InverseRootPolynomial.Coordinate}
  {meshRequest : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains
      (shared.source.select firstIndex).cuts sheet coarseDepth) fixed meshTarget}
  {seedSchedules : PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.Schedules
    (shared.source.select firstIndex) meshRequest retained seedInputs requested minimum}
  {pieceDepth : Nat} {surfaceFixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights
    domains sheet}
  {error : InverseRootPolynomial.Coordinate}
  {initialSurface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests
    (fun sheet => Surface.MeshCompatibility.surfaceMeshes partitions domains shared.surface
      sheet pieceDepth) surfaceFixed error}
  (acquired : SourceSurfaceAcquisition
    seedSchedules initialSurface basis energyTarget coefficientTarget traceFloor floor)
  (vertices : (outer : Fin component.prepared.occurrences.length) →
    Fin (PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.capacities
      (shared.source.select firstIndex) acquired.geometry.spatial.refined outer) → Nat)
  (energyFloor faceFloor : Nat)
  (excision : AllHoles.Excision.AllHoleExcision grid lifted)
  (compatible : Surface.PartitionBankCompatibility.Compatible partitions)
  (allowance : InverseRootPolynomial.Coordinate)

/-- Retain all coefficient-independent requests before choosing a numerical face stage. -/
@[expose] def CoercivitySchedule :=
  CoercivityBundle
    (PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap acquired.index collar.box)
    (fun polynomials => SourceRootReadings.RequestedSurfaceRuns.SourceSurfaceAcquisition.RootReadings
      acquired (polynomials.get firstIndex) polynomials energyFloor)
    (NumericalAcquisition acquired.geometry vertices)
    (Topology.NewtonGlobalSurfaceEnergy.SynchronizedSurfaceRequests.GlobalEnergyRequest acquired.geometry.surface
      allowance allowance allowance)
    (RootContinuation.NewtonGlobalContactRequest.SynchronizedSurfaceRequests.GlobalContactRequest
      acquired.geometry.surface compatible lifted.mesh
      (Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterTraces.build acquired.geometry.surface)
        allowance faceFloor)
    (Complement.BandBoundary.SynchronizedSurfaceRequests.RemainingBandRequest excision
      (Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterTraces.build acquired.geometry.surface)
      faceFloor)

namespace CoercivitySchedule

/-- Compute and retain all coefficient-independent source, geometry, energy, contact and remaining-boundary requests.

The common face stage is their finite maximum. Every later coefficient evaluation consumes these exact cached polynomial
and request banks. -/
def build (positive : 0 < allowance) (branch :
  Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :
    CoercivitySchedule shared acquired
      vertices energyFloor faceFloor excision compatible allowance :=
  let polynomials : PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap
    acquired.index collar.box := Data.Vector.DependentVector.ofFn fun row =>
    Charts.Reciprocal.Cap.Primitives.Sample.build cap (Periods.PeriodMatrix.standardDifferential row)
      acquired.index collar.box
  let roots :=
    SourceRootReadings.RequestedSurfaceRuns.SourceSurfaceAcquisition.RootReadings.build
    acquired (polynomials.get firstIndex) polynomials energyFloor branch
  let numerical :=
    NumericalAcquisition.build
    acquired.geometry vertices
  let energy := Topology.NewtonGlobalSurfaceEnergy.SynchronizedSurfaceRequests.GlobalEnergyRequest.build
    acquired.geometry.surface allowance allowance allowance positive positive positive
  let traces := Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterTraces.build
    acquired.geometry.surface
  let contacts := RootContinuation.NewtonGlobalContactRequest.SynchronizedSurfaceRequests.GlobalContactRequest.build
    acquired.geometry.surface compatible lifted.mesh traces allowance positive faceFloor
  let remaining :=
    Complement.BandBoundary.SynchronizedSurfaceRequests.RemainingBandRequest.build excision
    traces faceFloor
  ⟨polynomials, roots, numerical, energy, contacts, remaining⟩

variable {shared acquired vertices energyFloor faceFloor excision compatible allowance}
  (schedule : CoercivitySchedule
    shared acquired vertices energyFloor faceFloor excision compatible allowance)

/-- The common face stage paying the floor and all retained numerical requests. -/
@[expose] def index : Nat :=
  max faceFloor (max schedule.numerical.index
    (max schedule.energy.index (max schedule.contacts.index schedule.remaining.index)))

/-- The prescribed face floor is bounded by the common coercivity stage. -/
theorem floor_le : faceFloor ≤ schedule.index :=
  Data.Nat.Order.le_max_left _ _

/-- The retained physical and observation owner threshold is bounded by the common coercivity stage. -/
theorem numerical_le : schedule.numerical.index ≤ schedule.index :=
  (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)

/-- The retained positive surface-energy threshold is bounded by the common coercivity stage. -/
theorem energy_le : schedule.energy.index ≤ schedule.index :=
  (Data.Nat.Order.le_max_left _ _).trans ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _))

/-- The retained contact threshold is bounded by the common coercivity stage. -/
theorem contacts_le : schedule.contacts.index ≤ schedule.index :=
  (Data.Nat.Order.le_max_left _ _).trans ((Data.Nat.Order.le_max_right _ _).trans ((Data.Nat.Order.le_max_right _
    _).trans (Data.Nat.Order.le_max_right _ _)))

/-- The retained remaining-boundary threshold is bounded by the common coercivity stage. -/
theorem remaining_le : schedule.remaining.index ≤ schedule.index :=
  (Data.Nat.Order.le_max_right _ _).trans ((Data.Nat.Order.le_max_right _ _).trans ((Data.Nat.Order.le_max_right _
    _).trans (Data.Nat.Order.le_max_right _ _)))

/-- The acquired observation surface threshold is bounded by the common coercivity stage. -/
theorem observation_le : acquired.geometry.surface.index ≤ schedule.index :=
  schedule.numerical.observation_le.trans schedule.numerical_le

end CoercivitySchedule
end SourceSurfaceAcquisition
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis
