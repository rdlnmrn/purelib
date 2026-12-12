module

import Purelib.Data.Nat.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceAcquisition
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentRunSchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunDepthSynchronization
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SpatialAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetRefinement
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

section

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs

open Purelib.Curves

open Purelib

open Purelib.Curves.Hyperelliptic

public section

/-! Preserve the computed common physical depth while acquiring later source inputs. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceDepthReadback

open Purelib.Data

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
  {program : PuncturedGrid.Exterior.PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedSurfaceRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns
open _root_.Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceAcquisition (build)

variable {whole :
  PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {previous :
  CommonCuts domains}
  {selected : PuncturedGrid.Exterior.SourceCuts whole previous}
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  {request : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget}
  {retained : PuncturedGrid.Exterior.Basis.Preparation.CommonBasisPreparation prepared} {index :
    Nat} {inputs : retained.Inputs index}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
  (schedules : Schedules
    selected request retained inputs requested minimum)

open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
variable {observations : ProtectedObservations original} {partitions :
  Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {surfaceCoarse : (sheet : Fin 2) → Topology.NewtonRequestedSurfaceEnergy.SurfaceMeshes partitions domains sheet}
  {surfaceFixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet}
    {surfaceTarget : InverseRootPolynomial.Coordinate}
  (initialSurface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests surfaceCoarse surfaceFixed
    surfaceTarget)

namespace SurfaceAcquisition

/-- Updating numerical source inputs cannot change the computed physical depth when parent requests are retained. -/
theorem build_depth_readback {laterIndex : Nat} {laterInputs : retained.Inputs laterIndex}
    (laterSchedules :
      Schedules selected
      request retained laterInputs requested minimum)
    (same : ∀ outer, (laterSchedules.get outer).depth = (schedules.get outer).depth) :
    (build laterSchedules initialSurface).spatial.depths.depth = (build schedules initialSurface).spatial.depths.depth
      := by
  change max (max request.depth initialSurface.depth)
      ((SurfaceAcquisition.RequestedSurfaceRuns.observationSchedules laterSchedules
        initialSurface).maximum (fun _ entry => entry.depth)) =
    max (max request.depth initialSurface.depth)
      ((SurfaceAcquisition.RequestedSurfaceRuns.observationSchedules schedules
        initialSurface).maximum (fun _ entry => entry.depth))
  apply congrArg (Nat.max (max request.depth initialSurface.depth))
  apply Vector.DependentVector.maximum_eq
  intro outer
  exact (PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.atDepth_depth
    laterSchedules _ (Nat.Order.le_max_left ..) outer).trans
    ((same outer).trans
      (PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.atDepth_depth
      schedules _ (Nat.Order.le_max_left ..) outer).symm)

variable {schedules} (sourceStage :
  PuncturedGrid.Exterior.Basis.RunSourceSynchronization.CommonBasisPreparation.ParentRunSchedules.SourceStage
  schedules) {laterIndex : Nat}
  {later : sourceStage.stage ≤ laterIndex} (source :
    CommonBasisPreparation.ParentRunSchedules.SourceStage.Acquisition
    sourceStage later)

/-- The acquired source bank reuses the precomputed common physical depth. -/
theorem acquired_source_depth :
    (build source.requests initialSurface).spatial.depths.depth = (build schedules initialSurface).spatial.depths.depth
      :=
  SurfaceAcquisition.build_depth_readback
    schedules initialSurface source.requests
    (CommonBasisPreparation.ParentRunSchedules.SourceStage.Acquisition.depth_readback
    source)

/-- The original observation refinement also remains at that same computed depth. -/
theorem acquired_source_surface_depth :
    (build source.requests initialSurface).surface.depth = (build schedules initialSurface).surface.depth :=
  SurfaceAcquisition.acquired_source_depth
    initialSurface sourceStage source

end SurfaceAcquisition
end RequestedSurfaceRuns
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceDepthReadback

end

section

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs

open Purelib.Curves

public section

/-! Compute source and common-cover floors for the synchronized component acquisition. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
open RunSourceSynchronization.CommonBasisPreparation.ParentRunSchedules (SourceStage)
open CommonBasisPreparation.ParentRunSchedules.SourceStage

open Purelib.Data

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns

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
  {program : PuncturedGrid.Exterior.PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

section RequestedSurfaceRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes

variable {whole :
  PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {previous :
  CommonCuts domains}
  {selected : PuncturedGrid.Exterior.SourceCuts whole previous}
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  {request : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget}
  {retained : Preparation.CommonBasisPreparation prepared} {index :
    Nat} {inputs : retained.Inputs index}
  {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
  (schedules : Schedules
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

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization in
/-- The retained common source stage and acquired input bank at the chosen stage index. -/
structure SourceStageData (acquisitionIndex : Nat) where
  /-- The common source stage paying the original occurrence schedules. -/
  sourceStage : CommonBasisPreparation.ParentRunSchedules.SourceStage schedules
  /-- The retained common source stage is paid at the input acquisition index. -/
  sourceLater : sourceStage.stage ≤ acquisitionIndex
  /-- The actual acquired input bank and original requests transported to those exact inputs. -/
  source :
    Acquisition
      sourceStage sourceLater

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation in
/-- Exact floor, stage, seed, and depth-preservation laws for synchronized source-surface acquisition. -/
structure SourceSurfaceAcquisitionLaws
    (seed : SurfaceAcquisition schedules initialSurface)
    (coverFloor : Nat)
    (comparisonRequest :
      CommonBasisRequest retained basis energyTarget coefficientTarget coverFloor sourceFloor)
    (acquisitionIndex : Nat)
    (stageData : SourceStageData schedules acquisitionIndex)
    (geometry : SurfaceAcquisition stageData.source.requests initialSurface) : Prop where
  /-- The seed is exactly the original synchronized acquisition constructor. -/
  seed_eq : seed = SurfaceAcquisition.build schedules initialSurface
  /-- The cover floor is exactly the maximum of the trace floor and seed physical depth. -/
  cover_eq : coverFloor = max traceFloor seed.spatial.depths.depth
  /-- The input stage is exactly the maximum of the comparison request and common source stages. -/
  index_eq : acquisitionIndex = max comparisonRequest.index stageData.sourceStage.stage
  /-- Source acquisition preserves the common physical depth computed by the seed geometry. -/
  depth_eq : geometry.spatial.depths.depth = seed.spatial.depths.depth

/-- Choose the common cover before the final source stage; retained parent depths make this order constructive. -/
structure SourceSurfaceAcquisition where
  /-- The initial synchronized physical and observation acquisition from the original schedules. -/
  seed : SurfaceAcquisition schedules initialSurface
  /-- The reference-cover floor paying both the trace floor and the computed physical depth. -/
  coverFloor : Nat
  /-- The original source comparison request at the retained common-cover floor. -/
  request :
    Preparation.CommonBasisRequest retained basis energyTarget
      coefficientTarget coverFloor sourceFloor
  /-- The numerical input stage paying both the source comparison and occurrence requests. -/
  index : Nat
  /-- The retained common source stage and acquired input bank at the chosen stage index. -/
  stageData : SourceStageData schedules index
  /-- The synchronized physical and observation geometry using the acquired request bank. -/
  geometry : SurfaceAcquisition stageData.source.requests initialSurface
  /-- Exact floor, stage, seed, and depth-preservation laws. -/
  laws :
    SourceSurfaceAcquisitionLaws schedules initialSurface basis energyTarget coefficientTarget
      traceFloor sourceFloor seed coverFloor request index stageData geometry

constructive_injectivity SourceSurfaceAcquisition

namespace SourceSurfaceAcquisition

/-- Both source and cover obligations are computed without a search or a caller depth certificate. -/
@[expose] def build (positive : 0 < energyTarget) (coefficientPositive : 0 < coefficientTarget) :
    SourceSurfaceAcquisition schedules
      initialSurface basis energyTarget coefficientTarget traceFloor sourceFloor := by
  let seed := SurfaceAcquisition.build
    schedules initialSurface
  let coverFloor := max traceFloor seed.spatial.depths.depth
  let request := Preparation.CommonBasisRequest.build retained basis
    energyTarget coefficientTarget positive coefficientPositive coverFloor sourceFloor
  let sourceStage :=
    SourceStage.build
    schedules
  let index := max request.index sourceStage.stage
  have sourceLater : sourceStage.stage ≤ index := Nat.Order.le_max_right _ _
  let source :=
    acquire
    sourceStage sourceLater
  let geometry := SurfaceAcquisition.build
    source.requests initialSurface
  exact
    { seed := seed
      coverFloor := coverFloor
      request := request
      index := index
      stageData := { sourceStage := sourceStage, sourceLater := sourceLater, source := source }
      geometry := geometry
      laws := by
        exact
          { seed_eq := rfl
            cover_eq := rfl
            index_eq := rfl
            depth_eq :=
              SourceDepthReadback.RequestedSurfaceRuns.SurfaceAcquisition.acquired_source_depth
                initialSurface sourceStage source } }

variable {schedules initialSurface basis energyTarget coefficientTarget traceFloor sourceFloor}
  (acquired :
    SourceSurfaceAcquisition
    schedules initialSurface basis energyTarget coefficientTarget traceFloor sourceFloor)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunSourceSynchronization in
/-- The common source stage paying the original occurrence schedules. -/
abbrev sourceStage : CommonBasisPreparation.ParentRunSchedules.SourceStage schedules :=
  acquired.stageData.sourceStage

/-- The retained common source stage is paid at the input acquisition index. -/
theorem sourceLater : acquired.sourceStage.stage ≤ acquired.index :=
  acquired.stageData.sourceLater

/-- The actual acquired input bank and original requests transported to those exact inputs. -/
abbrev source :
    Acquisition
      acquired.sourceStage acquired.sourceLater :=
  acquired.stageData.source

/-- The seed is exactly the original synchronized acquisition constructor. -/
theorem seed_eq : acquired.seed = SurfaceAcquisition.build schedules initialSurface :=
  acquired.laws.seed_eq

/-- The cover floor is exactly the maximum of the trace floor and seed physical depth. -/
theorem cover_eq : acquired.coverFloor = max traceFloor acquired.seed.spatial.depths.depth :=
  acquired.laws.cover_eq

/-- The input stage is exactly the maximum of the comparison request and common source stages. -/
theorem index_eq : acquired.index = max acquired.request.index acquired.sourceStage.stage :=
  acquired.laws.index_eq

/-- Source acquisition preserves the common physical depth computed by the seed geometry. -/
theorem depth_eq : acquired.geometry.spatial.depths.depth = acquired.seed.spatial.depths.depth :=
  acquired.laws.depth_eq

/-- Every transported source query is paid at the retained numerical input index. -/
theorem source_paid (outer : Fin prepared.occurrences.length) :
    (acquired.source.requests.get outer).sourceIndex ≤ acquired.index := acquired.source.source_paid outer

/-- The final physical mesh is covered by the source request's common reference depth. -/
theorem physical_cover_paid : acquired.geometry.spatial.depths.depth ≤ acquired.coverFloor := by
  rw [acquired.depth_eq, acquired.cover_eq]
  exact Nat.Order.le_max_right _ _

/-- The original trace allocation's floor is also included in the chosen cover. -/
theorem trace_cover_paid : traceFloor ≤ acquired.coverFloor := by
  rw [acquired.cover_eq]
  exact Nat.Order.le_max_left _ _

/-- The final input index includes the source comparison request itself. -/
theorem request_le : acquired.request.index ≤ acquired.index := by
  rw [acquired.index_eq]
  exact Nat.Order.le_max_left _ _

/-- Acquisition preserves the numerical floor from which the parent requests were computed. -/
theorem initial_index_le : index ≤ acquired.index :=
  acquired.sourceStage.index_le.trans acquired.sourceLater

/-- Geometry refinement and source acquisition preserve each retained parent depth. -/
theorem parent_depth_readback (outer : Fin prepared.occurrences.length) :
    (acquired.geometry.spatial.requests.get outer).depth = (schedules.get outer).depth :=
  (SurfaceAcquisition.request_depth
    acquired.geometry outer).trans

      (Acquisition.depth_readback
      acquired.source outer)

/-- Downstream comparisons reuse the original cached source magnitude. -/
theorem parent_magnitude_readback (outer : Fin prepared.occurrences.length) :
    (acquired.geometry.spatial.requests.get outer).magnitude = (schedules.get outer).magnitude :=
  (SurfaceAcquisition.magnitude_readback
    acquired.geometry outer).trans

      (Acquisition.magnitude_readback
      acquired.source outer)

end SourceSurfaceAcquisition
end RequestedSurfaceRuns
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis

end
