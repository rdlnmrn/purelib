module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.List.OfFn.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.AcquiredSampleTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CornerTotals
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPerimeterBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPhysicalComponent
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPhysicalSample
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunFaceSynchronization
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CanonicalJoiningWord
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Algebra

open Purelib.Curves

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! The actual acquired physical joining polygon is Newton's canonical component polygon. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.AcquiredCanonicalJoining

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedSideBanks.SharedHorizontalBank (Data values)

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedHorizontalRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedRunBudgets.SharedHorizontalRuns

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceRuns

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open
  RequestedPhysicalComponent.RequestedSurfaceRuns.PhysicalSamples
  (entries entry_sideArea)

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedSurfaceRuns

variable {whole :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {previous :
  RegularDomainMeshes.RegularMeshes.CommonCuts domains}
  (selected : SourceCuts whole previous)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  (request : TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)

variable (traces :
  RequestedPhysicalComponent.RequestedSurfaceRuns.Traces (prepared :=
  prepared) selected request) {stage : Nat} (cache :
  RegularDomainMeshes.RegularMeshes.Numerics domains stage)

variable {retained : Preparation.CommonBasisPreparation prepared}
  {index : Nat} {inputs : retained.Inputs index}
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) {requested :
    InverseRootPolynomial.Coordinate} {minimum : Nat}
  (schedules : SurfaceRunSchedules.RequestedSurfaceRuns.Schedules
    selected request retained inputs requested minimum)
  {vertices : (outer : Fin prepared.occurrences.length) → Fin
    (SurfaceRunSchedules.RequestedSurfaceRuns.capacities selected
    request outer) → Nat}
  (owners :
    RunFaceSynchronization.CommonBasisPreparation.ParentRunSchedules.SharedOwnerBanks
    schedules
    (RequestedPhysicalComponent.RequestedSurfaceRuns.pieceCounts
    selected request) vertices)
  (perimeters :
    RequestedPhysicalComponent.RequestedSurfaceRuns.Perimeters
    selected request traces cache)

variable (member : ∀ outer, ParentIndices.occurrenceAt
  prepared.occurrences outer ∈ whole.occurrences)
  (face :
    RunFaceSynchronization.CommonBasisPreparation.ParentRunSchedules.FaceStage
    owners request.index) (later : face.stage ≤ stage)

variable (readings : (row : Fin genus) → TrianglePrimitiveReadings.TriangleReadings
  (cache.get row) lifted.mesh)

/-- Component assembly retains the very parent path stored by occurrence acquisition. -/
private theorem acquired_parent_path (outer : Fin prepared.occurrences.length)
    (parent : Fin (ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length) :
      PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths
        (RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
        selected request traces cache coefficients schedules owners perimeters member face later).entries outer parent =
      (RequestedPhysicalSample.RequestedOccurrenceRuns.acquireSample
        retained inputs outer selected request (traces.get outer) cache
        (perimeters.get outer) coefficients (schedules.get outer) (owners.get outer)
        (member outer) ((face.owner_le outer).trans later)).bank.physical parent := by
  dsimp only
    [PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths,
    RequestedPhysicalComponent.RequestedSurfaceRuns.PhysicalSamples.entries]
  rw [Data.Vector.DependentVector.ofFn_get]
  dsimp only
    [RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples]
  rw [Data.Vector.DependentVector.ofFn_get]
  rfl

/-- Every acquired occurrence total is the signed original corner displacement. -/
private theorem acquired_total (outer : Fin prepared.occurrences.length) :
    Path.PairedIncrementArea.total (List.ofFn
      (PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths
        (RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
        selected request traces cache coefficients schedules owners perimeters member face later).entries
        outer)).flatten =
      let occurrence := ParentIndices.occurrenceAt
        prepared.occurrences outer
      let total := CornerTotals.SharedPerimeter.cachedIncrement
        (lifted := lifted) cache coefficients
        occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet occurrence.sideOccurrence.side
      if occurrence.sourceForward then total else Topology.Polygon.Stokes.PrimitivePoint.sub
        Topology.Polygon.Stokes.PrimitivePoint.zero total := by
  have paths := Data.List.OfFn.Basic.ofFn_congr (fun parent =>
    acquired_parent_path
      selected request traces cache coefficients schedules owners perimeters member face later outer parent)
  rw [paths]
  exact
    AcquiredSampleTotals.RequestedOccurrenceRuns.acquireSample_total
    retained inputs outer selected request (traces.get outer) cache
    (perimeters.get outer) coefficients (schedules.get outer) (owners.get outer)
    (member outer) ((face.owner_le outer).trans later)

/-- Each acquired occurrence contributes the corresponding canonical edge increment. -/
theorem acquired_canonical_word :
    (List.ofFn fun outer => Path.PairedIncrementArea.total
      (List.ofFn
        (PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths

          (RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
          selected request traces cache coefficients schedules owners perimeters member face later).entries
          outer)).flatten) =
      program.indexed.map (fun edge => Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row =>
        coefficients row *
        CanonicalEdgeValues.edgeValuation lifted.mesh (readings row).values edge)) :=
          by
  have totals := Data.List.OfFn.Basic.ofFn_congr (fun outer =>
    acquired_total
      selected request traces cache coefficients schedules owners perimeters member face later outer)
  exact totals.trans
    (SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation.cached_increment_word
    prepared whole member cache coefficients readings)

/-- The acquired joining polygon retains all canonical cross-edge contributions. -/
theorem acquired_canonical_joiningArea :

      RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.joiningArea
      (RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
      selected request traces cache coefficients schedules owners perimeters member face later) =
      Path.PairedIncrementArea.area (program.indexed.map (fun edge =>
        Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
          CanonicalEdgeValues.edgeValuation lifted.mesh (readings row).values edge)))
            :=
  congrArg Path.PairedIncrementArea.area

      (acquired_canonical_word
      selected request traces cache coefficients schedules owners perimeters member face later readings)

/-- The full acquired boundary has its canonical joining polygon and exact centering correction. -/
theorem acquired_canonical_boundary :
    let physical :=
      RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
      selected request traces cache coefficients schedules owners perimeters member face later
    Path.PairedIncrementArea.area
      (List.ofFn (fun outer => (List.ofFn
        (PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths
        physical.entries outer)).flatten)).flatten =

        RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.originalSides
        physical -
        RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.endpointSides
        physical +
        Path.PairedIncrementArea.area (program.indexed.map (fun edge =>
          Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
            CanonicalEdgeValues.edgeValuation lifted.mesh (readings row).values
              edge))) := by
  have boundary :=
    RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.boundary_eq
    (RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
    selected request traces cache coefficients schedules owners perimeters member face later)
  rw
    [acquired_canonical_joiningArea
    selected request traces cache coefficients schedules owners perimeters member face later readings] at boundary
  exact boundary

end RequestedSurfaceRuns
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.AcquiredCanonicalJoining
