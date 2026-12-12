module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.AcquiredObservationSides
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.NumericalAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceSurfaceAcquisition
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceEvaluation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.AcquiredCanonicalJoining
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.EndpointComponents
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.EndpointReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedComponentComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedEndpoints
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPerimeterBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPhysicalComponent
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonPreparedComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SideOccurrenceReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceRootReadings
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.ObservationComponents
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SpatialAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetRefinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Algebra

open Purelib.Curves

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! The retained root acquisition supplies the observed canonical component energy bound. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.RootAcquiredEnergy

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Normalization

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

namespace CommonBasisRequest.Sampled
open PuncturedGrid.Exterior
open Basis.SurfaceRunSchedules.RequestedSurfaceRuns

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Basis.Preparation.CommonBasisPreparation component.prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {energyTarget coefficientTarget requested : InverseRootPolynomial.Coordinate} {traceFloor floor
    seedIndex minimum : Nat}
  {seedInputs : retained.Inputs seedIndex}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original}
  {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {preparations : BasisArcRequest.BasisArcPreparations regular domains}
  (shared : Branches.NewtonSharedExteriorCuts.SharedExteriorCuts partitions preparations)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.Preflights domains sheet}
  {meshTarget : InverseRootPolynomial.Coordinate}
  {meshRequest : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains
      (shared.source.select firstIndex).cuts sheet coarseDepth) fixed meshTarget}
  {seedSchedules : Schedules
    (shared.source.select firstIndex) meshRequest retained seedInputs requested minimum}
  {pieceDepth : Nat} {surfaceFixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights
    domains sheet}
  {error : InverseRootPolynomial.Coordinate}
  {initialSurface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests
    (fun sheet => Surface.MeshCompatibility.surfaceMeshes partitions domains shared.surface
      sheet pieceDepth) surfaceFixed error}
  (acquired : SourceSurfaceAcquisition
    seedSchedules initialSurface basis energyTarget coefficientTarget traceFloor floor)
  {box : Rational.Box}
  {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap (Periods.PeriodMatrix.standardDifferential
    firstIndex) acquired.index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap acquired.index
    box}
  {energyFloor : Nat}
  (roots :
    SourceRootReadings.RequestedSurfaceRuns.SourceSurfaceAcquisition.RootReadings
    acquired capSample polynomials energyFloor)
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}
  {vertices : (outer : Fin component.prepared.occurrences.length) →
    Fin (Basis.SurfaceRunSchedules.RequestedSurfaceRuns.capacities
      (shared.source.select firstIndex) acquired.geometry.spatial.refined outer) → Nat}
  (numerical :
    NumericalAcquisition
    acquired.geometry vertices)
  {faceIndex : Nat} (cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics domains
    faceIndex)
  (facePaid : numerical.index ≤ faceIndex)
  (member : ∀ outer, Basis.ParentIndices.occurrenceAt
    component.prepared.occurrences outer ∈ (preparations.get firstIndex).occurrences)
  (triangles : (row : Fin genus) → PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings
    (cache.get row) lifted.mesh)
  (positive : 0 < requested) {allowance : InverseRootPolynomial.Coordinate} (nonnegative : 0 ≤ allowance)
  (paid : requested ≤ 16 * allowance ^ 2)
  (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1)

include roots positive nonnegative paid branch

/-- The root readings supply the source sample and every source-stage proof internally. -/
theorem root_acquired_component_energy_upper :
    let evaluated :=
      SurfaceEvaluation.RequestedSurfaceRuns.SurfaceAcquisition.Evaluation.build
      acquired.geometry vertices numerical cache coefficients member facePaid
    (component.prepared.observedSides evaluated.observed -
      Basis.EndpointComponents.componentCachedEndpoints component cache
      coefficients +
      Path.PairedIncrementArea.area (component.program.indexed.map (fun edge =>
        Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
          PuncturedGrid.CanonicalEdgeValues.edgeValuation lifted.mesh (triangles row).values
            edge)))).im / 4 ≤
      (5 * energyTarget + allowance) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
  let sample := Basis.Connection.CommonBasisRequest.sample acquired.request
    roots.plans acquired.source.inputs roots.readings roots.fans coefficients roots.parameters branch
    roots.reading_eq.symm.le roots.radial_eq.symm.le
  let comparisons := CommonPreparedComparison.CommonBasisRequest.Sampled.comparePrepared
    sample acquired.request_le
  let trace := CommonPreparedComparison.CommonBasisRequest.Sampled.prepareTrace sample
    comparisons branch roots.reading_eq.symm.le
  let evaluated := SurfaceEvaluation.RequestedSurfaceRuns.SurfaceAcquisition.Evaluation.build
    acquired.geometry vertices numerical cache coefficients member facePaid
  let physical := Basis.RequestedPhysicalComponent.RequestedSurfaceRuns.acquirePhysicalSamples
    (shared.source.select firstIndex) acquired.geometry.spatial.refined evaluated.traces cache coefficients
    acquired.geometry.spatial.requests numerical.owners evaluated.perimeters member numerical.face
    (numerical.face_le.trans facePaid)
  have sources (outer : Fin component.prepared.occurrences.length) :
      ((SurfaceAcquisition.RequestedSurfaceRuns.observationSchedules acquired.source.requests
        initialSurface).get outer).sourceIndex ≤ acquired.index :=
    (Basis.SurfaceRunSchedules.RequestedSurfaceRuns.atDepth_sourceIndex
      acquired.source.requests _ (Data.Nat.Order.le_max_left ..) outer).trans_le (acquired.source_paid outer)
  have upper := Basis.PhysicalComponentEnergy.CommonBasisRequest.Sampled.physical_energy_upper
    sample comparisons physical.entries rfl positive
    (Basis.RequestedComponentComparison.CommonBasisRequest.Sampled.prepareRequestedPhysicalRows
      sample comparisons acquired.geometry.spatial physical numerical.face (numerical.face_le.trans facePaid)
      sources acquired.physical_cover_paid rfl)
    nonnegative paid trace branch roots.reading_eq.symm.le faceIndex
  have boundary := AcquiredObservationSides.RequestedSurfaceRuns.PhysicalSamples.boundary_eq_observation
    shared physical evaluated.observed evaluated.faces
    (fun position sheet => (evaluated.whole.get sheet).get position)
    (fun position sheet => (evaluated.wholePerimeters.get sheet).get position)
    acquired.geometry.same_depth
  have endpointSides :
      Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.endpointSides
        physical =
        Basis.EndpointComponents.componentCachedEndpoints component cache coefficients := by
    rw [Basis.RequestedEndpoints.RequestedSurfaceRuns.PhysicalSamples.endpointSides_eq_oriented
      physical]
    unfold Basis.EndpointComponents.componentCachedEndpoints
    apply congrArg Data.Gaussian.Norm.Sum.Basic.gaussianSum
    exact Data.List.OfFn.Basic.map_ofFn.symm.trans
      (congrArg (List.map fun occurrence =>
        PuncturedGrid.SideOccurrenceReadings.BranchCellBank.LiftedMesh.SideOccurrence.oriented
          occurrence.sideOccurrence
          (Basis.EndpointReadback.SharedPerimeter.cachedEndpoint cache
            coefficients occurrence.sideOccurrence.position
            occurrence.sideOccurrence.sheet occurrence.sideOccurrence.side))
        (Data.List.OfFn.Basic.ofFn_getElem component.prepared.occurrences))
  have joining := Basis.AcquiredCanonicalJoining.RequestedSurfaceRuns.acquired_canonical_joiningArea
    (shared.source.select firstIndex) acquired.geometry.spatial.refined evaluated.traces cache
    coefficients acquired.geometry.spatial.requests numerical.owners evaluated.perimeters member numerical.face
    (numerical.face_le.trans facePaid) triangles
  change Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.joiningArea
    physical = _ at joining
  rw [endpointSides, joining] at boundary
  change Path.PairedIncrementArea.area
    (List.ofFn (fun outer => (List.ofFn
      (Basis.PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths
        physical.entries outer)).flatten)).flatten = _ at boundary
  rw [boundary] at upper
  exact upper

end CommonBasisRequest.Sampled
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.RootAcquiredEnergy
