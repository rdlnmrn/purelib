module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.EndpointComponents
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalComponents
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalEndpointReadback
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.ObservationComponents
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.EndpointComponents
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CanonicalSurfaceEnergy
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalComponents.SynchronizedSurfaceRequests

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalEndpointReadback.SynchronizedSurfaceRequests

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Assemble observed component bounds with the original cached endpoint subtraction. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.ObservationBoundary

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.EndpointComponents.SynchronizedSurfaceRequests.PerimeterSamples
  (commonBasis_component_endpoints)

open Purelib

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational} {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
  {stage : Nat} {cache : RegularDomainMeshes.RegularMeshes.Numerics domains stage}

attribute [local congr] FiniteSum.Fin.sumFin_congr

variable {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original} {partitions :
  Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {coarse : (sheet : Fin 2) → Topology.NewtonRequestedSurfaceEnergy.SurfaceMeshes partitions domains sheet}
  {fixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet} {error :
    Fraction.Rational}
  {requests : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests coarse fixed error} {traces :
    Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterTraces requests}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}
  (samples : Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterSamples requests traces cache
    coefficients)
  {differential : Differentials.Basic.Differential genus}

/-- All retained component endpoints are exactly the cached Newton exterior correction. -/
theorem AllSurfacePreparation.cachedEndpoints_sum_newton
    (prepared :
      ExteriorProgram.AllSurfacePreparation
      regular domains differential)
    (neighbors : Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank grid.faces) :
    Gaussian.Norm.Sum.Basic.gaussianSum (prepared.components.map (fun component =>
      Exterior.Basis.EndpointComponents.componentCachedEndpoints component cache
      coefficients)) =
      PerimeterSamples.componentSum
        neighbors .exterior
        (PerimeterSamples.cachedEndpointSideSum
        cache coefficients) := by
  exact commonBasis_component_endpoints (cache := cache) (coefficients := coefficients) prepared neighbors

/-- The centered component sum keeps exactly the exterior endpoint correction. -/
theorem AllSurfacePreparation.observedBoundary_sum
    (prepared :
      ExteriorProgram.AllSurfacePreparation
      regular domains differential)
    (neighbors : Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank grid.faces) :
    Gaussian.Norm.Sum.Basic.gaussianSum (prepared.components.map (fun component =>
      component.prepared.observedSides samples -
        Exterior.Basis.EndpointComponents.componentCachedEndpoints component cache
        coefficients)) =
      PerimeterSamples.componentBoundary
        samples neighbors .exterior -
        PerimeterSamples.componentSum
          neighbors .exterior
          (PerimeterSamples.cachedEndpointSideSum
          cache coefficients) := by
  rw [Gaussian.Norm.Sum.Basic.gaussianSum_map_sub, prepared.observedSides_sum samples neighbors,
    AllSurfacePreparation.cachedEndpoints_sum_newton prepared
      neighbors]

/-- Consume component bounds in the exact Newton exterior expression, including its endpoint subtraction. -/
theorem AllSurfacePreparation.canonical_observation_energy_upper
    (neighbors : Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank grid.faces)
    (readings : (row : Fin genus) → TrianglePrimitiveReadings.TriangleReadings
      (cache.get row) lifted.mesh)
    {allowance : Fraction.Rational}
    (bounded : ∀ component ∈
      (ExteriorProgram.AllSurfacePreparation.build
      (lifted := lifted) regular domains differential).components,
      (component.prepared.observedSides samples -
        Exterior.Basis.EndpointComponents.componentCachedEndpoints component cache
        coefficients +
        Path.PairedIncrementArea.area (component.program.indexed.map
          (fun edge => Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
            CanonicalEdgeValues.edgeValuation lifted.mesh (readings row).values
              edge)))).im / 4 ≤
        allowance * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) :
    (PerimeterSamples.componentBoundary
      samples neighbors .exterior -
      PerimeterSamples.componentSum
        neighbors .exterior
        (PerimeterSamples.cachedEndpointSideSum
        cache coefficients) +
        Gaussian.Norm.Sum.Basic.gaussianSum (lifted.exteriorBoundaries.map (fun word =>
          Path.PairedIncrementArea.area (word.map
          (fun edge => Path.ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
            CanonicalEdgeValues.edgeValuation lifted.mesh (readings row).values
              edge)))))).im / 4 ≤

        ((ExteriorProgram.AllSurfacePreparation.build
        (lifted := lifted) regular domains differential).components.length : Fraction.Rational) *
        allowance * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
  have bound :=
    ExteriorProgram.AllSurfacePreparation.built_canonical_energy_upper
    cache coefficients readings
    (fun component => component.prepared.observedSides samples -
      Exterior.Basis.EndpointComponents.componentCachedEndpoints component cache
      coefficients) bounded
  rw [AllSurfacePreparation.observedBoundary_sum samples _
    neighbors] at bound
  exact bound

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.ObservationBoundary
