module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Vector.Basic
import Purelib.Integration.Periods.BilinearGridBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Topology.BranchedCover.Double.Attachment

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleCornerSources
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalContactEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.OuterCornerReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleSums
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalCenteredBoundary
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Branches.Cuts
public import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalCornerBoundary

open Purelib.Integration.Periods

@[expose] public section

/-! Exact readback from the complete surface's outer corner polygons to
the shared period-triangle cache, with the conjugate energy component retained. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalTriangleEnergyReadback

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions SurfaceMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests (PerimeterTraces PerimeterSamples
  SheetAssemblies SheetPerimeters SheetFaces)
open Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceEnergy.SynchronizedSurfaceRequests (GlobalEnergyRequest)
open RootContinuation.NewtonGlobalCornerBoundary.SynchronizedSurfaceRequests.PerimeterSamples
  (cornerBoundary)
open RootContinuation.NewtonGlobalContactEnergy.SynchronizedSurfaceRequests.GlobalEnergyRequest
  (energy_lower_after_contacts)
open RootContinuation.NewtonGlobalCenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples
  (pairedCentered physicalCentered)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.OuterCornerReadback
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_sub)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target radius : Rational} {grid : NewtonGrid
    preparation target radius}
  {observations : ProtectedObservations original} {frames : Roots.SquareRoot.Grid.RootFrames
    grid.shrunk.prepared.grid}
  {domains : FaceDomainBank frames
    grid.faces.regulars} {partitions : SurfacePartitions observations grid}
  {surfaceCuts : SurfaceCuts partitions domains}
  {coarse : (sheet : Fin 2) → SurfaceMeshes partitions domains sheet}
  {fixed : (sheet : Fin 2) → Preflights domains sheet} {error : Rational}
  {stage : Nat} {cache : Numerics domains stage} {coefficients :
    LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace SynchronizedSurfaceRequests.PerimeterSamples

variable {requests : SynchronizedSurfaceRequests coarse fixed error} {traces : PerimeterTraces requests}
  (samples : PerimeterSamples requests traces cache coefficients)

open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open _root_.Purelib.Data.Gaussian.Basic (conj)

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.LinearAlgebra.Gaussian in
open Purelib.Curves.Hyperelliptic.Periods in
/-- Sum of cached four-corner areas over regular faces and sheets.

Reads every corner from the same coefficient-combined numerical cache in the retained rectangle order. -/
def cachedCornerBoundary (cache : Numerics domains stage) (coefficients : Energy.GaussianVector
  genus) : Gaussian
  :=
  sumFin (fun position => sumFin (fun sheet : Fin 2 =>
    BilinearGridBoundary.cornerArea
      (OuterCorners.cachedValue cache coefficients position sheet 0)
      (OuterCorners.cachedValue cache coefficients position sheet 1)
      (OuterCorners.cachedValue cache coefficients position sheet 2)
      (OuterCorners.cachedValue cache coefficients position sheet 3)))

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Periods in
/-- The retained corner boundary equals its cached readback.

Uses the exact outer-corner identities pointwise in both finite indices, preserving the actual face assemblies. -/
theorem cornerBoundary_cached {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters) :
    cornerBoundary faces = cachedCornerBoundary cache coefficients := by
  unfold cornerBoundary cachedCornerBoundary
  apply sumFin_congr
  intro position
  apply sumFin_congr
  intro sheet
  let face := (faces.get sheet).get position
  change BilinearGridBoundary.cornerArea
    (OuterCorners.value face false false)
      (OuterCorners.value face true false)
    (OuterCorners.value face true true)
      (OuterCorners.value face false true) = _
  rw [OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached]
  rfl

variable {vertices : Roots.SquareRoot.Grid.LiftedVertices.VertexBank grid.shrunk.prepared.grid} {edges :
  Roots.SquareRoot.Grid.RootEdgeBank frames}
  {mesh : LiftedMesh vertices edges grid.faces}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
/-- Basis-indexed triangle readings for one cache and lifted mesh.

The dependent bank keeps each differential cache and the original mesh triangle owner. -/
def EnergyTriangleReadings (cache : Numerics domains stage) (mesh : LiftedMesh vertices edges grid.faces) :=
  Vector.DependentVector (fun basis : Fin genus => TriangleReadings
    (cache.get basis) mesh)

open Purelib.Algebra in
open Purelib.Data.Gaussian in
open Purelib.LinearAlgebra.Gaussian in
/-- Coefficient-combined primitive pair at a retained triangle corner.

Keeps the conjugated coefficient/value sum separate from the ordinary coefficient/value sum. -/
def triangleValue (readings : EnergyTriangleReadings cache mesh) (coefficients :
  Energy.GaussianVector genus)
    (triangle : Fin mesh.triangles.length) (corner : Fin 3) : PrimitivePoint :=
  ⟨sumFin (fun basis => conj (coefficients basis) * conj ((readings.get
    basis).values
    triangle corner)),
    sumFin (fun basis => coefficients basis * (readings.get basis).values triangle corner)⟩

open Purelib.LinearAlgebra.Gaussian in
/-- Oriented wedge area of a retained triangle's three primitive values.

Uses the coefficient-combined values in their original corner order. -/
def triangleEnergy (readings : EnergyTriangleReadings cache mesh) (coefficients :
  Energy.GaussianVector genus)
    (triangle : Fin mesh.triangles.length) : Gaussian :=
  triangleWedgeArea (triangleValue readings coefficients triangle 0)
    (triangleValue readings coefficients triangle 1) (triangleValue readings coefficients triangle 2)

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Topology.Surface in
/-- A retained triangle corner reads the corresponding cached face corner.

Transports each basis reading through the exact triangle source identity, preserving the conjugated and ordinary
components separately. -/
theorem triangleValue_readback (readings : EnergyTriangleReadings cache mesh)
    (position : Fin grid.faces.regulars.length) (sheet : Fin 2) (upper : Bool) (corner : Fin 3) :
    triangleValue readings coefficients (mesh.triangleIndex position sheet upper) corner =
      OuterCorners.cachedValue cache coefficients position sheet
        (Sewing.SewnPrimitiveFaces.corner (FaceCorners.triangle upper) corner) := by
  apply congrArg₂ PrimitivePoint.mk
  · apply sumFin_congr
    intro basis
    rw [(readings.get basis).values_eq]
    simp only [FaceCorners.triangleValues, Vector.Basic.vectorOfFn_apply]
    rfl
  · apply sumFin_congr
    intro basis
    rw [(readings.get basis).values_eq]
    simp only [FaceCorners.triangleValues, Vector.Basic.vectorOfFn_apply]
    rfl

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Periods in
/-- The two triangles of one sheet face sum to its cached corner area.

Uses the exact corner readbacks and the rectangle's oriented two-triangle decomposition. -/
theorem triangleEnergy_pair (readings : EnergyTriangleReadings cache mesh)
    (position : Fin grid.faces.regulars.length) (sheet : Fin 2) :
    triangleEnergy readings coefficients (mesh.triangleIndex position sheet false) +
      triangleEnergy readings coefficients (mesh.triangleIndex position sheet true) =
      BilinearGridBoundary.cornerArea
        (OuterCorners.cachedValue cache coefficients position sheet 0)
        (OuterCorners.cachedValue cache coefficients position sheet 1)
        (OuterCorners.cachedValue cache coefficients position sheet 2)
        (OuterCorners.cachedValue cache coefficients position sheet 3) := by
  unfold triangleEnergy
  rw [triangleValue_readback, triangleValue_readback, triangleValue_readback,
    triangleValue_readback, triangleValue_readback, triangleValue_readback]
  exact (BilinearGridBoundary.cornerArea_eq_differences _ _ _ _).symm

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
/-- The retained corner boundary is the sum of all triangle energies.

Reindexes the actual lifted mesh triangles by regular face and sheet, then applies each exact paired-triangle identity.
-/
theorem cornerBoundary_triangles {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters)
    (readings : EnergyTriangleReadings cache mesh) :
    cornerBoundary faces = sumFin (triangleEnergy readings coefficients) := by
  rw [cornerBoundary_cached, Meshes.PuncturedGrid.TriangleSums.LiftedMesh.triangle_sum mesh]
  apply sumFin_congr
  intro position
  apply sumFin_congr
  intro sheet
  exact (triangleEnergy_pair readings position sheet).symm

section PaidEnergy

variable {depth : Nat}
  {requests : SynchronizedSurfaceRequests (fun sheet =>
    surfaceMeshes partitions domains surfaceCuts
    sheet depth) fixed error}
  {ownershipAllowance exteriorAllowance faceAllowance contactAllowance : Rational}

open Purelib in
open Purelib.Algebra in
open Purelib.Data in
open Purelib.Data.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.Topology in
/-- Retain the global energy lower bound on the shared triangle readings.

Replaces the corner boundary by its exact triangle sum after paying the contact allowance, keeping the physical centered
contribution and all original deductions. -/
theorem shared_triangle_energy_lower
    (request : GlobalEnergyRequest requests ownershipAllowance exteriorAllowance faceAllowance)
    (later : request.index ≤ stage)
    (surfaceReadings : Vector.DependentVector (fun sheet : Fin 2 => (requests.entries.get sheet).Readings cache))
    (observationFace : Topology.BranchedCover.Double.Attachment.Face)
    {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters)
    {traces : PerimeterTraces requests} (samples : PerimeterSamples requests traces cache coefficients)
    (neighbors : PuncturedFaces.NeighborBank grid.faces) (positive : 0 < contactAllowance)
    (contacts : Norm.Basic.normSq (pairedCentered samples) ≤
      (4 * (contactAllowance * PreparedObservationCoercivity.coefficientNormSq coefficients))^2)
    (readings : EnergyTriangleReadings cache mesh) :
    (2 * (NewtonObservationSurfaceLower.surfaceLowerConstant observations - error - ownershipAllowance -
      exteriorAllowance - faceAllowance) - contactAllowance) *
      PreparedObservationCoercivity.coefficientNormSq coefficients ≤
        (sumFin (triangleEnergy readings coefficients) + physicalCentered samples neighbors).im / 4 := by
  rw [← cornerBoundary_triangles faces readings]
  exact energy_lower_after_contacts request later surfaceReadings observationFace faces samples neighbors positive
    contacts

end PaidEnergy

end SynchronizedSurfaceRequests.PerimeterSamples
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalTriangleEnergyReadback
