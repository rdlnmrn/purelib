module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.CenteredBoundary
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.ObservationLower
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.OuterCornerReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleSums
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Integration.Periods.BilinearGridBoundary
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalTriangleEnergyReadback
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes

open Purelib.Integration.Periods

open Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary

open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalTriangleEnergyReadback.SynchronizedSurfaceRequests

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! The retained outer corner polygons read the actual shared triangle cache
on the same source mask as the sewn Newton complement. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.TriangleEnergy

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.OuterCornerReadback

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational} {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
    {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {coarse : (sheet : Fin 2) → Topology.NewtonRequestedSurfaceEnergy.SurfaceMeshes partitions domains sheet}
  {fixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet} {error :
    Fraction.Rational}
  {stage : Nat} {cache : RootContinuation.NewtonObservationLocalEnergy.LocalMeshes.Numerics domains stage} {coefficients
    : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace SynchronizedSurfaceRequests.PerimeterSamples

variable {requests : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests coarse fixed error} {traces
  : SynchronizedSurfaceRequests.PerimeterTraces requests}
  (excision : AllHoles.Excision.AllHoleExcision grid lifted)

/-- Sum the original cached corner areas over both sheets on the exact retained complement face mask. -/
def remainingCachedCornerBoundary (cache : RootContinuation.NewtonObservationLocalEnergy.LocalMeshes.Numerics domains
  stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) : Gaussian :=
  FiniteSum.Fin.sumFin (fun position => PuncturedGrid.SelectedPerimeterIdentity.SelectedSides.value
    (ObservationLower.remainingFaceMask excision position) (FiniteSum.Fin.sumFin
    (fun sheet : Fin 2 =>
    BilinearGridBoundary.cornerArea
      (OuterCorners.cachedValue cache coefficients position
        sheet 0)
      (OuterCorners.cachedValue cache coefficients position
        sheet 1)
      (OuterCorners.cachedValue cache coefficients position
        sheet 2)
      (OuterCorners.cachedValue cache coefficients position
        sheet 3))))

/-- The original retained complement corner boundary equals the sum of its cached corner readings. -/
theorem remaining_cornerBoundary_cached {assemblies :
  SynchronizedSurfaceRequests.SheetAssemblies requests (cache := cache)
  (coefficients := coefficients)}
    {perimeters : SynchronizedSurfaceRequests.SheetPerimeters requests assemblies}
      (faces : SynchronizedSurfaceRequests.SheetFaces requests perimeters) :

      CenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples.remainingCornerBoundary
      excision faces =
      remainingCachedCornerBoundary
      excision cache coefficients := by
  unfold
    CenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples.remainingCornerBoundary
    remainingCachedCornerBoundary
  apply FiniteSum.Fin.sumFin_congr
  intro position
  apply congrArg (PuncturedGrid.SelectedPerimeterIdentity.SelectedSides.value
    (ObservationLower.remainingFaceMask excision position))
  apply FiniteSum.Fin.sumFin_congr
  intro sheet
  let face := (faces.get sheet).get position
  change BilinearGridBoundary.cornerArea
    (OuterCorners.value face false false)
      (OuterCorners.value face true false)
    (OuterCorners.value face true true)
      (OuterCorners.value face false true) = _
  rw (config := {transparency := .default}) [OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached,
    OuterCorners.value_eq_cached]
  rfl

variable (readings :
  PerimeterSamples.EnergyTriangleReadings
  cache lifted.mesh)

/-- Sum the actual retained triangle energies on the complement of the original annular source masks. -/
def remainingTriangleEnergy (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) : Gaussian :=
  FiniteSum.Fin.sumFin (fun source => if !(excision.entries.any (fun entry =>
    Topology.NewtonSewnExcision.AllHoleExcision.sourceMask entry source)) then
    PerimeterSamples.triangleEnergy
      readings coefficients source else 0)

/-- The original complement corner boundary reads exactly the triangle-energy cache selected by the same retained source
mask. -/
theorem remaining_cornerBoundary_triangles
    {assemblies : SynchronizedSurfaceRequests.SheetAssemblies requests (cache :=
      cache) (coefficients := coefficients)}
    {perimeters : SynchronizedSurfaceRequests.SheetPerimeters requests assemblies}
      (faces : SynchronizedSurfaceRequests.SheetFaces requests perimeters) :

      CenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples.remainingCornerBoundary
      excision faces =
      remainingTriangleEnergy
      excision readings coefficients := by
  rw
    [remaining_cornerBoundary_cached]
  unfold
    remainingCachedCornerBoundary
    remainingTriangleEnergy
  erw [PuncturedGrid.TriangleSums.LiftedMesh.triangle_sum lifted.mesh]
  apply FiniteSum.Fin.sumFin_congr
  intro position
  rw [PuncturedGrid.SelectedPerimeterIdentity.SelectedSides.value_sum]
  apply FiniteSum.Fin.sumFin_congr
  intro sheet
  rw [ObservationLower.remainingFaceMask_triangleIndex,
    ObservationLower.remainingFaceMask_triangleIndex]
  rw [←
    PerimeterSamples.triangleEnergy_pair
    readings position sheet]
  cases ObservationLower.remainingFaceMask excision position with
  | false => exact (add_zero (0 : Gaussian.Basic.Canonical)).symm
  | true => rfl

end SynchronizedSurfaceRequests.PerimeterSamples
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.TriangleEnergy
