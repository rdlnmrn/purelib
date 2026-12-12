module
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalComponents
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalEndpointReadback
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPhysicalEndpointEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainEnergyRequest
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Rectangle.StitchedSideAreas
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAggregate
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Caps
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalBasisRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshEndpoints
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterTransport
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonSharedRequestedPerimeters
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPhysicalPerimeterEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshEnergy
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.SeamAreas
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAccuracy
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshReindex
import Purelib.Roots.SquareRoot.Grid.RootFrames

public section

/-! The Newton two-sheet boundary and the physical cap comparison read the
same cached perimeter at a common spatial depth and numerical stage. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonSharedPhysicalPerimeters

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (CommonCuts)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts (SharedExteriorCuts)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues (PhysicalComponent)
open Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests (PerimeterTraces PerimeterSamples
  SheetAssemblies SheetPerimeters SheetFaces)
open Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterSamples (
  sideSum)
open RootContinuation.NewtonGlobalPhysicalComponents.SynchronizedSurfaceRequests.PerimeterSamples
  (componentSum componentBoundary)
open RootContinuation.NewtonGlobalPhysicalEndpointReadback.SynchronizedSurfaceRequests.PerimeterSamples
  (cachedEndpointSideSum)
open RootContinuation.NewtonPhysicalPerimeterEnergy.SynchronizedSurfaceRequests.PerimeterSamples
  (WholeFaceEnergyAssembly wholePerimeterSide physicalPerimeterEnergy_eq_combined)
open RootContinuation.NewtonPhysicalEndpointEnergy.SynchronizedSurfaceRequests.PerimeterSamples
  (exterior_cap_energy_upper)
open Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterTransport
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Caps.AllSurfacePreparation (CapAttachment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds (RegularBasisBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest (RegularBasisRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAggregate (RegularBasisCap)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Integration.Polynomial.Rectangle.StitchedSideAreas (Entry)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve branches
    higher}
  {preparation : NewtonPreparation original} {target radius : Rational} {grid : NewtonGrid preparation
    target radius}
  {lifted : LiftedPuncturedGrid grid.punctured} {domains :
    FaceDomainBank lifted.frames grid.faces.regulars}
  {stage : Nat} {cache : Numerics domains stage}
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap}
  {fixed : (sheet : Fin 2) → Preflights domains sheet} {surfaceTarget physicalTarget : Rational}
  {minimum floor coarseDepth : Nat}
  {basis : PhysicalBasisRequest regular domains
    physicalTarget minimum floor}
  {observations : ProtectedObservations original} {partitions : SurfacePartitions observations grid}
  (shared : SharedExteriorCuts partitions basis.preparations)
  {initial : TwoSheetRequest (fun sheet =>
    RegularMeshes.build domains shared.source.cuts sheet
    coarseDepth) fixed surfaceTarget}
  {physical : PhysicalMeshRequest basis initial}
  {surfaceFixed : (sheet : Fin 2) → Preflights domains sheet}
  {pieceDepth : Nat} {error : Rational}
  {requests : SynchronizedSurfaceRequests
    (fun sheet => surfaceMeshes partitions domains
      shared.surface sheet pieceDepth) surfaceFixed error}

namespace SynchronizedSurfaceRequests.PerimeterSamples

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.Meshes in
/-- The physical mesh is the shared whole mesh at the retained request depth.

Uses the supplied common-depth equation and exact dependent-vector mesh readbacks without changing domain or partition
owners. -/
private theorem physical_mesh_eq_build (sameDepth : physical.surface.depth = requests.depth)
    (position : Fin grid.faces.regulars.length) (sheet : Fin 2) :
    ((physical.surface.entries.get sheet).meshes.entries.get position) =
      ((RegularMeshes.build domains shared.source.cuts sheet
        (requests.entries.get sheet).depth).entries.get position) := by
  rewrite (config := {transparency := .default})
    [RegularMeshes.Request.mesh_eq, Meshes.PuncturedGrid.DomainEnergyRequest.EnergyRequest.mesh_eq,
    physical.surface.depth_eq, sameDepth, ← requests.depth_eq sheet]
  dsimp only [RegularMeshes.build]
  rewrite (config := {transparency := .default}) [Vector.DependentVector.ofFn_get, Vector.DependentVector.ofFn_get]
  rfl

variable {traces : PerimeterTraces requests} {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector
  genus}
  (samples : PerimeterSamples requests traces cache coefficients)
  {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
  {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters)
  (whole : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) →
    WholeFaceEnergyAssembly physical cache coefficients position sheet)
  (wholePerimeters : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) → (whole position sheet).Perimeter)

include faces whole wholePerimeters

open Purelib.Algebra in
open Purelib.Integration.Polynomial.Rectangle in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Shared side samples equal the retained physical whole-perimeter sum.

At equal physical and surface depth, transports each sheet perimeter along its exact mesh identity and reads the
selected side area. -/
theorem sideSum_eq_physical (sameDepth : physical.surface.depth = requests.depth)
    (side : GridSide) (position : Fin grid.faces.regulars.length) :
    samples.sideSum side position = sumFin (fun sheet => wholePerimeterSide (wholePerimeters position
      sheet) side) := by
  unfold sideSum
  apply sumFin_congr
  intro sheet
  let equal := physical_mesh_eq_build shared sameDepth position sheet
  let retained := cast equal (wholePerimeters position sheet)
  have readback := cast_entries equal (wholePerimeters position sheet)
  cases side with
  | bottom =>
    exact (NewtonSharedRequestedPerimeters.bottom_sample_eq_whole (shared := shared) ((samples.get sheet).get position)
      ((faces.get sheet).get position) retained).trans (congrArg Entry.area readback.1)
  | right =>
    exact (NewtonSharedRequestedPerimeters.right_sample_eq_whole (shared := shared) ((samples.get sheet).get position)
      ((faces.get sheet).get position) retained).trans (congrArg Entry.area readback.2.1)
  | top =>
    exact (NewtonSharedRequestedPerimeters.top_sample_eq_whole (shared := shared) ((samples.get sheet).get position)
      ((faces.get sheet).get position) retained).trans (congrArg Entry.area readback.2.2.1)
  | left =>
    exact (NewtonSharedRequestedPerimeters.left_sample_eq_whole (shared := shared) ((samples.get sheet).get position)
      ((faces.get sheet).get position) retained).trans (congrArg Entry.area readback.2.2.2)

attribute [local congr] sumFin_congr

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
/-- Read any physical component boundary from the retained whole perimeters.

Preserves the original neighbor bank and selected exterior or hole component under the exact shared-depth side
identities. -/
theorem componentBoundary_eq_physical (sameDepth : physical.surface.depth = requests.depth)
    (neighbors : PuncturedFaces.NeighborBank grid.faces) (component :
      PhysicalComponent grid.faces) :
    componentBoundary samples neighbors component =
      componentSum neighbors component (fun side position =>
        sumFin (fun sheet => wholePerimeterSide (wholePerimeters position sheet) side)) := by
  simp only [componentBoundary, componentSum, sideSum_eq_physical shared samples faces whole wholePerimeters sameDepth,
    -eq_self, -iff_self]
  rfl

/-- Physical perimeter energy is the shared exterior component boundary.

Combines the coefficient perimeter identity with the exact whole-to-shared readback at equal retained depths. -/
theorem physicalEnergy_eq_componentBoundary (sameDepth : physical.surface.depth = requests.depth)
    (physicalFaces : physical.FacePerimeterBank cache) (neighbors : PuncturedFaces.NeighborBank grid.faces) :
    physicalFaces.componentEnergy neighbors coefficients = componentBoundary samples neighbors .exterior :=
  (physicalPerimeterEnergy_eq_combined physicalFaces coefficients whole wholePerimeters neighbors).trans
    (componentBoundary_eq_physical shared samples faces whole wholePerimeters sameDepth neighbors .exterior).symm

variable {differential : Curves.Hyperelliptic.Differentials.Basic.Differential genus}
  {prepared :
    AllSurfacePreparation
    regular domains differential}
  (attached : CapAttachment prepared)
  {box : Geometry.Rational.Box} {polynomials :
    RegularBasisPolynomials cap stage box}
  {bounds : RegularBasisBounds polynomials} {capTarget
    : Rational} {capMinimum : Nat}
  (capRequest : RegularBasisRequest bounds
    attached.caps.length capTarget capMinimum)
  {geometry :
    CapAttachment.ReciprocalGeometry
    attached}
  {parameters : Integration.Path.Dyadic.RadialTriangles.Parameters capRequest.depth}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Bound the shared Newton exterior boundary with endpoint and cap corrections.

Uses the actual physical readings and cap evaluation, retaining the common-depth certificate, spatial and numerical
bounds, and explicit allowance payment. -/
theorem newton_exterior_cap_energy_upper
    (sameDepth : physical.surface.depth = requests.depth)
    (entries : physical.Readings cache) (physicalFaces : physical.FacePerimeterBank cache)
    (attachments : Vector.DependentVector (fun first =>
      CapAttachment (basis.preparations.get first)))
    (neighbors : PuncturedFaces.NeighborBank grid.faces)
    (evaluated : basis.Evaluations polynomials capRequest.depth)
    (later : physical.index ≤ stage) (spatial : basis.depth ≤ capRequest.depth)
    (caps : RegularBasisCap geometry parameters polynomials)
    (capSample : (capRequest.certify caps).Evaluation coefficients)
    (allowance : Rational) (nonnegative : 0 ≤ allowance)
    (paid : (genus : Rational) ^ 2 * physicalTarget ≤ 16 * allowance ^ 2) :
    (componentBoundary samples neighbors .exterior -
      componentSum neighbors .exterior (cachedEndpointSideSum cache coefficients) +
      PhysicalMeshRequest.Readings.capJoiningEnergy attachments
        polynomials coefficients).im / 4 ≤
        (capTarget + allowance) * PreparedObservationCoercivity.coefficientNormSq coefficients := by
  have bound := exterior_cap_energy_upper shared.source attached capRequest entries physicalFaces attachments neighbors
    evaluated later spatial caps coefficients capSample allowance nonnegative paid
  rw [physicalEnergy_eq_componentBoundary shared samples faces whole wholePerimeters sameDepth physicalFaces neighbors]
    at bound
  exact bound

end SynchronizedSurfaceRequests.PerimeterSamples
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonSharedPhysicalPerimeters
