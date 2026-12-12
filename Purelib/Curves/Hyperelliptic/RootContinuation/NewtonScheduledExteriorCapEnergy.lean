module
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalComponents
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalPhysicalEndpointReadback
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPhysicalPerimeterEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAggregate
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Caps
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshEndpoints
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Path.Dyadic.RadialTriangles
public import Purelib.Curves.Hyperelliptic.Topology.NewtonPhysicalSurfaceSchedule
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonSharedPhysicalPerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshRequest
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.SeamAreas
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Field
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalBasisRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAccuracy
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshReindex
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

public section

/-! Apply the regular-cap energy comparison at the common depth and numerical
threshold retained by the physical/observation schedule. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonScheduledExteriorCapEnergy

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest (BasisArcPreparations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts (SharedExteriorCuts)
open Purelib.Curves.Hyperelliptic.Topology.NewtonPhysicalSurfaceSchedule (PhysicalSurfaceSchedule)
open Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests (PerimeterTraces PerimeterSamples
  SheetAssemblies SheetPerimeters SheetFaces)
open RootContinuation.NewtonGlobalPhysicalComponents.SynchronizedSurfaceRequests.PerimeterSamples
  (componentSum componentBoundary)
open RootContinuation.NewtonGlobalPhysicalEndpointReadback.SynchronizedSurfaceRequests.PerimeterSamples
  (cachedEndpointSideSum)
open RootContinuation.NewtonPhysicalPerimeterEnergy.SynchronizedSurfaceRequests.PerimeterSamples
  (WholeFaceEnergyAssembly)
open RootContinuation.NewtonSharedPhysicalPerimeters.SynchronizedSurfaceRequests.PerimeterSamples
  (newton_exterior_cap_energy_upper)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PhysicalMeshRequest.Readings
  (capJoiningEnergy)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Caps.AllSurfacePreparation (CapAttachment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds (RegularBasisBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest (RegularBasisRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisAggregate (RegularBasisCap)
open Purelib.Curves.Hyperelliptic.Normalization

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
  {preparations : BasisArcPreparations regular
    domains}
  {observations : ProtectedObservations original} {partitions : SurfacePartitions observations grid}
  (shared : SharedExteriorCuts partitions preparations)
  {initialWhole : TwoSheetRequest (fun sheet =>
    RegularMeshes.build domains shared.source.cuts sheet
    coarseDepth) fixed surfaceTarget}
  {surfaceFixed : (sheet : Fin 2) → Preflights domains sheet}
  {pieceDepth : Nat} {error : Rational}
  {initialPieces : SynchronizedSurfaceRequests
    (fun sheet => surfaceMeshes partitions domains
      shared.surface sheet pieceDepth) surfaceFixed error}
  (schedule : PhysicalSurfaceSchedule preparations initialWhole initialPieces physicalTarget minimum floor)
  {traces : PerimeterTraces schedule.surface} {coefficients :
    LinearAlgebra.Gaussian.Energy.GaussianVector genus}
  (samples : PerimeterSamples
      schedule.surface traces cache coefficients)
  {assemblies : SheetAssemblies schedule.surface (cache := cache) (coefficients := coefficients)}
  {perimeters : SheetPerimeters schedule.surface assemblies} (faces : SheetFaces schedule.surface perimeters)
  (whole : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) →
    WholeFaceEnergyAssembly schedule.physical cache coefficients position sheet)
  (wholePerimeters : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) → (whole position sheet).Perimeter)
  {differential : Curves.Hyperelliptic.Differentials.Basic.Differential genus}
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

include faces whole wholePerimeters

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Read the exterior-cap bound from a synchronized physical schedule.

Uses the schedule's stored preparation equality and common depth to retain the actual whole perimeters, physical
readings and cap certificate at every sufficiently late stage. -/
theorem exterior_cap_energy_upper
    (entries : schedule.physical.Readings cache) (physicalFaces : schedule.physical.FacePerimeterBank cache)
    (attachments : Vector.DependentVector (fun first =>
      CapAttachment (schedule.basis.preparations.get first)))
    (neighbors : PuncturedFaces.NeighborBank grid.faces)
    (evaluated : schedule.basis.Evaluations polynomials capRequest.depth)
    (later : schedule.index ≤ stage) (spatial : schedule.basis.depth ≤ capRequest.depth)
    (caps : RegularBasisCap geometry parameters polynomials)
    (capSample : (capRequest.certify caps).Evaluation coefficients)
    (allowance : Rational) (nonnegative : 0 ≤ allowance)
    (paid : (genus : Rational) ^ 2 * physicalTarget ≤ 16 * allowance ^ 2) :
    (componentBoundary samples neighbors
        .exterior -
      componentSum neighbors .exterior (cachedEndpointSideSum cache coefficients) +
      capJoiningEnergy attachments
        polynomials coefficients).im / 4 ≤
        (capTarget + allowance) * PreparedObservationCoercivity.coefficientNormSq coefficients := by
  cases schedule with
  | mk basis preparationsEq physical surface sameDepth initialPiecesLe index indexEq physicalLe surfaceLe =>
      cases preparationsEq
      exact newton_exterior_cap_energy_upper shared
          samples faces whole
          wholePerimeters attached capRequest
        sameDepth entries physicalFaces attachments neighbors evaluated (physicalLe.trans later) spatial
        caps capSample allowance nonnegative paid

end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonScheduledExteriorCapEnergy
