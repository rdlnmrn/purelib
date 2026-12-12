module
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Integration.Periods.BilinearGridBoundary

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalCenteredBoundary
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.ExteriorRequest
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.FaceAssembly
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Periods

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums.BranchCellBank.PuncturedFaces

public section

/-! The global endpoint correction is the sum of the actual outer corner
polygons on both sheets. No endpoint term is discarded as a contact error. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalCornerBoundary

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions SurfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests (PerimeterTraces PerimeterSamples
  SheetAssemblies SheetPerimeters SheetFaces)
open RootContinuation.NewtonGlobalCenteredBoundary.SynchronizedSurfaceRequests.PerimeterSamples
  (endpointSideSum pairedEndpoints pairedCentered physicalEndpoints physicalCentered exterior_decomposition)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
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
  {coarse : (sheet : Fin 2) → SurfaceMeshes partitions domains sheet}
  {fixed : (sheet : Fin 2) → Preflights domains sheet} {error : Rational}
  {stage : Nat} {cache : Numerics domains stage} {coefficients :
    LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace SynchronizedSurfaceRequests.PerimeterSamples

variable {requests : SynchronizedSurfaceRequests coarse fixed error} {traces : PerimeterTraces requests}
  (samples : PerimeterSamples requests traces cache coefficients)

open Purelib.Algebra in
/-- Oriented sum of all retained side endpoint corrections.

Adds bottom and right and subtracts top and left for each regular face. -/
@[expose] def endpointTotal : Gaussian :=
  sumFin (fun position => endpointSideSum samples .bottom position + endpointSideSum samples .right
    position -
    endpointSideSum samples .top position - endpointSideSum samples .left position)

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Periods in
/-- Sum of the four-corner areas over regular faces and both sheets.

Reads the actual extreme partition corners in lower-left, lower-right, upper-right, upper-left order. -/
@[expose] def cornerBoundary {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters) : Gaussian :=
  sumFin (fun position => sumFin (fun sheet : Fin 2 =>
    let face := (faces.get sheet).get position
    BilinearGridBoundary.cornerArea (face.corners 0 0).lowerLeft
      (face.corners (Fin.last (Meshes.Newton.Surface.PieceIndices.columns (partitions.get position))) 0).lowerRight
      (face.corners (Fin.last (Meshes.Newton.Surface.PieceIndices.columns (partitions.get position))) (Fin.last
        (Meshes.Newton.Surface.PieceIndices.rows (partitions.get position)))).upperRight
      (face.corners 0 (Fin.last (Meshes.Newton.Surface.PieceIndices.rows (partitions.get position)))).upperLeft))

open Purelib.Algebra in
/-- The total endpoint correction is the retained corner boundary.

Uses each face endpoint identity and pointwise finite-sum transport across the regular-face and sheet indices. -/
theorem endpointTotal_readback {assemblies : SheetAssemblies requests (cache := cache) (coefficients := coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters) :
    endpointTotal samples = cornerBoundary faces := by
  unfold endpointTotal cornerBoundary
  apply sumFin_congr
  intro position
  unfold endpointSideSum
  rw [← sumFin_add, ← sumFin_sub, ← sumFin_sub]
  apply sumFin_congr
  intro sheet
  exact ((samples.get sheet).get position).endpoint_total ((faces.get sheet).get position)

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
/-- Split endpoint corrections into paired and physical contributions.

Uses the actual neighbor bank to partition each oriented side sum into regular-contact and physical-boundary terms. -/
theorem endpointTotal_split (neighbors : PuncturedFaces.NeighborBank grid.faces) :
    endpointTotal samples = pairedEndpoints samples + physicalEndpoints samples neighbors := by
  have paired : pairedEndpoints samples =
      (sumFin (fun p =>
        SideNeighbor.regularValue
        ((neighbors.entries.get p).right) (endpointSideSum samples .right p)) -
        sumFin (fun p =>
          SideNeighbor.regularValue
          ((neighbors.entries.get p).left) (endpointSideSum samples .left p))) -
      (sumFin (fun p =>
        SideNeighbor.regularValue
        ((neighbors.entries.get p).top) (endpointSideSum samples .top p)) -
        sumFin (fun p =>
          SideNeighbor.regularValue
          ((neighbors.entries.get p).bottom) (endpointSideSum samples .bottom p))) := by
    unfold pairedEndpoints
    exact congrArg₂ (· - ·)
      (NeighborBank.pair_sum neighbors .right
        (endpointSideSum samples .right) (endpointSideSum samples .left))
      (NeighborBank.pair_sum neighbors .top
        (endpointSideSum samples .top) (endpointSideSum samples .bottom))
  have split (side : GridSide) : sumFin (endpointSideSum samples side) =
      sumFin (fun p =>
        SideNeighbor.regularValue
        (FaceNeighbors.at
        (neighbors.entries.get p) side) (endpointSideSum samples side p)) +
        sumFin (fun p =>
          SideNeighbor.physicalValue
          (FaceNeighbors.at
          (neighbors.entries.get p) side) (endpointSideSum samples side p)) := by
    rw [sumFin_congr (fun p =>
      SideNeighbor.value_split
      (FaceNeighbors.at (neighbors.entries.get
      p) side) (endpointSideSum samples side p)), sumFin_add]
  unfold endpointTotal
  rw [paired]
  simp only [-eq_self, -iff_self, sumFin_add, sumFin_sub]
  rw [split .bottom, split .right, split .top, split .left]
  dsimp only [physicalEndpoints,
    FaceNeighbors.at]
  ring1

/-- Decompose exterior area into centered contacts, physical sides and corners.

Combines the retained exterior decomposition with the exact total endpoint readback, preserving both centered
contributions. -/
theorem exterior_eq_corner_boundary {assemblies : SheetAssemblies requests (cache := cache) (coefficients :=
  coefficients)}
    {perimeters : SheetPerimeters requests assemblies} (faces : SheetFaces requests perimeters)
    (neighbors : PuncturedFaces.NeighborBank grid.faces) :
    samples.exterior = pairedCentered samples + physicalCentered samples neighbors + cornerBoundary faces := by
  rw [exterior_decomposition samples neighbors, ← endpointTotal_split samples neighbors, endpointTotal_readback samples
    faces]

end SynchronizedSurfaceRequests.PerimeterSamples
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalCornerBoundary
