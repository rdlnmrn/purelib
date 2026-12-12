module
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Polygon.Stokes

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Rectangular.RectangularExteriorCornerOwners
import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces
public import Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition

open Purelib.Integration.Rectangular

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings

open Purelib.Topology.Polygon.Stokes

@[expose] public section

/-! Shared endpoint coordinates for the actual outer piece perimeters of
adjacent complete surface faces. All original model owners are retained. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions SurfaceRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition (SurfacePartition)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces (HorizontalPieces VerticalPieces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces (PiecePerimeterTraces)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings (PairedEndpointReadingsGeometry)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target
    radius : Rational} {grid :
    NewtonGrid preparation target radius}
  {observations : ProtectedObservations original} {frames :
    Roots.SquareRoot.Grid.RootFrames grid.shrunk.prepared.grid}
  {domains : FaceDomainBank frames
    grid.faces.regulars} {partitions : SurfacePartitions
    observations grid}
  {surfaceCuts : SurfaceCuts partitions domains}
  {firstSheet lastSheet : Fin 2} {firstDepth lastDepth : Nat}
  {firstFixed : Preflights domains firstSheet}
    {lastFixed : Preflights domains lastSheet}
  {firstError lastError : Rational}

variable {firstRequest : SurfaceRequest partitions
  (MeshCompatibility.surfaceMeshes partitions domains surfaceCuts
  firstSheet firstDepth) firstFixed firstError}
  {lastRequest : SurfaceRequest partitions
    (MeshCompatibility.surfaceMeshes partitions domains surfaceCuts
    lastSheet lastDepth) lastFixed lastError}
  {first last : Fin grid.faces.regulars.length}
  (firstTraces : PiecePerimeterTraces firstRequest
    first) (lastTraces : PiecePerimeterTraces
    lastRequest last)

section EndpointGeometry

/-- Pair the actual top and bottom piece-trace endpoints using the original matching horizontal cut coordinates. -/
def horizontalPieces {count : Nat}
    (pieces : Fin (count + 1) → HorizontalPieces (partitions.get first) (partitions.get last)) :
    PairedEndpointReadingsGeometry
      (fun index => (RectangularOwnedPerimeterTraces.topOwned (firstTraces.get (pieces index).firstPiece)))
      (fun index => (RectangularOwnedPerimeterTraces.bottomOwned (lastTraces.get (pieces index).lastPiece))) := by
  apply PairedEndpointReadingsGeometry.build
  · intro index
    have leftEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.topOwned_first (firstTraces.get (pieces index).firstPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    have rightEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.bottomOwned_first (lastTraces.get (pieces index).lastPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    dsimp only at leftEq rightEq
    rw [leftEq, rightEq, RectangularExteriorCornerOwners.exteriorCornerOwner_point,
      RectangularExteriorCornerOwners.exteriorCornerOwner_point]
    apply Data.Gaussian.Basic.ext
    · exact (pieces index).lower_eq
    · exact (pieces index).joined
  · intro index
    have leftEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.topOwned_last (firstTraces.get (pieces index).firstPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    have rightEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.bottomOwned_last (lastTraces.get (pieces index).lastPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    dsimp only at leftEq rightEq
    rw [leftEq, rightEq, RectangularExteriorCornerOwners.exteriorCornerOwner_point,
      RectangularExteriorCornerOwners.exteriorCornerOwner_point]
    apply Data.Gaussian.Basic.ext
    · exact (pieces index).upper_eq
    · exact (pieces index).joined

/-- Pair the actual right and left piece-trace endpoints using the original matching vertical cut coordinates. -/
def verticalPieces {count : Nat}
    (pieces : Fin (count + 1) → VerticalPieces (partitions.get first) (partitions.get last)) :
    PairedEndpointReadingsGeometry
      (fun index => (RectangularOwnedPerimeterTraces.rightOwned (firstTraces.get (pieces index).firstPiece)))
      (fun index => (RectangularOwnedPerimeterTraces.leftOwned (lastTraces.get (pieces index).lastPiece))) := by
  apply PairedEndpointReadingsGeometry.build
  · intro index
    have leftEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.rightOwned_first (firstTraces.get (pieces index).firstPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    have rightEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.leftOwned_first (lastTraces.get (pieces index).lastPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    dsimp only at leftEq rightEq
    rw [leftEq, rightEq, RectangularExteriorCornerOwners.exteriorCornerOwner_point,
      RectangularExteriorCornerOwners.exteriorCornerOwner_point]
    apply Data.Gaussian.Basic.ext
    · exact (pieces index).joined
    · exact (pieces index).lower_eq
  · intro index
    have leftEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.rightOwned_last (firstTraces.get (pieces index).firstPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    have rightEq := congrArg PrimitivePoint.left
      ((RectangularOwnedPerimeterTraces.leftOwned_last (lastTraces.get (pieces index).lastPiece)) (fun _ _ point =>
        ⟨point, 0⟩))
    dsimp only at leftEq rightEq
    rw [leftEq, rightEq, RectangularExteriorCornerOwners.exteriorCornerOwner_point,
      RectangularExteriorCornerOwners.exteriorCornerOwner_point]
    apply Data.Gaussian.Basic.ext
    · exact (pieces index).joined
    · exact (pieces index).upper_eq

end EndpointGeometry
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
