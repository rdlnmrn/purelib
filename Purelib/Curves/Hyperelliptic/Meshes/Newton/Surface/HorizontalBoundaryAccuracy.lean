module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.SeamAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Integration.Path.JoinedCenteredArea
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.OwnedEnergy
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition

open Purelib.Roots.SquareRoot.Continuation

public section

/-! Every later common stage pays the retained piece and endpoint requests
on the actual numerical bank. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryAccuracy

open Purelib
open Purelib.Algebra
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryRequest
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh.ClippedAssembly
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition (SurfacePartition)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces (HorizontalPieces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces (PiecePerimeterTraces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceRequests (horizontalPieceRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid (EndpointPolygonPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy.EndpointPolygonPreparation (EnergyRequest)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryRequest
  (Traces Request)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve branches
    higher}
  {preparation : NewtonPreparation original} {target radius
    : Rational} {grid : NewtonGrid
    preparation target radius}
  {observations : ProtectedObservations original} {frames :
    Roots.SquareRoot.Grid.RootFrames grid.shrunk.prepared.grid}
  {domains : FaceDomainBank frames grid.faces.regulars}
    {partitions : SurfacePartitions observations grid}
  {surfaceCuts : SurfaceCuts partitions domains}
  {first last : Fin grid.faces.regulars.length}
  {start : Gaussian} {owner : SquareRootContinuationChain.Owner
    (curve.polynomial.eval start)}
  (firstEntry : Entry (domains.get first).models start
    owner)
  (lastEntry : Entry (domains.get last).models start
    owner)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) → Preflights
    domains sheet} {error : Rational}

variable (requests : SynchronizedSurfaceRequests
  (fun sheet => MeshCompatibility.surfaceMeshes partitions domains
    surfaceCuts sheet coarseDepth) fixed error)

variable
  (firstTraces : PiecePerimeterTraces (requests.entries.get
    firstEntry.sheet) first)
  (lastTraces : PiecePerimeterTraces (requests.entries.get
    lastEntry.sheet) last)

namespace HorizontalBoundaryRequest

variable {count : Nat}
  (pieces : Fin (count + 1) → HorizontalPieces (partitions.get
    first) (partitions.get last))
  (endpoints : EndpointPolygonPreparation
    (leftEntry := firstEntry) (rightEntry := lastEntry)
    (EndpointGeometry.horizontalPieces firstTraces
      lastTraces pieces))

variable (traces : Traces
  firstEntry lastEntry requests pieces)
  {pieceAllowance polygonAllowance : Rational} {floor stage : Nat}

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces (FacePerimeterTraces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.SeamAreas (seamValues)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh (ClippedAssembly)

variable {firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces}

/-- The paid horizontal boundary request bounds the actual top and bottom area difference for each retained matched
piece.

The bound uses the original numerical cache, owned perimeters and homogeneous coefficient factor. -/
theorem Request.piece_accurate
    (request : Request firstEntry lastEntry requests firstTraces lastTraces pieces endpoints
      traces pieceAllowance polygonAllowance floor)
    (later : request.index ≤ stage) (cache : Numerics domains stage) (coefficients :
      GaussianVector
      genus)
    (piece : Fin (count + 1))
    (left : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
      ((RectangularOwnedPerimeterTraces.topOwned (firstTraces.get (pieces piece).firstPiece)).indexed vertex)))
    (right : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
      ((RectangularOwnedPerimeterTraces.bottomOwned (lastTraces.get (pieces piece).lastPiece)).indexed vertex))) :
    Data.Gaussian.Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : Rational)^2 * (FiniteSum.Fin.sumFin (fun i => Data.Gaussian.Norm.Basic.normSq
        (coefficients i)))^2 * pieceAllowance := by
  let leftAssembly := ClippedAssembly.build
    (((requests.entries.get firstEntry.sheet).meshes.get first).entries.get (pieces piece).firstPiece)
    (SeamAreas.seamValues (sheet := firstEntry.sheet) cache coefficients first)
  let rightAssembly := ClippedAssembly.build
    (((requests.entries.get lastEntry.sheet).meshes.get last).entries.get (pieces piece).lastPiece)
    (SeamAreas.seamValues (sheet := lastEntry.sheet) cache coefficients last)
  exact (request.entries.get piece).owned_accurate ((request.entries_le piece).trans later)
    (fun i => cache.atDomain first firstEntry.sheet i) (fun i => cache.atDomain last lastEntry.sheet i) coefficients
    (firstTraces.get (pieces piece).firstPiece) (lastTraces.get (pieces piece).lastPiece) left right
    leftAssembly rightAssembly (Perimeter.build leftAssembly) (Perimeter.build rightAssembly)
    (((requests.entries.get firstEntry.sheet).mesh_depth first (pieces piece).firstPiece).trans (requests.depth_eq
      firstEntry.sheet)).symm
    (((requests.entries.get lastEntry.sheet).mesh_depth last (pieces piece).lastPiece).trans (requests.depth_eq
      lastEntry.sheet)).symm
    rfl (pieces piece).joined

/-- The paid horizontal boundary request bounds the actual endpoint-polygon area difference on the same retained piece
list and numerical cache. -/
theorem Request.polygon_accurate
    (request : Request firstEntry lastEntry requests firstTraces lastTraces pieces endpoints
      traces pieceAllowance polygonAllowance floor)
    (later : request.index ≤ stage) (cache : Numerics domains stage) (coefficients :
      GaussianVector
      genus)
    (left : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
      ((JoinedCenteredArea.endpointPolygon (fun piece => RectangularOwnedPerimeterTraces.topOwned (firstTraces.get
        (pieces piece).firstPiece))).indexed vertex)))
    (right : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
      ((JoinedCenteredArea.endpointPolygon (fun piece => RectangularOwnedPerimeterTraces.bottomOwned (lastTraces.get
        (pieces piece).lastPiece))).indexed vertex))) :
    Data.Gaussian.Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : Rational)^2 * (FiniteSum.Fin.sumFin (fun i => Data.Gaussian.Norm.Basic.normSq
        (coefficients i)))^2 * polygonAllowance :=
  request.polygon.original_accurate (request.polygon_le.trans later)
    (fun i => cache.atDomain first firstEntry.sheet i) (fun i => cache.atDomain last lastEntry.sheet i) coefficients
    (fun _ _ => Sample.build _) (fun _ _ => Sample.build _)
    (fun _ _ => Sample.build _) (fun _ _ => Sample.build _) left right

end HorizontalBoundaryRequest
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryAccuracy
