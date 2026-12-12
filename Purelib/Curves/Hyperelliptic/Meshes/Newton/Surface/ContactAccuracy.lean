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
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredComparison
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Integration.Path.JoinedCenteredArea
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointAccuracy
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Integration.Path.PairedEndpointPolygon
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition
import Purelib.Tactic.Ring

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters

open Purelib.Data.Rat

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Periods

@[expose] public section

/-! Requested endpoint error and piece contact error give a homogeneous
complete-face bound, retaining the polygon of joins between pieces. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.ContactAccuracy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces (HorizontalPieces VerticalPieces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointRequests (horizontalEndpointRequest
  verticalEndpointRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointAccuracy
  (horizontalEndpointRequest_accurate verticalEndpointRequest_accurate)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredComparison
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceIndices (columns rows columns_eq rows_eq)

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
  {first last : Fin grid.faces.regulars.length}
  {start : Gaussian} {owner : SquareRootContinuationChain.Owner
    (curve.polynomial.eval start)}
  (firstEntry : PuncturedGrid.Face.Entries.FaceModels.Entry (domains.get
    first).models start owner)
  (lastEntry : PuncturedGrid.Face.Entries.FaceModels.Entry (domains.get last).models
    start owner)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet} {error :
    Rational}

variable (requests : SynchronizedSurfaceRequests
  (fun sheet => MeshCompatibility.surfaceMeshes partitions domains
    surfaceCuts sheet coarseDepth) fixed error)

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces (FacePerimeterTraces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters.FacePerimeterTraces (Centered ownerValues)

open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonObservationLocalEnergy.LocalMeshes (Numerics)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

variable {stage : Nat} (cache : Numerics
  domains stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)

/-- The actual complete top/bottom face-area discrepancy is paid by the original endpoint request and all retained
horizontal piece comparisons.

The bound preserves the squared piece count and homogeneous coefficient factor, including the original joining polygon
contribution. -/
theorem horizontal_contact_accurate
    (firstTraces : PerimeterTraces.FacePerimeterTraces (requests.entries.get firstEntry.sheet) first)
    (lastTraces : PerimeterTraces.FacePerimeterTraces (requests.entries.get lastEntry.sheet) last)
    (equal : (partitions.get first).cuts.x.intervals = (partitions.get last).cuts.x.intervals)
    (adjacent : (grid.faces.regulars[first.val]'first.isLt).cell.box.yUpper =
      (grid.faces.regulars[last.val]'last.isLt).cell.box.yLower)
    (origin : (EndpointGeometry.horizontalPieces firstTraces.pieces lastTraces.pieces
      (HorizontalPieces.build _ _ equal adjacent)).points 0 = start)
    (allowance : Rational) (positive : 0 < allowance) (floor : Nat)
    (later : (EndpointRequests.horizontalEndpointRequest firstEntry lastEntry requests firstTraces.pieces
      lastTraces.pieces
      equal adjacent origin allowance positive floor).index ≤ stage)
    (firstPolygon : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
      ((JoinedCenteredArea.endpointPolygon firstTraces.pieces.topPieces).indexed vertex)))
    (lastPolygon : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
      ((JoinedCenteredArea.endpointPolygon (fun index => lastTraces.pieces.bottomPieces
        (Fin.cast ((PieceIndices.columns_eq (partitions.get first)).trans ((congrArg List.length equal).trans
          (PieceIndices.columns_eq (partitions.get last)).symm)) index))).indexed vertex)))
    (firstSamples : Centered firstTraces cache coefficients)
    (lastSamples : Centered lastTraces cache coefficients)
    (firstPieces : (index : Fin (PieceIndices.columns (partitions.get first) + 1)) →
      Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
        ((firstTraces.pieces.topPieces index).indexed vertex)))
    (lastPieces : (index : Fin (PieceIndices.columns (partitions.get first) + 1)) →
      Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
        ((lastTraces.pieces.bottomPieces (Fin.cast ((PieceIndices.columns_eq (partitions.get first)).trans
          ((congrArg List.length equal).trans (PieceIndices.columns_eq (partitions.get last)).symm)) index)).indexed
            vertex)))
    {pieceAllowance : Rational}
    (piecesBound : ∀ index, Basic.normSq ((firstPieces index).centeredArea - (lastPieces
      index).centeredArea) ≤
      (genus : Rational) ^ 2 * (FiniteSum.Fin.sumFin (fun i => Basic.normSq
        (coefficients i))) ^ 2 * pieceAllowance) :
    Basic.normSq (firstSamples.top.centeredArea - lastSamples.bottom.centeredArea) ≤
      2 * (genus : Rational) ^ 2 * (FiniteSum.Fin.sumFin (fun i => Basic.normSq
        (coefficients i))) ^ 2 *
        (((PieceIndices.columns (partitions.get first) + 1 : Nat) : Rational) ^ 2 * pieceAllowance + allowance)
          := by
  have polygonBound := EndpointAccuracy.horizontalEndpointRequest_accurate firstEntry lastEntry requests cache
    coefficients
    firstTraces lastTraces equal adjacent origin allowance positive floor later firstPolygon lastPolygon
  have bound := FacePerimeterComparison.horizontal
    ((PieceIndices.columns_eq (partitions.get first)).trans ((congrArg List.length equal).trans (PieceIndices.columns_eq
      (partitions.get last)).symm))
    firstSamples lastSamples firstPieces lastPieces firstPolygon lastPolygon piecesBound polygonBound
  exact bound.trans_eq (by ring1)

/-- The actual complete right/left face-area discrepancy is paid by the original endpoint request and all retained
vertical piece comparisons.

The bound preserves the squared piece count and homogeneous coefficient factor, including the original joining polygon
contribution. -/
theorem vertical_contact_accurate
    (firstTraces : PerimeterTraces.FacePerimeterTraces (requests.entries.get firstEntry.sheet) first)
    (lastTraces : PerimeterTraces.FacePerimeterTraces (requests.entries.get lastEntry.sheet) last)
    (equal : (partitions.get first).cuts.y.intervals = (partitions.get last).cuts.y.intervals)
    (adjacent : (grid.faces.regulars[first.val]'first.isLt).cell.box.xUpper =
      (grid.faces.regulars[last.val]'last.isLt).cell.box.xLower)
    (origin : (EndpointGeometry.verticalPieces firstTraces.pieces lastTraces.pieces
      (VerticalPieces.build _ _ equal adjacent)).points 0 = start)
    (allowance : Rational) (positive : 0 < allowance) (floor : Nat)
    (later : (EndpointRequests.verticalEndpointRequest firstEntry lastEntry requests firstTraces.pieces
      lastTraces.pieces
      equal adjacent origin allowance positive floor).index ≤ stage)
    (firstPolygon : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
      ((JoinedCenteredArea.endpointPolygon firstTraces.pieces.rightPieces).indexed vertex)))
    (lastPolygon : Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
      ((JoinedCenteredArea.endpointPolygon (fun index => lastTraces.pieces.leftPieces
        (Fin.cast ((PieceIndices.rows_eq (partitions.get first)).trans ((congrArg List.length equal).trans
          (PieceIndices.rows_eq (partitions.get last)).symm)) index))).indexed vertex)))
    (firstSamples : Centered firstTraces cache coefficients)
    (lastSamples : Centered lastTraces cache coefficients)
    (firstPieces : (index : Fin (PieceIndices.rows (partitions.get first) + 1)) →
      Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients first
        ((firstTraces.pieces.rightPieces index).indexed vertex)))
    (lastPieces : (index : Fin (PieceIndices.rows (partitions.get first) + 1)) →
      Sample (fun vertex => FacePerimeterTraces.ownerValues cache coefficients last
        ((lastTraces.pieces.leftPieces (Fin.cast ((PieceIndices.rows_eq (partitions.get first)).trans
          ((congrArg List.length equal).trans (PieceIndices.rows_eq (partitions.get last)).symm)) index)).indexed
            vertex)))
    {pieceAllowance : Rational}
    (piecesBound : ∀ index, Basic.normSq ((firstPieces index).centeredArea - (lastPieces
      index).centeredArea) ≤
      (genus : Rational) ^ 2 * (FiniteSum.Fin.sumFin (fun i => Basic.normSq
        (coefficients i))) ^ 2 * pieceAllowance) :
    Basic.normSq (firstSamples.right.centeredArea - lastSamples.left.centeredArea) ≤
      2 * (genus : Rational) ^ 2 * (FiniteSum.Fin.sumFin (fun i => Basic.normSq
        (coefficients i))) ^ 2 *
        (((PieceIndices.rows (partitions.get first) + 1 : Nat) : Rational) ^ 2 * pieceAllowance + allowance) :=
          by
  have polygonBound := EndpointAccuracy.verticalEndpointRequest_accurate firstEntry lastEntry requests cache
    coefficients
    firstTraces lastTraces equal adjacent origin allowance positive floor later firstPolygon lastPolygon
  have bound := FacePerimeterComparison.vertical
    ((PieceIndices.rows_eq (partitions.get first)).trans ((congrArg List.length equal).trans (PieceIndices.rows_eq
      (partitions.get last)).symm))
    firstSamples lastSamples firstPieces lastPieces firstPolygon lastPolygon piecesBound polygonBound
  exact bound.trans_eq (by ring1)

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.ContactAccuracy
