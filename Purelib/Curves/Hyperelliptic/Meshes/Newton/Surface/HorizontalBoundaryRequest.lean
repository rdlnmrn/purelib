module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CrossFaceSides
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.EndpointGeometry
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceOrigins
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointTraceHandoffs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugateEnergy
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Integration.RectangularEndpointPieceOrigins
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceRequests
import Init.Prelude
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SidePreparation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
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
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition

open Purelib.Roots.SquareRoot.Continuation

public section

/-! One retained request bank and common tail cover the endpoint polygon
and every matched piece on a complete face boundary. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryRequest

open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceOrigins
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy.EndpointPolygonPreparation
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointTraceHandoffs
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugateEnergy
open Purelib.Data.Rat
open Purelib.Data.Vector
open Purelib.Curves.Hyperelliptic.Integration.RectangularEndpointPieceOrigins
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide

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

section HorizontalBoundaryRequest

variable {count : Nat}
  (pieces : Fin (count + 1) → HorizontalPieces (partitions.get
    first) (partitions.get last))
  (endpoints : PuncturedGrid.EndpointPolygonPreparation
    (leftEntry := firstEntry) (rightEntry := lastEntry)
    (EndpointGeometry.horizontalPieces firstTraces
      lastTraces pieces))

/-- The original matched horizontal trace on every retained cross-face piece at the shared surface depth. -/
@[expose] def Traces := DependentVector (fun piece =>
  (CrossFaceSides.horizontalFaceSide (requests.entries.get firstEntry.sheet) (requests.entries.get lastEntry.sheet)
    first last (pieces piece).firstPiece (pieces piece).lastPiece
    (pieces piece).lower_eq (pieces piece).upper_eq (pieces piece).joined).Trace requests.depth)

namespace Traces

/-- Construct each original matched horizontal trace on its retained cross-face side and common surface depth. -/
@[expose] def build :
  Traces firstEntry
  lastEntry requests pieces :=
  DependentVector.ofFn fun piece =>
    Trace.build
      (CrossFaceSides.horizontalFaceSide (requests.entries.get firstEntry.sheet) (requests.entries.get lastEntry.sheet)
        first last (pieces piece).firstPiece (pieces piece).lastPiece
        (pieces piece).lower_eq (pieces piece).upper_eq (pieces piece).joined) requests.depth

end Traces

variable (traces : Traces
  firstEntry lastEntry requests pieces)

/-- The original horizontal conjugate energy request bank, using the retained endpoint contacts and piece origins. -/
@[expose] def PieceRequests (allowance : Rational) (floor : Nat) := DependentVector (fun piece =>
  let vertex := VertexTrace.pairedEndpointStart
    (fun index => RectangularOwnedPerimeterTraces.topOwned (firstTraces.get (pieces index).firstPiece))
    (fun index => RectangularOwnedPerimeterTraces.bottomOwned (lastTraces.get (pieces index).lastPiece)) piece
  let contact := EndpointPolygonPreparation.horizontalAt endpoints vertex (traces.get piece)
    (EndpointGeometry.horizontalPiece_origin firstTraces lastTraces pieces piece (traces.get piece))
  MatchedSidePreparation.EnergyRequest contact allowance (max requests.index floor))

namespace PieceRequests

/-- Prepare every original horizontal piece energy request from its retained endpoint contact and actual piece origin.
-/
@[expose] def build (allowance : Rational) (positive : 0 < allowance) (floor : Nat) :
    PieceRequests
      firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces allowance floor :=
  DependentVector.ofFn fun piece => PieceRequests.horizontalPieceRequest firstEntry lastEntry requests
    firstTraces lastTraces pieces endpoints piece (traces.get piece) allowance positive floor

end PieceRequests

variable {pieceAllowance polygonAllowance : Rational} {floor : Nat}

namespace PieceRequests

/-- The supplied common stage pays every original horizontal piece request. -/
@[expose] def IndexBound
    (entries :
      PieceRequests
      firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces pieceAllowance floor)
    (index : Nat) : Prop := ∀ piece, (entries.get piece).index ≤ index

end PieceRequests

/-- A complete horizontal boundary schedule retaining its endpoint polygon and every original matched piece request.

One common stage pays both request families, the original surface schedule and the supplied floor. -/
structure Request (pieceAllowance polygonAllowance : Rational) (floor : Nat) where
  /-- The original endpoint polygon energy request with the retained surface and numerical floors. -/ polygon :
    EnergyRequest endpoints polygonAllowance (max requests.index floor)
  /-- All original horizontal matched-piece energy requests on the same retained endpoint preparation. -/ entries :
    PieceRequests
    firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces pieceAllowance floor
  /-- The cached common stage paying the original complete boundary schedule. -/ index : Nat
  /-- The common stage pays the original retained endpoint polygon request. -/ polygon_le : polygon.index ≤ index
  /-- The common stage pays every original retained piece request. -/ entries_le :
    PieceRequests.IndexBound
    firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces entries index
  /-- The common stage pays the original synchronized surface requests. -/ surface_le : requests.index ≤ index
  /-- The common stage is no smaller than the original requested floor. -/ floor_le : floor ≤ index

constructive_injectivity Request

namespace Request

/-- Prepare the original endpoint polygon and all horizontal piece requests, then retain one maximum stage paying the
complete boundary schedule. -/
@[expose] def build (pieceAllowance polygonAllowance : Rational)
    (piecePositive : 0 < pieceAllowance) (polygonPositive : 0 < polygonAllowance) (floor : Nat) :
    Request firstEntry
      lastEntry requests firstTraces lastTraces pieces endpoints traces pieceAllowance polygonAllowance floor := by
  let polygon := EnergyRequest.build endpoints polygonAllowance polygonPositive
    (max requests.index floor)
  let entries :=
    PieceRequests.build
    firstEntry lastEntry requests firstTraces lastTraces pieces endpoints traces
    pieceAllowance piecePositive floor
  let maximum := entries.maximum fun _ request => request.index
  refine ⟨polygon, entries, max polygon.index maximum, Data.Nat.Order.le_max_left _ _, ?_, ?_, ?_⟩
  · intro piece
    exact (entries.get_le_maximum (fun _ request => request.index) piece).trans (Data.Nat.Order.le_max_right _ _)
  · exact (Data.Nat.Order.le_max_left _ _).trans (polygon.floor_le.trans (Data.Nat.Order.le_max_left _ _))
  · exact (Data.Nat.Order.le_max_right _ _).trans (polygon.floor_le.trans (Data.Nat.Order.le_max_left _ _))

end Request

end HorizontalBoundaryRequest
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.HorizontalBoundaryRequest
