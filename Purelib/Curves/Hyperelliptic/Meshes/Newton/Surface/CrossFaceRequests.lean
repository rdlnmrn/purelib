module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SidePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CrossFaceSides
public import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.BoundaryPieces
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.ConjugateEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateEnergy
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

@[expose] public section

/-! Coefficient-independent numerical contacts on the actual complete-surface
cross-face traces. The supplied entries certify the common root and the sheets
of the already retained domains. The trace uses the shared spatial depth,
and every contact index covers the synchronized surface-energy requests. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CrossFaceRequests

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational} {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original} {frames :
    SquareRoot.Grid.RootFrames grid.shrunk.prepared.grid}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank frames grid.faces.regulars} {partitions
    : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {surfaceCuts : MeshCompatibility.SurfaceCuts partitions domains}
  {first last : Fin grid.faces.regulars.length}
  {start : Gaussian.Basic.Canonical} {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)}
  (firstEntry : PuncturedGrid.Face.Entries.FaceModels.Entry (domains.get first).models start owner)
  (lastEntry : PuncturedGrid.Face.Entries.FaceModels.Entry (domains.get last).models start owner)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights domains
    sheet} {error : Fraction.Rational}

variable (requests : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests
  (fun sheet => MeshCompatibility.surfaceMeshes partitions domains surfaceCuts sheet
    coarseDepth) fixed error)

/-- Prepare coefficient-independent energy contacts on the actual horizontal cross-face trace, meeting both the
synchronized request stage and supplied floor. -/
def horizontalFaceRequest
    (pieces : BoundaryPieces.HorizontalPieces (partitions.get first) (partitions.get
      last))
    (trace : (CrossFaceSides.horizontalFaceSide (requests.entries.get
      firstEntry.sheet) (requests.entries.get lastEntry.sheet)
      first last pieces.firstPiece pieces.lastPiece
      pieces.lower_eq pieces.upper_eq pieces.joined).Trace requests.depth)
    (origin : trace.point (trace.vertices.indexed 0) = start)
    (allowance : Fraction.Rational) (positive : 0 < allowance) (floor : Nat) :
    let contacts := PuncturedGrid.Matched.SidePreparation.MatchedSidePreparation.build
      (leftEntry := firstEntry) (rightEntry := lastEntry) trace origin
    PuncturedGrid.Matched.ConjugateEnergy.MatchedSidePreparation.EnergyRequest contacts allowance
      (max requests.index floor) :=
  PuncturedGrid.Matched.ConjugateEnergy.MatchedSidePreparation.EnergyRequest.build
    (PuncturedGrid.Matched.SidePreparation.MatchedSidePreparation.build (leftEntry := firstEntry)
      (rightEntry := lastEntry) trace origin)
    allowance positive (max requests.index floor)

/-- Prepare coefficient-independent energy contacts on the actual vertical cross-face trace, meeting both the
synchronized request stage and supplied floor. -/
def verticalFaceRequest
    (pieces : BoundaryPieces.VerticalPieces (partitions.get first) (partitions.get
      last))
    (trace : (CrossFaceSides.verticalFaceSide (requests.entries.get
      firstEntry.sheet) (requests.entries.get lastEntry.sheet)
      first last pieces.firstPiece pieces.lastPiece
      pieces.lower_eq pieces.upper_eq pieces.joined).Trace requests.depth)
    (origin : trace.point (trace.vertices.indexed 0) = start)
    (allowance : Fraction.Rational) (positive : 0 < allowance) (floor : Nat) :
    let contacts :=
      PuncturedGrid.Matched.VerticalSidePreparation.MatchedVerticalSidePreparation.build
      (leftEntry := firstEntry) (rightEntry := lastEntry) trace origin
    PuncturedGrid.Matched.VerticalConjugateEnergy.MatchedVerticalSidePreparation.EnergyRequest
      contacts allowance (max requests.index floor) :=
  PuncturedGrid.Matched.VerticalConjugateEnergy.MatchedVerticalSidePreparation.EnergyRequest.build
    (PuncturedGrid.Matched.VerticalSidePreparation.MatchedVerticalSidePreparation.build (leftEntry
      := firstEntry) (rightEntry := lastEntry) trace origin)
    allowance positive (max requests.index floor)

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CrossFaceRequests
