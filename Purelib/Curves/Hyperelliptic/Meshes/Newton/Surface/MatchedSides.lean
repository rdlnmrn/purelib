module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PieceIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
public import Purelib.Integration.Readings.RectangularObservationEndpoints
import Init.Data.Fin.Basic
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfacePartition

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility

open Purelib.Data.Vector

open Purelib.Integration.Readings.RectangularMatchedObservationSides

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide

@[expose] public section

/-! Matched boundary traces between complete regular-face pieces. The common
spatial depth and both original model owners are retained on every segment. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MatchedSides

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy (Preflights)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions SurfaceRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)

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
    grid.faces.regulars} {sheet : Fin 2}
  {partitions : SurfacePartitions observations grid}
  {surfaceCuts : SurfaceCuts partitions domains}
    {depth : Nat}
  {fixed : Preflights domains sheet} {error :
    Rational}

variable (request : Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy.SurfaceRequest partitions
  (MeshCompatibility.surfaceMeshes partitions domains surfaceCuts
  sheet depth) fixed error)

/-- On a horizontal side the upper piece is the left trace, so its bottom minus the lower piece's top agrees with the
face-assembly seam orientation. -/
def horizontalSeamSide (position : Fin grid.faces.regulars.length)
    (column : Fin ((PieceIndices.columns (partitions.get position)) + 1)) (row : Fin (PieceIndices.rows (partitions.get
      position))) :
    let partition := partitions.get position
    let above := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column row.succ)
    let below := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column row.castSucc)
    MatchedHorizontalSide above below (Fin.cast above.boundaryRows_eq 0)
      (Fin.cast below.boundaryRows_eq (Fin.last below.boundaryRows))
      (partition.cuts.boxes[(PieceIndices.pieceIndex partition column row.castSucc).val]'(PieceIndices.pieceIndex
        partition column row.castSucc).isLt).yUpper := by
  let partition := partitions.get position
  let above := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column row.succ)
  let below := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column row.castSucc)
  apply MatchedHorizontalSide.build above below _ _ _ (SurfaceRequest.mesh_x_compatible request position column row.succ
    row.castSucc)
  · have equal := above.y_first.trans (PieceIndices.vertical_neighbor partition column row).symm
    exact ⟨equal.le, equal.symm.le.trans
      (above.partition.y.intervals[(Fin.cast above.boundaryRows_eq 0).val]'(Fin.cast above.boundaryRows_eq
        0).isLt).ordered.le⟩
  · have equal := below.y_last
    exact ⟨(below.partition.y.intervals[(Fin.cast below.boundaryRows_eq (Fin.last below.boundaryRows)).val]'
      (Fin.cast below.boundaryRows_eq (Fin.last below.boundaryRows)).isLt).ordered.le.trans equal.le, equal.ge⟩

/-- On a vertical side the left piece's right trace precedes the right piece's left trace, again with the face-assembly
orientation. -/
def verticalSeamSide (position : Fin grid.faces.regulars.length)
    (column : Fin (PieceIndices.columns (partitions.get position))) (row : Fin ((PieceIndices.rows (partitions.get
      position)) + 1)) :
    let partition := partitions.get position
    let left := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column.castSucc row)
    let right := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column.succ row)
    MatchedVerticalSide left right (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))
      (Fin.cast right.boundaryColumns_eq 0)
      (partition.cuts.boxes[(PieceIndices.pieceIndex partition column.castSucc row).val]'(PieceIndices.pieceIndex
        partition column.castSucc row).isLt).xUpper := by
  let partition := partitions.get position
  let left := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column.castSucc row)
  let right := (request.meshes.get position).entries.get (PieceIndices.pieceIndex partition column.succ row)
  apply MatchedVerticalSide.build left right _ _ _ (SurfaceRequest.mesh_y_compatible request position column.castSucc
    column.succ row)
  · have equal := left.x_last
    exact ⟨(left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns)).val]'
      (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns)).isLt).ordered.le.trans equal.le, equal.ge⟩
  · have equal := right.x_first.trans (PieceIndices.horizontal_neighbor partition column row).symm
    exact ⟨equal.le, equal.symm.le.trans
      (right.partition.x.intervals[(Fin.cast right.boundaryColumns_eq 0).val]'(Fin.cast right.boundaryColumns_eq
        0).isLt).ordered.le⟩

/-- Cached matched horizontal and vertical traces between the actual adjacent pieces of one retained face.

Every trace uses the shared request depth and preserves both original model owners and the face-assembly seam
orientation. -/
structure SeamTraces (position : Fin grid.faces.regulars.length) where
  /-- The cached matched traces between vertically adjacent retained pieces. -/ horizontal : DependentVector
    (fun column : Fin ((PieceIndices.columns (partitions.get position)) + 1) =>
    DependentVector (fun row : Fin (PieceIndices.rows (partitions.get position)) =>
      (MatchedSides.horizontalSeamSide request position column row).Trace
      request.depth))
  /-- The cached matched traces between horizontally adjacent retained pieces. -/ vertical : DependentVector
    (fun column : Fin (PieceIndices.columns (partitions.get position)) =>
    DependentVector (fun row : Fin ((PieceIndices.rows (partitions.get position)) + 1) =>
      (MatchedSides.verticalSeamSide request position column row).Trace
      request.depth))

constructive_injectivity SeamTraces

/-- Construct and cache each actual piece-seam trace at the common retained spatial depth. -/
def SeamTraces.build (position : Fin grid.faces.regulars.length) :
  SeamTraces request position :=
  ⟨DependentVector.ofFn fun column => DependentVector.ofFn fun row =>
      Trace.build (MatchedSides.horizontalSeamSide request position column
        row) request.depth,
    DependentVector.ofFn fun column => DependentVector.ofFn fun row =>
      Trace.build (MatchedSides.verticalSeamSide request position column row)
        request.depth⟩

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MatchedSides
