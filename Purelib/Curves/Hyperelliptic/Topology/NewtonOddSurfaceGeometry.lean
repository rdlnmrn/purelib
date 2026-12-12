module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Data.Gaussian.Basic

public section

/-! Build the shared whole-face and observation meshes for the ramified source comparison. -/
namespace Purelib.Curves.Hyperelliptic.Topology.NewtonOddSurfaceGeometry

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy (SurfacePartitions)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility (SurfaceCuts surfaceMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest (BasisArcPreparations)
open Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts (SharedExteriorCuts)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests (SynchronizedSurfaceRequests)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)
open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {gridTarget radius : Rational}
  {grid : NewtonGrid preparation gridTarget radius}
  (observations : ProtectedObservations original) (partitions : SurfacePartitions observations grid)
  {lifted : LiftedPuncturedGrid grid.punctured}
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  (regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap)
  (domains : FaceDomainBank lifted.frames
    grid.faces.regulars)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Shared whole and piece geometry for odd surface comparisons.

Retains the canonical exterior basis preparations, shared cuts and sheet preflights, with whole-surface and partitioned
requests using the same raw-energy allowance. -/
structure OddSurfaceGeometry where
  /-- Actual exterior basis preparations for the retained regular region and domains. -/ preparations :
    BasisArcPreparations regular domains
  /-- The retained preparation bank equals its canonical construction. -/ preparations_eq : preparations =
    BasisArcPreparations.build regular domains
  /-- Shared exterior cuts for the original partitions and preparations. -/ shared : SharedExteriorCuts partitions
    preparations
  /-- Dependent bank of sheet preflight certificates. -/ fixed : Vector.DependentVector (fun sheet : Fin 2 =>
    RegularMeshes.Preflights domains sheet)
  /-- Whole two-sheet request using the shared source cuts and raw-energy allowance. -/ whole :
    Meshes.PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => RegularMeshes.build domains shared.source.cuts sheet 0)
    (fun sheet => fixed.get sheet) (NewtonRawEnergyBudget.rawEnergyAllowance observations)
  /-- Synchronized piece requests using the shared surface cuts and same allowance. -/ pieces :
    SynchronizedSurfaceRequests
    (fun sheet => surfaceMeshes partitions domains shared.surface sheet 0)
    (fun sheet => fixed.get sheet) (NewtonRawEnergyBudget.rawEnergyAllowance observations)

constructive_injectivity OddSurfaceGeometry

namespace OddSurfaceGeometry

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Construct shared odd surface geometry from its original owners.

Builds exterior preparations and common cuts once, then reuses the sheet preflight bank for both whole and piece
requests at the raw-energy target. -/
@[expose] def build : OddSurfaceGeometry observations partitions regular domains :=
  let preparations := BasisArcPreparations.build regular domains
  let shared := SharedExteriorCuts.build partitions preparations
    (RegularMeshes.CommonCuts.build domains)
      (SurfaceCuts.build partitions domains)
  let fixed := Vector.DependentVector.ofFn (RegularMeshes.preflights domains)
  let whole := Meshes.PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest.build
    (fun sheet => RegularMeshes.build domains shared.source.cuts sheet 0)
    (fun sheet => fixed.get sheet) (NewtonRawEnergyBudget.rawEnergyAllowance observations)
      (NewtonRawEnergyBudget.rawEnergyAllowance_positive observations)
  let pieces := SynchronizedSurfaceRequests.build
    (fun sheet => surfaceMeshes partitions domains shared.surface sheet 0)
    (fun sheet => fixed.get sheet) (NewtonRawEnergyBudget.rawEnergyAllowance observations)
      (NewtonRawEnergyBudget.rawEnergyAllowance_positive observations)
  ⟨preparations, rfl, shared, fixed, whole, pieces⟩

variable {observations partitions regular domains}
  (geometry : OddSurfaceGeometry observations partitions regular domains)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
/-- Read one retained exterior preparation as its canonical construction.

Uses the stored preparation-bank equality to recover the exact standard-differential preparation at the selected basis
index. -/
theorem preparation_readback (first : Fin genus) :
    geometry.preparations.get first =
      AllSurfacePreparation.build
      regular domains (standardDifferential first) := by
  rw [geometry.preparations_eq]
  exact Vector.DependentVector.ofFn_get _ _

end OddSurfaceGeometry
end Purelib.Curves.Hyperelliptic.Topology.NewtonOddSurfaceGeometry
