module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawJoiningSchedule
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalContactRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.BandBoundary
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSurfaceSchedule
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonPhysicalSurfaceSchedule
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

public section

/-! Shared surface traces supply the contact and remaining-band requests on
one later threshold, without rebuilding the retained surface or sewing banks. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawBoundarySchedule

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid (RawEnergyGrid)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRawSurfaceSchedule (SurfaceSchedule)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule (SewingSchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawJoiningSchedule (RawJoiningSchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonGlobalContactRequest.SynchronizedSurfaceRequests (
  GlobalContactRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.BandBoundary.SynchronizedSurfaceRequests
  (RemainingBandRequest)
open Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests (PerimeterTraces)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget (rawEnergyAllowance
  rawEnergyAllowance_positive)
open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin
    2}
  {ordered : Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank
    sheet} {paired : Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered}
  {preparation : NewtonPreparation base.bank.toBranchCellBank} {radius : Data.Rat.Fraction.Rational}
  {observations : ProtectedObservations base.bank.toBranchCellBank}
  {gridData : RawEnergyGrid observations preparation radius}
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap} {physicalMinimum physicalFloor
    sewingFloor : Nat}
  (surfaceData : SurfaceSchedule gridData regular physicalMinimum physicalFloor)
  (sewingData : SewingSchedule gridData sewingFloor)

variable {joiningFloor : Nat}
  (joiningData : RawJoiningSchedule (paired := paired) surfaceData sewingData joiningFloor)

open Purelib.Curves.Hyperelliptic in
/-- Retained contact and remaining-band requests for a raw surface boundary.

Keeps the original perimeter traces, both contact orientations and remaining-band bank, synchronized with the existing
joining schedule. -/
structure RawBoundarySchedule (floor : Nat) where
  /-- Actual perimeter traces of the retained physical surface request. -/ traces : PerimeterTraces
    surfaceData.schedule.surface
  /-- Global contact request on those traces and original compatible lifted grid. -/ contacts : GlobalContactRequest
    surfaceData.schedule.surface gridData.compatible gridData.lifted.mesh traces
    (rawEnergyAllowance observations) floor
  /-- Remaining-band request retaining the original excision and same traces. -/ remaining :
    Meshes.Newton.Complement.BandBoundary.SynchronizedSurfaceRequests.RemainingBandRequest gridData.excision traces
    floor
  /-- Common numerical index for joining, contacts and remaining bands. -/ index : Nat
  /-- Exact nested maximum of the three retained indices. -/ index_eq : index = max joiningData.index (max
    contacts.index remaining.index)
  /-- The joining schedule index lies below the common index. -/ joining_le : joiningData.index ≤ index
  /-- The global contact index lies below the common index. -/ contacts_le : contacts.index ≤ index
  /-- The remaining-band index lies below the common index. -/ remaining_le : remaining.index ≤ index

constructive_injectivity RawBoundarySchedule

namespace RawBoundarySchedule

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Curves.Hyperelliptic.Topology in
/-- Build raw boundary requests from the retained perimeter traces.

Constructs the traces once, reuses them for contact and remaining-band requests, and keeps the exact maximum with the
joining index. -/
@[expose] def build (floor : Nat) : RawBoundarySchedule surfaceData sewingData joiningData floor :=
  let traces := NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests.PerimeterTraces.build
    surfaceData.schedule.surface
  let contacts := NewtonGlobalContactRequest.SynchronizedSurfaceRequests.GlobalContactRequest.build
    surfaceData.schedule.surface gridData.compatible gridData.lifted.mesh traces
    (rawEnergyAllowance observations) (rawEnergyAllowance_positive observations) floor
  let remaining := Meshes.Newton.Complement.BandBoundary.SynchronizedSurfaceRequests.RemainingBandRequest.build
    gridData.excision traces floor
  ⟨traces, contacts, remaining, max joiningData.index (max contacts.index remaining.index), rfl,
    Data.Nat.Order.le_max_left _ _, (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _),
    (Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)⟩

end RawBoundarySchedule
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawBoundarySchedule
