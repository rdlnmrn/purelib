module
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RegionAggregate
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalRegionPartition
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Surface.Sewn.Selection.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.RegionAggregate
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational.Budget

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

open Purelib

@[expose] public section

/-! The original ordered regular and branch regions account for the whole
shared cut surface, with a single requested aggregate error. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalRegionsComparison

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank}
    {target radius : Fraction.Rational}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius} {current :
    Meshes.LiftedPuncturedGrid grid.punctured}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank current.frames grid.faces.regulars}
    {differential : Differentials.Basic.Differential genus}

open Purelib.Integration in
/-- No original-cell area remains unexplained. Every canonical polygon
comes from the retained original compiler or original based branch bank;
all physical inner boundaries, sewn jumps and offsets remain explicit in
the cached corrections, rather than being silently declared negligible. -/
theorem original_regions_accurate (ordered :
  PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet) (newSheet
  : Fin 2)
    (branchSheet : Branches.BranchIsolation.Data.Index branches → Fin 2) (excision :
      AllHoles.Excision.AllHoleExcision grid current)
    (fixed : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains differential) (error :
      Fraction.Rational) (positive : 0 < error) (floor : Nat) :
    let reference := fun point member => (PuncturedGrid.LoopMonodromy.BranchCellBank.referenceAt
      grid.punctured.bank.toBranchCellBank point member).toLoop
    let compiled :=
      PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition.compileResplit
      grid.shrunk.included current.edges current.vertices
      reference (PuncturedGrid.BasedBranchTours.FramedBranchCellBank.baseMember base.bank)
        ordered.prepared.partition newSheet
    let part := Aggregate.perTerm error 2
    let partPositive := Aggregate.perTerm_positive positive 2
    let regular := Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.build fixed
      (Aggregate.perTerm part compiled.regulars.length)
      (Aggregate.perTerm_positive partPositive _) floor compiled.regulars
    let branch := Branch.RegionAggregate.BranchRegionRequests.build bank branchSheet fixed
      (Aggregate.perTerm part excision.entries.length)
      (Aggregate.perTerm_positive partPositive _) floor excision.entries
    ∀ stage (shared : PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank differential stage
      domains) (readings : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings shared
      current.mesh)
      (surface : Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample current.cutPolygon.patch readings.values),
        max regular.index branch.index ≤ stage →
      let regularSamples :=
        Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.Samples.build readings
        surface regular
      let branchSamples := Branch.RegionAggregate.BranchRegionRequests.Samples.build
        readings surface branch
      Gaussian.Norm.Basic.normSq (surface.boundaryArea - (regularSamples.corrections +
        branchSamples.corrections) -
        ((regularSamples.polygons + branchSamples.polygons) + (regularSamples.polygons + branchSamples.polygons))) <
          error := by
  intro reference compiled part partPositive regular branch stage shared readings surface later regularSamples
    branchSamples
  let selected := fun cell => Surface.Sewn.Selection.Basic.SewnPrimitiveFaces.CachedSample.FaceSelection.build surface
    (RootContinuation.NewtonOriginalRegionPartition.NewtonGrid.originalCellMask current cell)
  have regularArea := regularSamples.areas_eq selected
  have branchArea := (branchSamples.areas_eq selected).trans
    (Branch.RegionAggregate.Ordered.branch_entries_sum ordered excision (fun index =>
      (selected (base.bank.cell index)).area)).symm
  have partition : regularSamples.areas + branchSamples.areas = surface.boundaryArea :=
    (congrArg₂ (· + ·) regularArea branchArea).trans
      (RootContinuation.NewtonOriginalRegionPartition.Ordered.original_regions_area_partition ordered newSheet surface
      selected)
  let regularError := regularSamples.areas - regularSamples.corrections - (regularSamples.polygons +
    regularSamples.polygons)
  let branchError := branchSamples.areas - branchSamples.corrections - (branchSamples.polygons + branchSamples.polygons)
  have regularBound : Gaussian.Norm.Basic.normSq regularError ≤ part :=
    (regularSamples.aggregate_accurate partPositive ((Nat.Order.le_max_left _ _).trans later)).le
  have branchBound : Gaussian.Norm.Basic.normSq branchError ≤ part :=
    (branchSamples.aggregate_accurate partPositive ((Nat.Order.le_max_right _ _).trans later)).le
  have estimate := Gaussian.Budget.Aggregate.normSq_sum_lt [regularError, branchError] positive (by
    intro value member
    rcases Data.List.Membership.mem_cons.mp member with rfl | member
    · exact regularBound
    · rcases Data.List.Membership.mem_cons.mp member with rfl | member
      · exact branchBound
      · exact (List.not_mem_nil member).elim)
  change Gaussian.Norm.Basic.normSq (regularError + (branchError + 0)) < error at estimate
  rw [add_zero] at estimate
  have equal : surface.boundaryArea - (regularSamples.corrections + branchSamples.corrections) -
      ((regularSamples.polygons + branchSamples.polygons) + (regularSamples.polygons + branchSamples.polygons)) =
      regularError + branchError := by
    rw [← partition]
    unfold regularError branchError
    ring1
  exact (congrArg Gaussian.Norm.Basic.normSq equal).trans_lt estimate

/-- Prepare the original magnitude bank and bound the complete retained regular and branch region residual.

One common stage pays the actual occurrence counts; the signed expression retains every original cut correction and
twice each original polygon area. -/
theorem original_regions_accurate_automatic (ordered :
  PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet) (newSheet
  : Fin 2)
    (branchSheet : Branches.BranchIsolation.Data.Index branches → Fin 2) (excision :
      AllHoles.Excision.AllHoleExcision grid current)
    (differential : Differentials.Basic.Differential genus) (error : Fraction.Rational) (positive : 0 <
      error) (floor : Nat) :
    let fixed : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains differential :=
      PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank.build domains differential
    let reference := fun point member => (PuncturedGrid.LoopMonodromy.BranchCellBank.referenceAt
      grid.punctured.bank.toBranchCellBank point member).toLoop
    let compiled :=
      PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition.compileResplit
      grid.shrunk.included current.edges current.vertices
      reference (PuncturedGrid.BasedBranchTours.FramedBranchCellBank.baseMember base.bank)
        ordered.prepared.partition newSheet
    let part := Aggregate.perTerm error 2
    let partPositive := Aggregate.perTerm_positive positive 2
    let regular := Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.build fixed
      (Aggregate.perTerm part compiled.regulars.length)
      (Aggregate.perTerm_positive partPositive _) floor compiled.regulars
    let branch := Branch.RegionAggregate.BranchRegionRequests.build bank branchSheet fixed
      (Aggregate.perTerm part excision.entries.length)
      (Aggregate.perTerm_positive partPositive _) floor excision.entries
    ∀ stage (shared : PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank differential stage
      domains) (readings : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings shared
      current.mesh)
      (surface : Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample current.cutPolygon.patch readings.values),
        max regular.index branch.index ≤ stage →
      let regularSamples :=
        Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.Samples.build readings
        surface regular
      let branchSamples := Branch.RegionAggregate.BranchRegionRequests.Samples.build
        readings surface branch
      Gaussian.Norm.Basic.normSq (surface.boundaryArea - (regularSamples.corrections +
        branchSamples.corrections) -
        ((regularSamples.polygons + branchSamples.polygons) + (regularSamples.polygons + branchSamples.polygons))) <
          error := by
  intro fixed reference compiled part partPositive regular branch stage shared readings surface later
  exact OriginalRegionsComparison.original_regions_accurate ordered newSheet branchSheet
    excision fixed error positive floor
    stage shared readings surface later

end Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalRegionsComparison
