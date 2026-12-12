module
import Purelib.Algebra.Group.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.RegionAggregate
import Purelib.Curves.Hyperelliptic.Meshes.Newton.OrderedBranchPolygons
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RegionAggregate
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Topology.Mesh.RetracingWords
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalPeriodArea
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ConnectorRequest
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
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.Walk.ChainComparison
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational.Budget

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Polynomial

open Purelib.Curves.Hyperelliptic

open Purelib

@[expose] public section

/-! Pay the original compiler's connector terms in the shared surface-to-
period comparison, preserving the physical exterior and sewn corrections. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalPeriodComparison

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered} (prepared :
    PuncturedGrid.Paired.PeriodPrograms.Prepared paired)
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank}
    {target radius : Fraction.Rational}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius} {current :
    Meshes.LiftedPuncturedGrid grid.punctured}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank current.frames grid.faces.regulars}
    {differential : Fin genus}

/-- The same later numerical stage pays the region comparisons and both
copies of the connector error. The conclusion no longer contains any
compiler connector term or unexplained regular-region polygon. -/
theorem original_period_comparison (newSheet : Fin 2) (excision :
  AllHoles.Excision.AllHoleExcision grid current)
    (fixed : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains
      (Periods.PeriodMatrix.standardDifferential differential))
    (source : Differentials.Basic.Differential genus) (error : Fraction.Rational) (positive : 0 < error)
      (floor : Nat) :
    let reference := fun point member => (PuncturedGrid.LoopMonodromy.BranchCellBank.referenceAt
      grid.punctured.bank.toBranchCellBank point member).toLoop
    let compiled :=
      PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition.compileResplit
      grid.shrunk.included current.edges current.vertices
      reference (PuncturedGrid.BasedBranchTours.FramedBranchCellBank.baseMember base.bank)
        ordered.prepared.partition newSheet
    let localError := Aggregate.perTerm error 3
    let localPositive := Aggregate.perTerm_positive positive 3
    let part := Aggregate.perTerm localError 2
    let partPositive := Aggregate.perTerm_positive localPositive 2
    let regular := Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.build fixed
      (Aggregate.perTerm part compiled.regulars.length)
      (Aggregate.perTerm_positive partPositive _) floor compiled.regulars
    let branch := Branch.RegionAggregate.BranchRegionRequests.build bank
      (OrderedBranchPolygons.branchSheet ordered newSheet) fixed
      (Aggregate.perTerm part excision.entries.length)
      (Aggregate.perTerm_positive partPositive _) floor excision.entries
    let connectors := compiled.connectorRequest current.mesh fixed source localError localPositive floor
    ∀ stage (shared : PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential differential) stage domains)
      (readings : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings shared current.mesh)
        (surface : Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample current.cutPolygon.patch readings.values),
      max (max regular.index branch.index) connectors.val ≤ stage →
      let regularSamples :=
        Regular.RegionAggregate.NewtonGrid.RegularRegionRequests.Samples.build readings
        surface regular
      let branchSamples := Branch.RegionAggregate.BranchRegionRequests.Samples.build
        readings surface branch
      let value := PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh readings.values
      let physical := current.edges.chainArea current.vertices value
        (grid.shrunk.included.resplit base.bank.exterior
          (PuncturedGrid.BasedBranchTours.FramedBranchCellBank.baseMember base.bank)) newSheet +
        OriginalPeriodArea.resplitPeriodArea prepared grid.shrunk.included current.edges
          current.vertices newSheet value -
        OriginalPeriodArea.resplitEndCorrection (paired := paired) grid.shrunk.included
          current.edges current.vertices newSheet value
      Gaussian.Norm.Basic.normSq (surface.boundaryArea - (regularSamples.corrections +
        branchSamples.corrections) - (physical + physical)) < error := by
  intro reference compiled localError localPositive part partPositive regular branch connectors
    stage shared readings surface later regularSamples branchSamples value physical
  have region := OriginalPeriodArea.original_period_area_accurate prepared newSheet excision
    fixed localError localPositive floor
    stage shared readings surface ((Nat.Order.le_max_left _ _).trans later)
  have connector := connectors.property stage shared readings ((Nat.Order.le_max_right _ _).trans later)
  let correction := Topology.Mesh.RetracingWords.AreaTerm.total value compiled.connectorTerms
  have connectorRead : Topology.Mesh.RetracingWords.AreaTerm.total value compiled.areaTerms -
      Geometry.Grid.CellBoundary.sumValues (fun occurrence => Topology.Mesh.RetracingWords.wordArea value
        occurrence.word) compiled.regulars = correction := by
    exact (congrArg (fun total => total - Geometry.Grid.CellBoundary.sumValues
      (fun occurrence => Topology.Mesh.RetracingWords.wordArea value occurrence.word) compiled.regulars)
      (compiled.area_split value)).trans (Algebra.Group.add_sub_cancel_left _ _)
  have connectorBound : Gaussian.Norm.Basic.normSq (-correction) ≤ localError := by
    rw [Gaussian.Norm.Basic.normSq_neg]
    exact (congrArg Gaussian.Norm.Basic.normSq connectorRead.symm).trans_le connector.le
  let residual := surface.boundaryArea - (regularSamples.corrections + branchSamples.corrections) -
    ((physical - correction) + (physical - correction))
  have regionBound : Gaussian.Norm.Basic.normSq residual ≤ localError := region.le
  have estimate := Gaussian.Budget.Aggregate.normSq_sum_lt [residual, -correction, -correction] positive (by
    intro term member
    rcases Data.List.Membership.mem_cons.mp member with rfl | member
    · exact regionBound
    · rcases Data.List.Membership.mem_cons.mp member with rfl | member
      · exact connectorBound
      · rcases Data.List.Membership.mem_cons.mp member with rfl | member
        · exact connectorBound
        · exact (List.not_mem_nil member).elim)
  change Gaussian.Norm.Basic.normSq (residual + (-correction + (-correction + 0))) < error at estimate
  have equal : surface.boundaryArea - (regularSamples.corrections + branchSamples.corrections) - (physical + physical) =
      residual + (-correction + (-correction + 0)) := by
    unfold residual
    ring1
  exact (congrArg Gaussian.Norm.Basic.normSq equal).trans_lt estimate

end Purelib.Curves.Hyperelliptic.Meshes.Newton.OriginalPeriodComparison
