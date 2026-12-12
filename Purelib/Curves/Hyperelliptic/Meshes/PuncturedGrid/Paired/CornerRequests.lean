module
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Approximation.Budget.PreparedPrimitiveBatchBudget
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBudgets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.SynchronizedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PeriodSegmentBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootSafePeriodPrograms
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveChargeBounds
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveRequestBatches
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CornerRequests
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BranchArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Tactic.Ring

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

public section

/-!
# Shared face-corner requests for corrected ordered periods

Both sides consume the retained segment banks of the corrected row, including
the preceding A prefix in B. Scalar budgets are selected before the common
face primitive bank. The final bounds concern the actual period programs on
their entire certified tails; no equality to the former raw tours is used.
-/

section

open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveChargeBounds

open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveRequestBatches

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons

variable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : OrderedBranchPairs.Ordered.Paired ordered}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms.Prepared

/-- Internal side selection shares one proof between the two retained walks. -/
@[expose] def cornerWalk
  (prepared : Prepared paired) (index : Fin genus) (bSide :
  Bool) :=
  if bSide then prepared.bWalk index else prepared.aWalk index

/-- Read the actual retained A or corrected B segment bank selected by the supplied side. -/
@[expose] def cornerSegments
  (prepared : Prepared paired) (index : Fin genus) (bSide :
  Bool) :
    PeriodSegmentBanks.SegmentBank (prepared.cornerWalk index bSide) :=
  match bSide with
  | false => (prepared.row index).faces.a.segments
  | true => (prepared.row index).faces.bSegments

/-- Read the retained boundary geometry for the selected original period word. -/
@[expose] def cornerGeometry
  (prepared : Prepared paired) (index : Fin genus) (bSide :
  Bool) :
    Standard.TourFaces.FramedPuncturedGrid.OwnerWalkFaces lifted.mesh
      (prepared.cornerWalk index bSide).closed.walk
      (lifted.vertices.owner lifted.frames
        (BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.anchor lifted sheet))
        :=
  match bSide with
  | false => (prepared.row index).faces.a.geometry
  | true => (prepared.row index).faces.b

/-- Read the exact segment assignment for the selected original period word and its retained prefix. -/
@[expose] def cornerAssigned
  (prepared : Prepared paired) (index : Fin genus) (bSide :
  Bool) :=
  (prepared.cornerGeometry index bSide).assign (prepared.cornerSegments index bSide).pieces

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms.Prepared

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons in
/-- Cache the actual parent comparisons and movement mass once. -/
structure CornerBank (prepared : PeriodPrograms.Prepared paired) (domains :
  Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars)
    (differential index : Fin genus) (bSide : Bool) where
  /-- The actual comparisons of the original retained segment parents. -/ compared :
    PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons
    (Periods.PeriodMatrix.standardDifferential differential) 0 (prepared.cornerAssigned index bSide)
  /-- The comparison parents share the retained domain of the selected period program. -/ shared :
    UsesDomains domains
    (Periods.PeriodMatrix.standardDifferential differential) 0
    (prepared.cornerAssigned index bSide) compared
  /-- The cached original parent list. -/ parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve
    (Periods.PeriodMatrix.standardDifferential differential))
  /-- The cached parents equal the exact retained comparison projection. -/ parents_eq : parents =
    PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons.parents
    (Periods.PeriodMatrix.standardDifferential differential) 0
    (prepared.cornerAssigned index bSide) compared
  /-- The cached movement mass of the original parent list. -/ mass : Coordinate
  /-- The movement mass equals the original comparison-bank reading. -/ mass_eq : mass =
    Integration.PreparedRefinementMovement.movementMass parents

constructive_injectivity CornerBank

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests

section

variable {prepared : Paired.PeriodPrograms.Prepared paired} {domains :
  Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {differential index : Fin genus} {bSide : Bool}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons in
/-- Cache the original segment-parent comparisons, shared domain identity and exact movement mass. -/
@[expose] def build (prepared : PeriodPrograms.Prepared paired) (domains :
  Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars)
    (differential index : Fin genus) (bSide : Bool) :
      CornerBank prepared domains differential index bSide :=
  let segments := prepared.cornerSegments index bSide
  let geometry := prepared.cornerGeometry index bSide
  let caches := segments.parentCaches (Periods.PeriodMatrix.standardDifferential differential)
  let compared := geometry.comparisons segments.pieces domains _ 0 caches
  let parents := PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons.parents _
    0 (prepared.cornerAssigned index bSide) compared
  ⟨compared, geometry.comparisons_shared segments.pieces domains _ 0 caches,
    parents, rfl, Integration.PreparedRefinementMovement.movementMass parents, rfl⟩

/-- The cached parents are exactly the original period program's transported initial parents. -/
theorem original_parents (comparison : CornerBank prepared
  domains differential index bSide) :
    comparison.parents = (prepared.cornerWalk index bSide).initial.state.parents.map
      (Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential differential)) :=
  comparison.parents_eq.trans
    ((PrimitiveBanks.LiftedMesh.AssignedSegments.Comparisons.parents_eq _ _ _
    _).trans
    ((prepared.cornerSegments index bSide).parents_eq _))

/-- The cached parent count agrees with the original selected period program. -/
theorem parentCount_eq (comparison : CornerBank prepared
  domains differential index bSide) :
    (prepared.cornerSegments index bSide).parentCount = comparison.parents.length := by
  rw [comparison.original_parents, List.Map.length_map]
  exact (prepared.cornerSegments index bSide).parentCount_eq_initial

/-- Scalar payment for the original corner bank.

Retain the count-and-mass allocation, each original parent budget and their exact common minimum stage. -/
structure ScalarRequest (comparison : CornerBank prepared
  domains differential index bSide) (target : Coordinate) where
  /-- The original error allocation for the actual counts and movement mass. -/ allocation :
    Budget.PreparedPrimitiveBatchBudget.BatchAllocation target (prepared.cornerSegments index bSide).parentCount
    (prepared.cornerSegments index bSide).count comparison.mass
  /-- The scalar budgets attached to the exact original parent comparisons. -/ budgets :
    PrimitiveBudgets.Budgets (Periods.PeriodMatrix.standardDifferential
    differential) 0 allocation.pieceTarget
    (prepared.cornerAssigned index bSide) comparison.compared
  /-- The cached minimum stage sufficient for every original budget. -/ minimum : Nat
  /-- The cached minimum equals the exact maximum of the original budget stages. -/ minimum_eq : minimum =
    PrimitiveBudgets.Budgets.maximum (Periods.PeriodMatrix.standardDifferential
    differential) 0
    (prepared.cornerAssigned index bSide) comparison.compared budgets

constructive_injectivity ScalarRequest

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank

section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest

/-- Allocate the positive target over the actual parent count, segment count and movement mass, then prepare each
original budget. -/
@[expose] def build (comparison : CornerBank prepared domains
  differential index bSide) (target : Coordinate)
    (positive : 0 < target) : ScalarRequest
      comparison target :=
  let allocation := Budget.PreparedPrimitiveBatchBudget.BatchAllocation.build target positive (prepared.cornerSegments
    index bSide).parentCount
    (prepared.cornerSegments index bSide).count comparison.mass
    (comparison.mass_eq ▸ Integration.PreparedRefinementMovement.movementMass_nonnegative comparison.parents)
  let budgets := PrimitiveBudgets.Budgets.build _ 0 allocation.pieceTarget
    allocation.pieceTarget_positive
    (prepared.cornerAssigned index bSide) comparison.compared
  ⟨allocation, budgets, PrimitiveBudgets.Budgets.maximum _ 0
    (prepared.cornerAssigned index bSide) comparison.compared budgets, rfl⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest

variable {comparison : Paired.CornerRequests.CornerBank prepared
  domains differential index bSide} {target : Coordinate}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest

/-- Advance the supplied original numerical bank beyond all retained scalar-budget stages. -/
@[expose] def synchronize (scalar : ScalarRequest
  comparison target) {numericalIndex : Nat}
    (later : scalar.minimum ≤ numericalIndex)
    (numerics : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential differential) numericalIndex domains) :=
  SynchronizedPrimitives.AssignedSegments.Comparisons.Synchronized.ofShared _ 0
    (prepared.cornerAssigned index bSide) comparison.compared comparison.shared scalar.budgets
    (PrimitiveBudgets.Budgets.indicesBelow_of_maximum_le _ _ numericalIndex
      (prepared.cornerAssigned index bSide)
      comparison.compared scalar.budgets (scalar.minimum_eq ▸ later)) numerics

/-- The request retains its actual primitive batch and the original program's
tail. Its corner value is tied to the supplied shared bank, not recomputed. -/
structure Requested (scalar : ScalarRequest
  comparison target) {numericalIndex : Nat}
    (numerics : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential differential) numericalIndex domains)
    (minimumStage : Nat) where
  /-- The actual original parent comparison readings obtained from the shared bank. -/ parts : List
    (RequestPart curve (Periods.PeriodMatrix.standardDifferential differential)
    genus
    scalar.allocation.localTarget scalar.allocation.coefficientTarget scalar.allocation.errorBound)
  /-- The controlled-sum request on the original period program's exact initial parents. -/ request :
    Readings.PreparedControlledPrimitiveRequests.ControlledSumRequest ((prepared.cornerWalk index
    bSide).initial.state.parents.map
    (Integration.PreparedEdgeRecasting.recastCenteredEdge (Periods.PeriodMatrix.standardDifferential differential)))
      genus scalar.allocation.periodTarget
  /-- The controlled request's primitive sum equals the retained original comparison sum. -/ primitiveSum_eq :
    request.primitiveSum = RequestBatch.primitiveSum parts
  /-- The cached corner reading of the selected original period word. -/ value : Gaussian.Basic.Canonical
  /-- The cached value equals the actual corner reading from the retained numerical bank. -/ value_eq : value =
    Gaussian.Norm.Sum.Basic.gaussianSum
    (CornerRequests.AssignedSegments.cornerIncrements numerics
    (prepared.cornerAssigned index bSide))
  /-- The original local corner-minus-primitive error is within its allocated quarter target. -/ localError :
    Gaussian.Norm.Basic.normSq (value - request.primitiveSum) < scalar.allocation.periodTarget
  /-- The certified tail of the original period program for this exact controlled request. -/ tail :
    Periods.PreparedPeriodPrimitiveRequests.PeriodTail (prepared.cornerWalk index bSide).initial
    (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
    (Periods.PeriodMatrix.standardDifferential differential) request minimumStage

constructive_injectivity Requested

/-- Acquire the original parent sums from the shared numerical bank and retain the matching period tail and corner
reading. -/
@[expose] def requestWith (scalar : ScalarRequest
  comparison target) {numericalIndex : Nat}
    (later : scalar.minimum ≤ numericalIndex)
    (numerics : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential differential) numericalIndex domains)
    (minimumStage : Nat) : scalar.Requested numerics minimumStage := by
  let locals := scalar.synchronize later numerics
  let allocation := scalar.allocation
  let parts := CornerRequests.parts _
    0 numerics allocation.piece_local_le allocation.piece_coefficient_le allocation.piece_error_le
    (prepared.cornerAssigned index bSide) comparison.compared comparison.shared locals.requested locals.usesPrimitives
  have parentsEq : RequestBatch.parents parts = comparison.parents :=
    (CornerRequests.parts_parents _ _
      _ _ _ _ _ _ _ _ _).trans comparison.parents_eq.symm
  have lengthEq : parts.length = (prepared.cornerSegments index bSide).count :=
    (CornerRequests.parts_length _ _
      _ _ _ _ _ _ _ _ _).trans (prepared.cornerSegments index bSide).count_eq.symm
  have localEq : allocation.localTarget = Rational.Budget.Aggregate.perTerm allocation.periodTarget
    (RequestBatch.parents parts).length := by
    rw [parentsEq, ← comparison.parentCount_eq]
    exact allocation.localTarget_eq
  let assembled := RequestBatch.assemble parts allocation.periodTarget
    allocation.periodTarget_positive localEq
    comparison.mass (comparison.mass_eq.trans (congrArg Integration.PreparedRefinementMovement.movementMass
      parentsEq.symm))
    allocation.coefficientTarget_eq allocation.coefficientTarget_positive
  let combined := ControlledSumRequest.castParents assembled (parentsEq.trans
    comparison.original_parents)
  have primitiveEq : combined.primitiveSum = RequestBatch.primitiveSum parts :=
    ControlledSumRequest.castParents_primitiveSum assembled _
  let value := Gaussian.Norm.Sum.Basic.gaussianSum (RequestBatch.values
    parts)
  have valueEq : value = Gaussian.Norm.Sum.Basic.gaussianSum
    (CornerRequests.AssignedSegments.cornerIncrements numerics
    (prepared.cornerAssigned index bSide)) :=
    congrArg Gaussian.Norm.Sum.Basic.gaussianSum
      (CornerRequests.parts_values _
      _ _ _ _ _ _ _ _ _ _)
  have localError : Gaussian.Norm.Basic.normSq (value - combined.primitiveSum) < allocation.periodTarget := by
    rw [primitiveEq]
    have bounded := RequestBatch.error_le parts
    rw [lengthEq] at bounded
    exact bounded.trans_lt allocation.error_lt
  exact ⟨parts, combined, primitiveEq, value, valueEq, localError,
    Periods.PreparedPeriodPrimitiveRequests.PeriodTail.acquire (prepared.cornerWalk index bSide).initial
      (Integration.PreparedRefinementProgramCore.standardDifferentials genus)
      (Periods.PeriodMatrix.standardDifferential differential) combined minimumStage⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest.Requested

/-- Every sufficiently late original period reading is within the target of the retained corner value. -/
theorem accurate {scalar : ScalarRequest
  comparison target} {numericalIndex minimumStage : Nat}
    {numerics : Face.PrimitiveData.FacePrimitiveBank
      (Periods.PeriodMatrix.standardDifferential differential) numericalIndex domains}
    (result : scalar.Requested numerics minimumStage) (stage : Nat) (later : result.tail.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (result.value - (((prepared.cornerWalk index bSide).program
      differential).integral.model stage).integralSample) < target := by
  have period : Gaussian.Norm.Basic.normSq (result.request.primitiveSum -
      (((prepared.cornerWalk index bSide).program differential).integral.model stage).integralSample) <
        scalar.allocation.periodTarget := by
    rw [Periods.PreparedGridPeriodPrograms.PeriodWalk.program_model,
      Periods.PreparedGridPeriodPrograms.PeriodWalk.state,
      Periods.PreparedRootSafePeriodPrograms.RootClosedState.sample_eq_flat (prepared.cornerWalk index bSide).initial
        (Integration.PreparedRefinementProgramCore.standardDifferentials genus)]
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    exact result.tail.accurate (Integration.PreparedRefinementProgramCore.standardDifferential_mem_standardDifferentials
      differential) stage later
  have split : result.value - (((prepared.cornerWalk index bSide).program differential).integral.model
    stage).integralSample =
      (result.value - result.request.primitiveSum) + (result.request.primitiveSum -
        (((prepared.cornerWalk index bSide).program differential).integral.model stage).integralSample) := by ring1
  rw [split]
  have paid := Fraction.Order.Arithmetic.add_lt_add_direct
    (Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by
        decide : (0 : Coordinate) < 2) result.localError)
    (Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by
        decide : (0 : Coordinate) < 2) period)
  have total : 2 * scalar.allocation.periodTarget + 2 * scalar.allocation.periodTarget = target := by
    rw [scalar.allocation.periodTarget_eq]
    rw [show 2 * (target / 4) + 2 * (target / 4) = (target / 4) * 4 by ring1]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans_lt
    ((show 2 * (Gaussian.Norm.Basic.normSq (result.value - result.request.primitiveSum) +
      Gaussian.Norm.Basic.normSq (result.request.primitiveSum -
      (((prepared.cornerWalk index bSide).program differential).integral.model stage).integralSample)) =
      2 * Gaussian.Norm.Basic.normSq (result.value - result.request.primitiveSum) + 2 *
        Gaussian.Norm.Basic.normSq (result.request.primitiveSum -
      (((prepared.cornerWalk index bSide).program differential).integral.model stage).integralSample) by ring1) ▸
        paid.trans_eq total)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.CornerRequests.CornerBank.ScalarRequest.Requested

end
end
end
