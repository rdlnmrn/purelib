module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Payment
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Requested primitive mismatch payment -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add)
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledParents)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives.SharedPrimitiveValues (atPoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {remaining : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes (parent :: remaining)}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target (parent :: remaining)}
variable {occurrences : DependentProduct (parent :: remaining) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) ((parent :: remaining)[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

open ParentOccurrence.CroppedLeaf (EndpointReadings)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive)
/-- A nested occurrence allocation pays a count-weighted sum of scalar bounds. -/
private theorem nestedAllocation_lt {m : Nat} (n : Fin m → Nat)
    (bounds : (i : Fin m) → Fin (n i) → Rational) {requested : Rational}
    (positive : 0 < requested)
    (paid : ∀ i j, bounds i j ≤ Aggregate.perTerm (Aggregate.perTerm requested m) (n i)) :
    (m : Rational) * sumFin (fun i : Fin m => (n i : Rational) * sumFin (bounds i)) < requested := by
  let outer := Aggregate.perTerm requested m
  have outerPositive : 0 < outer := Aggregate.perTerm_positive positive m
  have rows : ∀ i : Fin m, (n i : Rational) * sumFin (bounds i) ≤ outer := by
    intro i
    have sumBound := Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
      (left := bounds i) (right := fun _ : Fin (n i) => Aggregate.perTerm outer (n i)) (paid i)
    rw [Algebra.FiniteSum.Fin.Rational.sum_constant] at sumBound
    have nonnegative : (0 : Rational) ≤ (n i : Rational) :=
      Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound nonnegative).trans
      (Aggregate.count_mul_perTerm_lt outerPositive (n i)).le
  have sumBound := Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (left := fun i : Fin m => (n i : Rational) * sumFin (bounds i))
    (right := fun _ : Fin m => outer) rows
  rw [Algebra.FiniteSum.Fin.Rational.sum_constant] at sumBound
  have nonnegative : (0 : Rational) ≤ (m : Rational) :=
    Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound nonnegative).trans_lt
    (Aggregate.count_mul_perTerm_lt positive m)

/-- Controlled original requests pay the complete paired primitive mismatch.

The face budget is selected before observations. The actual physical split
bounds pay each ordered occurrence, independently of connector counts.
-/
theorem primitiveMismatch_controlled_lt (requested : Rational) (requestedPositive : 0 < requested)
    {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents (parent :: remaining) localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests) :
    Norm.Basic.normSq (primitiveMismatch kept scalarBank faceBank) < requested := by
  let tolerance := valueZeroFaceTolerance (splits := splits) requested
  have tolerancePositive : 0 < tolerance := valueZeroFaceTolerance_positive requestedPositive
  have paid (index : Fin (parent :: remaining).length)
      (position : Fin (splits.partitionAt index).intervals.length) :
      (faceBank.entry kept scalarBank tolerance tolerancePositive index position).jumps.bound ≤
        Aggregate.perTerm (Aggregate.perTerm requested (parent :: remaining).length)
          (splits.partitionAt index).intervals.length := by
    have physical := physicalBound_controlled_lt kept tolerance tolerancePositive scalarBank faceBank
      controlled sameRequests index position
    have lower : tolerance / 16 ≤ tolerance := Field.divide_le_self tolerancePositive.le (by decide +kernel)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide +kernel : (1 : Rational) ≤ 32) tolerancePositive.le
    have increased : tolerance ≤ 32 * tolerance :=
      (Data.Rat.Fraction.Field.one_mul tolerance).symm.trans_le scaled
    exact physical.le.trans (lower.trans (increased.trans
      ((Data.Rat.Fraction.Field.mul_comm 32 tolerance).le.trans (valueZeroFaceTolerance_mul_le requested index))))
  have bound := nestedAllocation_lt
    (fun index : Fin (parent :: remaining).length => (splits.partitionAt index).intervals.length)
    (fun index position => (faceBank.entry kept scalarBank tolerance tolerancePositive index position).jumps.bound)
    requestedPositive paid
  exact (primitiveMismatch_error_le kept scalarBank faceBank).trans_lt bound

attribute [local irreducible] commonIncrement in
/-- Controlled crops pay the difference between their physical and face integrals.

Each actual crop contributes its physical residual and the separately
prepared numerical connector tolerance. The two occurrence counts come
from the original parent and crop word.
-/
theorem physicalIncrements_faceIntegral_controlled_lt (requested : Rational)
    (requestedPositive : 0 < requested) {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents (parent :: remaining) localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests) :
    Norm.Basic.normSq (faceBank.physicalIncrements kept scalarBank
      (valueZeroFaceTolerance (splits := splits) requested) (valueZeroFaceTolerance_positive requestedPositive) -
      faceIntegral kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
        (valueZeroFaceTolerance_positive requestedPositive) faceBank) < requested := by
  let tolerance := valueZeroFaceTolerance (splits := splits) requested
  have tolerancePositive : 0 < tolerance := valueZeroFaceTolerance_positive requestedPositive
  let bounds := fun (index : Fin (parent :: remaining).length)
      (position : Fin (splits.partitionAt index).intervals.length) =>
    2 * ((faceBank.entry kept scalarBank tolerance tolerancePositive index position).jumps.bound + tolerance)
  have paid (index : Fin (parent :: remaining).length)
      (position : Fin (splits.partitionAt index).intervals.length) :
      bounds index position ≤ Aggregate.perTerm (Aggregate.perTerm requested (parent :: remaining).length)
        (splits.partitionAt index).intervals.length := by
    have physical := physicalBound_controlled_lt kept tolerance tolerancePositive scalarBank faceBank
      controlled sameRequests index position
    have physicalLe : (faceBank.entry kept scalarBank tolerance tolerancePositive index position).jumps.bound ≤
        tolerance := physical.le.trans (Field.divide_le_self tolerancePositive.le (by decide +kernel))
    have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct physicalLe (Data.Rat.Fraction.Order.Basic.le_refl tolerance))
      (by decide +kernel : (0 : Rational) ≤ 2)
    have four : 2 * (tolerance + tolerance) = 4 * tolerance := by ring1
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide +kernel : (4 : Rational) ≤ 32) tolerancePositive.le
    exact doubled.trans (four.le.trans (scaled.trans
      ((Data.Rat.Fraction.Field.mul_comm 32 tolerance).le.trans (valueZeroFaceTolerance_mul_le requested index))))
  have sumBound : Norm.Basic.normSq (faceBank.physicalIncrements kept scalarBank tolerance tolerancePositive -
      faceIntegral kept scalarBank tolerance tolerancePositive faceBank) ≤
      ((parent :: remaining).length : Rational) * sumFin (fun index : Fin (parent :: remaining).length =>
        ((splits.partitionAt index).intervals.length : Rational) * sumFin (bounds index)) := by
    apply Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
    intro index
    apply Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
    intro position
    exact (faceBank.entry kept scalarBank tolerance tolerancePositive index position).jumps.replacement_le
  exact sumBound.trans_lt (nestedAllocation_lt
    (fun index : Fin (parent :: remaining).length => (splits.partitionAt index).intervals.length)
    bounds requestedPositive paid)

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
