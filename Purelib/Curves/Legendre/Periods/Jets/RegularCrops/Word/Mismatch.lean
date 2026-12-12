module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Physical
import Purelib.Tactic.Ring

/-! # Readback of retained closed crop gaps -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add)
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
variable (banked : ParentBank (kept := kept))
variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
variable (roots : RootChain (parent :: remaining) root root)
variable (joined : ParentBank.ClosedJoins (banked := banked) (geometry := geometry) (roots := roots))

/-- The ordered sum of the actual paired physical endpoint mismatches. -/
@[expose] def primitiveMismatch : Canonical := sumFin (fun index : Fin (parent :: remaining).length =>
  sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
    (bank.entry kept budgets tolerance positive index position).jumps.source +
      (bank.entry kept budgets tolerance positive index position).jumps.target))

/-- Physical increments equal common increments plus their paired endpoint mismatches.

The original source and target mismatches stay paired at each actual crop;
no primitive anchor, offset or stationary occurrence is discarded.
-/
theorem physicalIncrements_mismatch :
    bank.physicalIncrements kept budgets tolerance positive =
      (sumFin (fun index : Fin (parent :: remaining).length =>
        sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
          bank.commonIncrement kept budgets tolerance positive index position))) +
        primitiveMismatch kept budgets bank := by
  have rearrange (a b c : Canonical) : (a + b) + c = b + (a + c) := by ring1
  have row (index : Fin (parent :: remaining).length) :
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        (bank.entry kept budgets tolerance positive index position).jumps.source +
          bank.commonIncrement kept budgets tolerance positive index position +
          (bank.entry kept budgets tolerance positive index position).jumps.target) =
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        bank.commonIncrement kept budgets tolerance positive index position) +
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        (bank.entry kept budgets tolerance positive index position).jumps.source +
          (bank.entry kept budgets tolerance positive index position).jumps.target) := by
    exact (sumFin_congr (fun position => rearrange _ _ _)).trans (sumFin_add _ _)
  exact (bank.physicalIncrements_eq kept budgets tolerance positive).trans
    ((sumFin_congr row).trans (sumFin_add _ _))

/-- The nonempty physical fold is the stored gap total plus its actual endpoint mismatches.

The gap cache uses the factory-built endpoint bank, with its internal,
adjacent and literal closing joins and all original endpoint owners.
-/
theorem ClosedGaps.physicalIncrements_nonempty
    (gaps : ClosedGaps kept budgets bank (endpoints kept budgets bank) banked geometry roots joined) :
    bank.physicalIncrements kept budgets tolerance positive =
      gaps.total + primitiveMismatch kept budgets bank :=
  (physicalIncrements_mismatch kept budgets bank).trans
    (congrArg (fun value : Canonical => value + primitiveMismatch kept budgets bank)
      (gaps.commonIncrements_nonempty kept budgets bank banked geometry roots joined))

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
