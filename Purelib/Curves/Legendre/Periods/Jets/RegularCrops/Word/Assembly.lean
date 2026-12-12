module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Closed
import Purelib.Tactic.Ring
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Parent

/-! # Complete endpoint telescopes for retained crop gaps -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_add sumFin_sub sumFin_congr sumFin_successive_differences sumFin_congr_size)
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

open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

namespace FaceBank

/-- Reassociate three primitive gap sums. -/
private theorem gap_sum_assoc (internal adjacent closing : Canonical) :
    internal + (adjacent + closing) = (internal + adjacent) + closing := by
  ring1

/-- The ordered nonempty crop increments equal the internal, adjacent and closing primitive gaps.

Every term uses its original endpoint views and actual same-parent, adjacent or
closing join. Singleton and stationary occurrences retain their separate roles.
-/
theorem increments_nonempty
    {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
    {count floor : Nat} {sheet : Fin 2}
    {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
    {targets : CellEndpoints.Targets original stage}
    {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
    {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
    {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
    {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
    {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
    {located : LocatedPrimitiveSplits axes splits}
    {classified : LocatedPrimitiveSplits.Classifications faces located}
    {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
    {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
    {occurrences : DependentProduct parents (fun index =>
      ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
        (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
    {domains : FaceDomainBank frames faces.regulars}
    (kept : RegularCrops located classified regular requests occurrences domains)
    {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
    (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
    (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
    (banked : ParentBank (kept := kept))
    {root : Named} {point : LiftedPoint 2}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root)
    (adjacent : ParentBank.AdjacentBank (banked := banked) (geometry := geometry) (roots := roots))
    (firstIndex lastIndex : Fin parents.length)
    (atFirst : firstIndex.val = 0) (atLast : lastIndex.val + 1 = parents.length)
    (closing : ParentBank.Closing (kept := kept) (banked := banked) (firstIndex := firstIndex)
      (lastIndex := lastIndex) (atFirst := atFirst) (atLast := atLast)
      (geometry := geometry) (roots := roots)) :
    sumFin (fun index : Fin parents.length =>
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        (views.entry kept budgets bank index position).values 1 -
          (views.entry kept budgets bank index position).values 0)) =
    (sumFin (fun index : Fin parents.length =>
      sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
        (internalGap kept budgets bank views banked index position).value)) +
      sumFin (fun position : Fin (parents.length - 1) =>
        (adjacentGap kept budgets bank views banked position geometry roots (adjacent.val.get position)).value)) +
      (closingGap kept budgets bank views banked firstIndex lastIndex atFirst atLast geometry roots closing).value := by
  let internal := sumFin (fun index : Fin parents.length =>
    sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
      (internalGap kept budgets bank views banked index position).value))
  let between := sumFin (fun position : Fin (parents.length - 1) =>
    (adjacentGap kept budgets bank views banked position geometry roots (adjacent.val.get position)).value)
  let final :=
    (closingGap kept budgets bank views banked firstIndex lastIndex atFirst atLast geometry roots closing).value
  exact (parents_telescope kept budgets bank views banked).trans
    ((congrArg (fun value : Canonical => internal + value)
      (boundary_nonempty kept budgets bank views banked geometry roots adjacent
        firstIndex lastIndex atFirst atLast closing)).trans (gap_sum_assoc internal between final))

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
