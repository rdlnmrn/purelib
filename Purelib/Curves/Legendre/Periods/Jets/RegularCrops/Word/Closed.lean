module

import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Parent
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.AdjacentGaps
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.ClosingGaps

/-! # Closed endpoint telescopes for retained crop gaps -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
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

/-- The nonempty parent boundary telescopes through the actual adjacent and closing gaps.

Both endpoint roles remain distinct for a singleton, and the given adjacent and
closing joins retain their original geometry, root and reading owners.
-/
theorem boundary_nonempty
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
      (views.entry kept budgets bank index (banked.last index).selected.position).values 1 -
        (views.entry kept budgets bank index (banked.first index).selected.position).values 0) =
    sumFin (fun position : Fin (parents.length - 1) =>
      (adjacentGap kept budgets bank views banked position geometry roots (adjacent.val.get position)).value) +
      (closingGap kept budgets bank views banked firstIndex lastIndex atFirst atLast geometry roots closing).value := by
  let initial := fun index : Fin parents.length =>
    (views.entry kept budgets bank index (banked.first index).selected.position).values 0
  let terminal := fun index : Fin parents.length =>
    (views.entry kept budgets bank index (banked.last index).selected.position).values 1
  let gap := fun position : Fin (parents.length - 1) =>
    (adjacentGap kept budgets bank views banked position geometry roots (adjacent.val.get position)).value
  have consecutive (i : Fin (parents.length - 1)) (left right : Fin parents.length)
      (leftSame : left.val = i.val) (rightSame : right.val = i.val + 1) :
      gap i = terminal left - initial right := by
    have fromIndex : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩ : Fin parents.length) = left :=
      Fin.ext leftSame.symm
    have toIndex : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin parents.length) = right :=
      Fin.ext rightSame.symm
    exact (adjacent_indexed_value kept budgets bank views banked i geometry roots (adjacent.val.get i)).trans
      (congrArg₂ (fun a b : Canonical => a - b) (congrArg terminal fromIndex) (congrArg initial toIndex))
  exact (endpointWord_telescope initial terminal gap firstIndex lastIndex atFirst atLast consecutive).trans
    (congrArg (sumFin gap + ·)
      (closing_indexed_value kept budgets bank views banked firstIndex lastIndex atFirst atLast
        geometry roots closing).symm)

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
