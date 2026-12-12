module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Word
import Purelib.Tactic.Ring

/-! # Parent endpoint telescopes for retained crop gaps -/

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

/-- Pair each outgoing value with the next incoming value, keeping both outer endpoints. -/
private theorem endpoint_telescope {size : Nat} (incoming outgoing : Fin (size + 1) → Canonical) :
    sumFin (fun i => outgoing i - incoming i) =
      sumFin (fun i : Fin size => outgoing i.castSucc - incoming i.succ) +
        (outgoing (Fin.last size) - incoming 0) := by
  have step := sumFin_successive_differences outgoing
  rw [sumFin_sub] at step
  have finish : outgoing (Fin.last size) = outgoing 0 +
      (sumFin (fun i : Fin size => outgoing i.succ) - sumFin (fun i : Fin size => outgoing i.castSucc)) := by
    rw [step]
    ring1
  rw [sumFin_succ, sumFin_sub, sumFin_sub, finish]
  ring1

/-- Telescope an ordered endpoint word through its retained gap values.

The first and last occurrences retain their original ordinals. Each internal
gap is the terminal value of its left occurrence minus the initial value of
its immediate successor.
-/
theorem endpointWord_telescope {count : Nat}
    (initial terminal : Fin count → Canonical) (gap : Fin (count - 1) → Canonical)
    (first last : Fin count) (firstZero : first.val = 0) (lastEnd : last.val + 1 = count)
    (consecutive : ∀ (i : Fin (count - 1)) (left right : Fin count),
      left.val = i.val → right.val = i.val + 1 → gap i = terminal left - initial right) :
    sumFin (fun i => terminal i - initial i) =
      sumFin gap + (terminal last - initial first) := by
  let size := count - 1
  have sizeEq : size + 1 = count := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt first.isLt))
  let incoming : Fin (size + 1) → Canonical := fun i => initial ⟨i.val, sizeEq ▸ i.isLt⟩
  let outgoing : Fin (size + 1) → Canonical := fun i => terminal ⟨i.val, sizeEq ▸ i.isLt⟩
  have rows : sumFin (fun i => terminal i - initial i) = sumFin (fun i => outgoing i - incoming i) := by
    apply sumFin_congr_size sizeEq.symm
    intro a b same
    exact congrArg₂ (fun x y : Canonical => x - y)
      (congrArg terminal (Fin.ext same)) (congrArg initial (Fin.ext same))
  have gaps : sumFin (fun i : Fin size => outgoing i.castSucc - incoming i.succ) = sumFin gap :=
    sumFin_congr (fun i =>
      (consecutive i ⟨i.val, sizeEq ▸ i.castSucc.isLt⟩ ⟨i.val + 1, sizeEq ▸ i.succ.isLt⟩ rfl rfl).symm)
  have firstSame : (⟨0, sizeEq ▸ (0 : Fin (size + 1)).isLt⟩ : Fin count) = first :=
    Fin.ext firstZero.symm
  have lastSame : (⟨size, sizeEq ▸ (Fin.last size).isLt⟩ : Fin count) = last :=
    Fin.ext (Nat.succ.inj (sizeEq.trans lastEnd.symm))
  exact rows.trans ((endpoint_telescope incoming outgoing).trans
    (congrArg₂ (fun a b : Canonical => a + b) gaps
      (congrArg₂ (fun a b : Canonical => a - b) (congrArg terminal lastSame) (congrArg initial firstSame))))

/-- The retained crop endpoint increments telescope through the actual internal gaps of one parent.

The first and last slots remain the original selected occurrences. Each gap
uses the given parent seam and the same endpoint readings as the increment.
-/
theorem parent_telescope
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
    (banked : ParentBank (kept := kept)) (index : Fin parents.length) :
    sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
      (views.entry kept budgets bank index position).values 1 -
        (views.entry kept budgets bank index position).values 0) =
    sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
      (internalGap kept budgets bank views banked index position).value) +
      ((views.entry kept budgets bank index (banked.last index).selected.position).values 1 -
        (views.entry kept budgets bank index (banked.first index).selected.position).values 0) := by
  let initial := fun position : Fin (splits.partitionAt index).intervals.length =>
    (views.entry kept budgets bank index position).values 0
  let terminal := fun position : Fin (splits.partitionAt index).intervals.length =>
    (views.entry kept budgets bank index position).values 1
  let gap := fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
    (internalGap kept budgets bank views banked index position).value
  refine endpointWord_telescope initial terminal gap (banked.first index).selected.position
    (banked.last index).selected.position (banked.first index).position_zero (banked.last index).position_last ?_
  intro i left right leftSame rightSame
  have fromSlot : leftSlot index i = left := Fin.ext leftSame.symm
  have toSlot : rightSlot index i = right := Fin.ext rightSame.symm
  exact (internalGap_value kept budgets bank views banked index i).trans
    (congrArg₂ (fun a b : Canonical => a - b) (congrArg terminal fromSlot) (congrArg initial toSlot))

/-- The complete endpoint increment sum retains every internal gap and each parent boundary difference. -/
theorem parents_telescope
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
    (banked : ParentBank (kept := kept)) :
    sumFin (fun index : Fin parents.length =>
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        (views.entry kept budgets bank index position).values 1 -
          (views.entry kept budgets bank index position).values 0)) =
    sumFin (fun index : Fin parents.length =>
      sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
        (internalGap kept budgets bank views banked index position).value)) +
      sumFin (fun index : Fin parents.length =>
        (views.entry kept budgets bank index (banked.last index).selected.position).values 1 -
          (views.entry kept budgets bank index (banked.first index).selected.position).values 0) := by
  calc
    _ = sumFin (fun index : Fin parents.length =>
        sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
          (internalGap kept budgets bank views banked index position).value) +
        ((views.entry kept budgets bank index (banked.last index).selected.position).values 1 -
          (views.entry kept budgets bank index (banked.first index).selected.position).values 0)) :=
      sumFin_congr (parent_telescope kept budgets bank views banked)
    _ = _ := sumFin_add _ _

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
