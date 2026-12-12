module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.AdjacentGaps
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.ClosingGaps

/-! # Ordered primitive gaps on retained closed crop words -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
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

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
variable {occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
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
variable (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
variable (banked : ParentBank (kept := kept))
variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain parents (start := point) (finish := point))
variable (roots : RootChain parents root root)
variable (joined : ParentBank.ClosedJoins (banked := banked) (geometry := geometry) (roots := roots))

/-- Cache an internal seam gap with its signed endpoint identity.

The stored value is the original gap attempt. The proof compares its scalar
reading with the two endpoint slots on the same retained bank.
-/
def internalScalarGap (index : Fin parents.length)
    (position : Fin ((splits.partitionAt index).intervals.length - 1)) :=
  let gap := internalGap kept budgets bank views banked index position
  (⟨gap, internalGap_value kept budgets bank views banked index position⟩ :
    {value : (fun {α : Type} (_ : α) => α) gap //
      value.value = (views.entry kept budgets bank index (leftSlot index position)).values 1 -
        (views.entry kept budgets bank index (rightSlot index position)).values 0})

/-- Materialize the original internal gaps and their scalar identities in occurrence order. -/
def internalScalarGaps :=
  DependentProduct.ofFn parents (fun index =>
    DependentVector.ofFn (fun position => internalScalarGap kept budgets bank views banked index position))

/-- Cache an adjacent gap with its signed original endpoint values. -/
def adjacentScalarGap (position : Fin (parents.length - 1)) :=
  let gap := adjacentGap kept budgets bank views banked position geometry roots (joined.adjacent.val.get position)
  (⟨gap, adjacentGap_value kept budgets bank views banked position geometry roots (joined.adjacent.val.get position)⟩ :
    {value : (fun {α : Type} (_ : α) => α) gap //
      value.value = (selectedReadings kept budgets bank views _
        (banked.last ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩).selected).2.values 1 -
      (selectedReadings kept budgets bank views _
        (banked.first ⟨position.val + 1, Nat.add_lt_of_lt_sub position.isLt⟩).selected).2.values 0})

/-- Cache the primitive gaps on the original ordered adjacent-parent joins. -/
def adjacentGaps :=
  DependentVector.ofFn (fun position =>
    adjacentScalarGap kept budgets bank views banked geometry roots joined position)

/-- Cache the actual final-to-first gap with both of its endpoint values. -/
def closingScalarGap (firstIndex lastIndex : Fin parents.length)
    (atFirst : firstIndex.val = 0) (atLast : lastIndex.val + 1 = parents.length)
    (step : ParentBank.Closing (kept := kept) (banked := banked) (firstIndex := firstIndex)
      (lastIndex := lastIndex) (atFirst := atFirst) (atLast := atLast)
      (geometry := geometry) (roots := roots)) :=
  let gap := closingGap kept budgets bank views banked firstIndex lastIndex atFirst atLast geometry roots step
  (⟨gap, closingGap_value kept budgets bank views banked firstIndex lastIndex atFirst atLast geometry roots step⟩ :
    {value : (fun {α : Type} (_ : α) => α) gap //
      value.value = (selectedReadings kept budgets bank views lastIndex (banked.last lastIndex).selected).2.values 1 -
        (selectedReadings kept budgets bank views firstIndex (banked.first firstIndex).selected).2.values 0})

/-- The literal closing primitive gap or the original empty-root comparison. -/
@[expose] def ClosingGap : Type 1 := by
  cases parents with
  | nil => exact ULift {value : NamedEquivalent root root // value = RootChain.emptyEquivalent roots}
  | cons parent remaining =>
    exact (fun {α : Type} (_ : α) => ULift α)
      (closingScalarGap kept budgets bank views banked geometry roots ⟨0, Nat.zero_lt_succ _⟩
        ⟨remaining.length, Nat.lt_succ_self _⟩ rfl rfl joined.closing)

/-- Cache the actual closing gap, or retain the given empty-root comparison. -/
def closing : ClosingGap kept budgets bank views banked geometry roots joined := by
  cases parents with
  | nil => exact ⟨joined.closing⟩
  | cons parent remaining =>
    exact ⟨closingScalarGap kept budgets bank views banked geometry roots ⟨0, Nat.zero_lt_succ _⟩
      ⟨remaining.length, Nat.lt_succ_self _⟩ rfl rfl joined.closing⟩

/-- All internal, adjacent and literal closing gaps on one retained closed word. -/
@[expose] def ClosedGaps : Type 1 :=
  (fun {α β : Type 1} (_ : α) (_ : β) => α × β × ClosingGap kept budgets bank views banked geometry roots joined)
    (internalScalarGaps kept budgets bank views banked)
    (adjacentGaps kept budgets bank views banked geometry roots joined)

/-- Materialize the original gap attempts and readings once in their retained occurrence banks. -/
def closedGaps : ClosedGaps kept budgets bank views banked geometry roots joined :=
  ⟨internalScalarGaps kept budgets bank views banked,
    adjacentGaps kept budgets bank views banked geometry roots joined,
    closing kept budgets bank views banked geometry roots joined⟩

namespace ClosingGap

variable {kept budgets bank views banked geometry roots joined}
variable (gap : ClosingGap kept budgets bank views banked geometry roots joined)

/-- Read the literal closing gap, with zero for the original empty word. -/
@[expose] def value : Canonical := by
  cases parents with
  | nil => exact 0
  | cons parent remaining => exact gap.down.val.value

end ClosingGap

namespace ClosedGaps

variable {kept budgets bank views banked geometry roots joined}
variable (gaps : ClosedGaps kept budgets bank views banked geometry roots joined)

/-- Sum all original same-parent gap values by parent and interval occurrence. -/
@[expose] def internalTotal : Canonical := sumFin (fun index : Fin parents.length =>
  sumFin (fun position : Fin ((splits.partitionAt index).intervals.length - 1) =>
    ((DependentProduct.get parents gaps.1 index).get position).val.value))

/-- Sum the retained adjacent-parent gap values in their original order. -/
@[expose] def adjacentTotal : Canonical := sumFin (fun position : Fin (parents.length - 1) =>
  (gaps.2.1.get position).val.value)

/-- Add the internal, adjacent and literal closing contributions of the retained word. -/
@[expose] def total : Canonical := (gaps.internalTotal + gaps.adjacentTotal) + gaps.2.2.value

end ClosedGaps

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
