module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Contacts
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions.Position
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Tactic.QuotientFreeOmega

/-! # Ordered internal joins of the actual retained physical parent fragments

Each transition reads its two existing crops by literal interval position.
The partition's own consecutive law derives the seam. One signed join and
one native anchor bridge are retained at every transition, including equal
physical coordinates; no endpoint, query or source observation is replayed.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements (AllParentsProper)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable (located : LocatedPrimitiveSplits axes splits)
variable (classified : LocatedPrimitiveSplits.Classifications faces located)
variable (regular : LocatedPrimitiveSplits.RegularLocations located faces classified)
variable {localCount : Nat} {target : Rational} (requests : RequestedParents localCount target parents)
variable (occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt)))
variable (domains : FaceDomainBank frames faces.regulars)

open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Geometry.Grid

variable {located classified regular requests occurrences domains}
variable (kept : RegularCrops located classified regular requests occurrences domains)
variable (parentIndex : Fin parents.length)

/-- The actual left interval position of an internal transition. -/
@[expose] def leftSlot (position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)) :
    Fin (splits.partitionAt parentIndex).intervals.length :=
  ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩

/-- The actual right interval position of the same consecutive transition. -/
@[expose] def rightSlot (position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)) :
    Fin (splits.partitionAt parentIndex).intervals.length :=
  ⟨position.val + 1, by have bounded := position.isLt; omega0⟩

/-- The exact same-parent seam result and native bridge at one literal internal interval transition. -/
@[expose] def Consecutive (position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)) : Type _ :=
  Σ seam : {value : ParentOccurrence.CroppedLeaf.SameParent
      (kept.leaf parentIndex (leftSlot parentIndex position))
      (kept.leaf parentIndex (rightSlot parentIndex position)) rfl
      ((splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt) //
    value = ParentOccurrence.CroppedLeaf.sameParent
      (kept.leaf parentIndex (leftSlot parentIndex position))
      (kept.leaf parentIndex (rightSlot parentIndex position)) rfl
      ((splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt)},
  {value : ParentOccurrence.CroppedLeaf.Joined.AnchorBridge seam.val.2 //
    value = ParentOccurrence.CroppedLeaf.Joined.anchorBridge seam.val.2}

/-- Construct exactly one actual internal root seam and one anchor path using the SAME two retained crops. -/
def consecutive (position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)) :
    Consecutive kept parentIndex position :=
  let seam := ParentOccurrence.CroppedLeaf.sameParent
    (kept.leaf parentIndex (leftSlot parentIndex position))
    (kept.leaf parentIndex (rightSlot parentIndex position)) rfl
    ((splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt)
  let bridge := ParentOccurrence.CroppedLeaf.Joined.anchorBridge seam.2
  ⟨⟨seam, rfl⟩, ⟨bridge, rfl⟩⟩

/-- One materialized original-cache result for every internal transition, in unchanged interval order. -/
@[expose] def Internal :=
  {values : DependentVector (fun position : Fin ((splits.partitionAt parentIndex).intervals.length - 1) =>
      Consecutive kept parentIndex position) //
    values = DependentVector.ofFn (consecutive kept parentIndex)}

/-- Retain every genuine internal root join and native anchor bridge once before the later path fold. -/
def internal : Internal kept parentIndex :=
  let values := DependentVector.ofFn (consecutive kept parentIndex)
  ⟨values, rfl⟩

namespace Consecutive

variable {kept parentIndex}
variable {position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)}
variable (step : Consecutive kept parentIndex position)

/-- Read the complete same-parent operational comparison and Point/Entry/root-join result. -/
@[expose] def seam : ParentOccurrence.CroppedLeaf.SameParent
    (kept.leaf parentIndex (leftSlot parentIndex position))
    (kept.leaf parentIndex (rightSlot parentIndex position)) rfl
    ((splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt) :=
  step.1.val

/-- The complete same-parent result retains its original factory on those identical two crop caches. -/
theorem seam_eq : step.seam = ParentOccurrence.CroppedLeaf.sameParent
    (kept.leaf parentIndex (leftSlot parentIndex position))
    (kept.leaf parentIndex (rightSlot parentIndex position)) rfl
    ((splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt) :=
  step.1.property

/-- Read the entire retained native anchor bridge through the actual original source-seam Owners. -/
@[expose] def bridge : ParentOccurrence.CroppedLeaf.Joined.AnchorBridge step.seam.2 := step.2.val

/-- The same bridge is the complete original connector assembly, not a root query or scalar surrogate. -/
theorem bridge_eq : step.bridge = ParentOccurrence.CroppedLeaf.Joined.anchorBridge step.seam.2 := step.2.property

end Consecutive

/-- One bounded interval position and its original retained crop. -/
@[expose] def Selected : Type _ :=
  Σ position : Fin (splits.partitionAt parentIndex).intervals.length,
    {value : kept.Leaf parentIndex position // value = kept.leaf parentIndex position}

/-- Select an original interval position and read its actual cached crop. -/
def select (chosen : PreparedAxisPartitions.Interval)
    (member : chosen ∈ (splits.partitionAt parentIndex).intervals) : Selected kept parentIndex :=
  let position := PreparedAxisPartitions.Interval.position chosen
    (splits.partitionAt parentIndex).intervals member
  let leaf := kept.leaf parentIndex position.val
  ⟨position.val, ⟨leaf, rfl⟩⟩

namespace Selected

variable {kept parentIndex}
variable (selected : Selected kept parentIndex)

/-- Read the retained bounded interval position. -/
@[expose] def position : Fin (splits.partitionAt parentIndex).intervals.length := selected.1

/-- Read the complete original crop from the SAME retained source/face comparison bank. -/
@[expose] def leaf : kept.Leaf parentIndex selected.position := selected.2.val

/-- The complete cached crop is the original bounded read, with no endpoint or query acquisition. -/
theorem leaf_eq : selected.leaf = kept.leaf parentIndex selected.position := selected.2.property

end Selected

/-- The actual original following selector at zero and its retained first-crop read. -/
@[expose] def First : Type _ :=
  (selection : {value : AxisNeighbors.AtEndpoint
      (splits.partitionAt parentIndex).intervals (0 : Rational) false //
    value = (splits.partitionAt parentIndex).following 0 (splits.partitionAt parentIndex).lower_mem
      (splits.partitionAt parentIndex).proper}) ×
  {selected : Selected kept parentIndex //
    (splits.partitionAt parentIndex).intervals[selected.position.val]'selected.position.isLt =
        selection.val.interval ∧
      selected.position = (PreparedAxisPartitions.Interval.position selection.val.interval
        (splits.partitionAt parentIndex).intervals selection.val.member).val}

/-- Select the genuine original first interval once, then read its complete existing crop once. -/
def first : First kept parentIndex :=
  let selection := (splits.partitionAt parentIndex).following 0 (splits.partitionAt parentIndex).lower_mem
    (splits.partitionAt parentIndex).proper
  let selected := select kept parentIndex selection.interval selection.member
  ⟨⟨selection, rfl⟩, ⟨selected, (PreparedAxisPartitions.Interval.position selection.interval
    (splits.partitionAt parentIndex).intervals selection.member).property, rfl⟩⟩

namespace First

variable {kept parentIndex} (retainedFirst : First kept parentIndex)

/-- Read the original first-crop selection cache and its SAME complete actual crop. -/
@[expose] def selected : Selected kept parentIndex := retainedFirst.2.val

/-- The actual first crop's lower fraction is the original source parameter zero. -/
theorem lower_eq :
    ((splits.partitionAt parentIndex).intervals[retainedFirst.selected.position.val]'
      retainedFirst.selected.position.isLt).lower = 0 :=
  (congrArg (fun interval : PreparedAxisPartitions.Interval => interval.lower)
    retainedFirst.2.property.1).trans retainedFirst.1.val.endpoint_eq

end First

/-- The actual original upper-endpoint selector and its retained last-crop read. -/
@[expose] def Last : Type _ :=
  (selection : {value : Geometry.Rectangle.AxisPartition.Endpoint (splits.partitionAt parentIndex) (1 : Rational) //
    value = (splits.partitionAt parentIndex).endpoint 1 (splits.partitionAt parentIndex).upper_mem}) ×
  {selected : Selected kept parentIndex //
    (splits.partitionAt parentIndex).intervals[selected.position.val]'selected.position.isLt =
        selection.val.interval ∧
      selected.position = (PreparedAxisPartitions.Interval.position selection.val.interval
        (splits.partitionAt parentIndex).intervals selection.val.member).val}

/-- Select the actual original final interval once, then read its complete existing crop once. -/
def last : Last kept parentIndex :=
  let selection := (splits.partitionAt parentIndex).endpoint 1 (splits.partitionAt parentIndex).upper_mem
  let selected := select kept parentIndex selection.interval selection.member
  ⟨⟨selection, rfl⟩, ⟨selected, (PreparedAxisPartitions.Interval.position selection.interval
    (splits.partitionAt parentIndex).intervals selection.member).property, rfl⟩⟩

namespace Last

variable {kept parentIndex} (retainedLast : Last kept parentIndex)

/-- Read the original last-crop selection cache and its SAME complete actual crop. -/
@[expose] def selected : Selected kept parentIndex := retainedLast.2.val

/-- The actual final crop's upper fraction is the original source parameter one. -/
theorem upper_eq :
    ((splits.partitionAt parentIndex).intervals[retainedLast.selected.position.val]'
      retainedLast.selected.position.isLt).upper = 1 :=
  (congrArg (fun interval : PreparedAxisPartitions.Interval => interval.upper)
    retainedLast.2.property.1).trans (Geometry.Rectangle.AxisPartition.Endpoint.upper_eq retainedLast.1.val)

end Last

/-- One actual first/last occurrence read and all genuine internal source-seam bridges per original parent. -/
@[expose] def ParentBank :=
  {value : DependentProduct parents
      (fun position => First kept position × Last kept position × Internal kept position) //
    value = DependentProduct.ofFn parents (fun position =>
      (first kept position, last kept position, internal kept position))}

/-- Retain each original parent boundary and internal seam exactly once before the whole ordered fold. -/
def parentBank : ParentBank kept :=
  let values := DependentProduct.ofFn parents (fun position =>
    (first kept position, last kept position, internal kept position))
  ⟨values, rfl⟩

end PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
