module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops
public import Purelib.Riemann.Topology.PreparedBankRootChains
public import Purelib.Riemann.Integration.PreparedDirectDyadicRefinements.CenteredPathChain
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.Comparison
import Purelib.Riemann.Paths.OwnerTraceReadings

/-! # Signed joins between the actual regular-face physical crops

Every relation consumes both original cached query-to-Point comparisons.
Consecutive fractions use the same full parent; adjacent and literal closing
parents use their actual RootChain readers. Coordinate equalities reindex
whole Point and Entry values only, and never choose a root sheet.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell.RegularRequest
  (UpperEndpoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Riemann.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Riemann.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Riemann.Paths.OwnerTracePath (OwnerPath)
open Purelib.Riemann.Paths.PreparedSubdivisionTrace.PreparedTraceBudget.Trace (CropComparisons)
open Purelib.Riemann.Readings.UniformPreparedRequests (LocalRequest)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable (occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : RootIsolation.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {localCount : Nat} {target : Rational} {request : LocalRequest parent localCount target}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
variable {domains : FaceDomainBank frames faces.regulars}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : RegularRequest domains request fragment location}

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Riemann.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Riemann.Paths.OwnerTraceReadings (OwnerJoin)
open Purelib.Riemann.Topology.PreparedRefinementRootChains (RootChain Named)
open Purelib.Riemann.Topology.PreparedBankRootChains.RootChain (castChildren)

variable {occurrence}

variable {rightParent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {rightCount : Nat} {rightTarget : Rational}
variable {rightRequest : LocalRequest rightParent rightCount rightTarget}
variable {rightCuts : List Rational} {rightPartition : AxisPartition 0 1 rightCuts} {rightInterval : Interval}
variable {rightFragment : PrimitiveFragmentCell axes rightParent rightPartition rightInterval}
variable {rightLocation : RegularLocation faces.regulars rightFragment.cell}
variable {rightRetained : RegularRequest domains rightRequest rightFragment rightLocation}
variable {rightOccurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) rightParent}
variable (left : CroppedLeaf occurrence retained) (right : CroppedLeaf rightOccurrence rightRetained)

/-- Reindex the left cached upper-query comparison by its original parent root-name law. -/
def lastComparison : NamedEquivalent
    (parent.edge.rootName interval.upper fragment.upper_inside) left.upper.sample.certificate.value.name :=
  NamedEquivalent.transport left.upper.query.name_eq.symm rfl left.crop.compared.2

/-- Reindex the right cached lower-query comparison by its original parent root-name law. -/
def firstComparison : NamedEquivalent
    (rightParent.edge.rootName rightInterval.lower rightFragment.lower_inside)
      rightRetained.sample.certificate.value.name :=
  NamedEquivalent.transport right.lower.name_eq.symm rfl right.crop.compared.1

/-- Complete retained right Point/Entry transport, signed comparison and genuine finite-tail join.

The two original leaf caches stay inputs. The sample and Entry are whole
exact-point transports of their original values; the actual comparison is
retained before the OwnerJoin is constructed once from it.
-/
@[expose] def Joined (pointEq : fragment.last = rightFragment.first)
    (comparison : NamedEquivalent left.upper.sample.certificate.value.name
      rightRetained.sample.certificate.value.name) : Type _ :=
  Σ sample : {value : ContinuedNeighborhood.Point rightRequest.neighborhood fragment.last //
    value = ContinuedNeighborhood.Point.castPoint pointEq rightRetained.sample},
  Σ _entry : {value : Entry rightRetained.compared.shared.models fragment.last sample.val.owner //
    HEq value rightRetained.compared.acquired.entry},
  Σ related : {value : NamedEquivalent left.upper.sample.certificate.value.name sample.val.certificate.value.name //
    HEq value (NamedEquivalent.transport rfl
      (ContinuedNeighborhood.Point.castPoint_name pointEq rightRetained.sample).symm comparison)},
  {value : OwnerJoin left.upper.sample.owner sample.val.owner //
    value = OwnerJoin.acquire left.upper.sample.owner sample.val.owner related.val}

/-- Construct the exact same-point cache from a root comparison already derived from its actual original owners. -/
def joinGiven (pointEq : fragment.last = rightFragment.first)
    (comparison : NamedEquivalent left.upper.sample.certificate.value.name
      rightRetained.sample.certificate.value.name) :
    Joined (rightRetained := rightRetained) (rightRequest := rightRequest)
      (rightFragment := rightFragment) (rightLocation := rightLocation) left pointEq comparison := by
  let sample : {value : ContinuedNeighborhood.Point rightRequest.neighborhood fragment.last //
      value = ContinuedNeighborhood.Point.castPoint pointEq rightRetained.sample} :=
    ⟨ContinuedNeighborhood.Point.castPoint pointEq rightRetained.sample, rfl⟩
  have ownerCast {first last : Canonical} (same : first = last)
      (value : ContinuedNeighborhood.Point rightRequest.neighborhood last) :
      HEq value.owner (ContinuedNeighborhood.Point.castPoint same value).owner := by
    cases same
    rfl
  have ownerEq : HEq rightRetained.sample.owner sample.val.owner := ownerCast pointEq rightRetained.sample
  let entry : {value : Entry rightRetained.compared.shared.models fragment.last sample.val.owner //
      HEq value rightRetained.compared.acquired.entry} :=
    ⟨rightRetained.compared.acquired.entry.castPoint pointEq.symm ownerEq,
      rightRetained.compared.acquired.entry.castPoint_heq pointEq.symm ownerEq⟩
  let related : {value : NamedEquivalent left.upper.sample.certificate.value.name sample.val.certificate.value.name //
      HEq value (NamedEquivalent.transport rfl
        (ContinuedNeighborhood.Point.castPoint_name pointEq rightRetained.sample).symm comparison)} :=
    ⟨NamedEquivalent.transport rfl
      (ContinuedNeighborhood.Point.castPoint_name pointEq rightRetained.sample).symm comparison, HEq.rfl⟩
  let joined : {value : OwnerJoin left.upper.sample.owner sample.val.owner //
      value = OwnerJoin.acquire left.upper.sample.owner sample.val.owner related.val} :=
    ⟨OwnerJoin.acquire left.upper.sample.owner sample.val.owner related.val, rfl⟩
  exact ⟨sample, entry, related, joined⟩

namespace Joined

variable {left right}
variable {pointEq : fragment.last = rightFragment.first}
variable {comparison : NamedEquivalent left.upper.sample.certificate.value.name
  rightRetained.sample.certificate.value.name}
variable (retainedJoin : Joined left pointEq comparison)

/-- Read the entire original right Point after its exact physical-index transport. -/
@[expose] def sample : ContinuedNeighborhood.Point rightRequest.neighborhood fragment.last := retainedJoin.1.val

/-- Read the complete original right-face Entry on the same transported Point Owner. -/
@[expose] def entry : Entry rightRetained.compared.shared.models fragment.last retainedJoin.sample.owner :=
  retainedJoin.2.1.val

/-- Read the same signed Point relation retained before constructing the root join. -/
@[expose] def equivalent : NamedEquivalent left.upper.sample.certificate.value.name
    retainedJoin.sample.certificate.value.name := retainedJoin.2.2.1.val

/-- Read the genuine two-Owner finite-tail join, without another tail acquisition. -/
@[expose] def joined : OwnerJoin left.upper.sample.owner retainedJoin.sample.owner := retainedJoin.2.2.2.val

/-- The incoming Point is the exact whole transport of the original next lower Point. -/
theorem sample_eq : retainedJoin.sample =
    ContinuedNeighborhood.Point.castPoint pointEq rightRetained.sample := retainedJoin.1.property

/-- Whole physical-index transport preserves the actual original right Point Owner. -/
theorem owner_heq : HEq rightRetained.sample.owner retainedJoin.sample.owner := by
  have castOwner {first last : Canonical} (same : first = last)
      (value : ContinuedNeighborhood.Point rightRequest.neighborhood last) :
      HEq value.owner (ContinuedNeighborhood.Point.castPoint same value).owner := by
    cases same
    rfl
  have sameOwner := congrArg
    (fun value : ContinuedNeighborhood.Point rightRequest.neighborhood fragment.last => value.owner)
    retainedJoin.sample_eq.symm
  exact (castOwner pointEq rightRetained.sample).trans (heq_of_eq sameOwner)

/-- The complete original right Entry and its original selected sheet stay retained through transport. -/
theorem entry_heq : HEq retainedJoin.entry rightRetained.compared.acquired.entry :=
  retainedJoin.2.1.property

/-- The complete join is its actual factory on the same retained relation and Point Owners. -/
theorem joined_eq : retainedJoin.joined = OwnerJoin.acquire
    left.upper.sample.owner retainedJoin.sample.owner retainedJoin.equivalent := retainedJoin.2.2.2.property

end Joined

/-- Actual equal parent/fraction indices derive incidence of the two retained physical endpoints. -/
theorem sameParent_point (sameParent : parent = rightParent) (same : interval.upper = rightInterval.lower) :
    fragment.last = rightFragment.first := by
  cases sameParent
  exact fragment.last_eq.trans ((congrArg parent.edge.point same).trans rightFragment.first_eq.symm)

/-- The two actual cached comparisons derive the same-parent signed seam relation. -/
def sameParentEquivalent (sameParent : parent = rightParent) (same : interval.upper = rightInterval.lower) :
    NamedEquivalent left.upper.sample.certificate.value.name rightRetained.sample.certificate.value.name := by
  cases sameParent
  let names := parent.edge.rootName_eq (firstInside := fragment.upper_inside)
    (lastInside := rightFragment.lower_inside) same
  exact left.lastComparison.symm.trans (NamedEquivalent.transport names.symm rfl right.firstComparison)

/-- The exact retained comparison and Point/Entry/OwnerJoin cache for one same-parent seam. -/
@[expose] def SameParent (sameParent : parent = rightParent) (same : interval.upper = rightInterval.lower) : Type _ :=
  Σ related : {value : NamedEquivalent left.upper.sample.certificate.value.name
      rightRetained.sample.certificate.value.name // value = sameParentEquivalent left right sameParent same},
    Joined left (sameParent_point sameParent same) related.val

/-- Join consecutive retained fractions without acquiring another endpoint, query or entry. -/
def sameParent (sameParent : parent = rightParent) (same : interval.upper = rightInterval.lower) :
    SameParent left right sameParent same :=
  let related := sameParentEquivalent left right sameParent same
  ⟨⟨related, rfl⟩, joinGiven left (sameParent_point sameParent same) related⟩

section Adjacent

variable {remaining : List (CenteredEdge (Fibre.frameCurve frame) basis)} {initial terminal : Named}
variable {start finish : LiftedPoint 2}
variable (lastEq : interval.upper = 1) (firstEq : rightInterval.lower = 0)

include lastEq firstEq in
/-- Actual adjacent parent endpoints and the retained outer fraction roles derive physical seam incidence. -/
theorem next_point (geometry : CenteredPathChain (parent :: rightParent :: remaining)
    (start := start) (finish := finish)) : fragment.last = rightFragment.first := by
  have common := congrArg (fun point : LiftedPoint 2 => point.coordinate) geometry.remaining.start_eq
  have endpoints : parent.edge.point 1 = rightParent.edge.point 0 :=
    parent.edge.point_one.trans (common.symm.trans rightParent.edge.point_zero.symm)
  exact fragment.last_eq.trans ((congrArg parent.edge.point lastEq).trans
    (endpoints.trans ((congrArg rightParent.edge.point firstEq).symm.trans rightFragment.first_eq.symm)))

/-- The original adjacent-parent RootChain reader derives the actual two-Point signed comparison. -/
def nextEquivalent (roots : RootChain (parent :: rightParent :: remaining) initial terminal) :
    NamedEquivalent left.upper.sample.certificate.value.name rightRetained.sample.certificate.value.name :=
  let lastNames := parent.edge.rootName_eq (firstInside := fragment.upper_inside)
    (lastInside := of_decide_eq_true rfl) lastEq
  let firstNames := rightParent.edge.rootName_eq (firstInside := rightFragment.lower_inside)
    (lastInside := rightParent.edge.baseInside) firstEq
  let last := NamedEquivalent.transport lastNames rfl left.lastComparison
  let first := NamedEquivalent.transport firstNames rfl right.firstComparison
  last.symm.trans ((RootChain.nextEquivalent roots).trans first)

/-- Retain the actual adjacent root comparison and join without replacing either endpoint Owner. -/
def next (geometry : CenteredPathChain (parent :: rightParent :: remaining) (start := start) (finish := finish))
    (roots : RootChain (parent :: rightParent :: remaining) initial terminal) :
    (Σ related : {value : NamedEquivalent left.upper.sample.certificate.value.name
        rightRetained.sample.certificate.value.name // value = nextEquivalent left right lastEq firstEq roots},
      Joined left (next_point lastEq firstEq geometry) related.val) :=
  let related := nextEquivalent left right lastEq firstEq roots
  ⟨⟨related, rfl⟩, joinGiven left (next_point lastEq firstEq geometry) related⟩

end Adjacent

section Closing

variable (before after : List (CenteredEdge (Fibre.frameCurve frame) basis))
variable (parentsEq : before ++ [parent] = rightParent :: after) {root : Named} {point : LiftedPoint 2}
variable (lastEq : interval.upper = 1) (firstEq : rightInterval.lower = 0)

include parentsEq lastEq firstEq in
/-- The SAME closed centered chain derives the literal last-to-first physical incidence, including a singleton. -/
theorem closing_point (geometry : CenteredPathChain (before ++ [parent]) (start := point) (finish := point)) :
    fragment.last = rightFragment.first := by
  have last := congrArg (fun value : LiftedPoint 2 => value.coordinate) (geometry.last_eq before)
  have first := congrArg (fun value : LiftedPoint 2 => value.coordinate) (geometry.castParents parentsEq).start_eq
  have endpoints : parent.edge.point 1 = rightParent.edge.point 0 :=
    parent.edge.point_one.trans (last.trans (first.symm.trans rightParent.edge.point_zero.symm))
  exact fragment.last_eq.trans ((congrArg parent.edge.point lastEq).trans
    (endpoints.trans ((congrArg rightParent.edge.point firstEq).symm.trans rightFragment.first_eq.symm)))

/-- Original last/first root readers retain the actual closing root relation; no zero or identity is substituted. -/
def closingEquivalent (roots : RootChain (before ++ [parent]) root root) :
    NamedEquivalent left.upper.sample.certificate.value.name rightRetained.sample.certificate.value.name :=
  let lastNames := parent.edge.rootName_eq (firstInside := fragment.upper_inside)
    (lastInside := of_decide_eq_true rfl) lastEq
  let firstNames := rightParent.edge.rootName_eq (firstInside := rightFragment.lower_inside)
    (lastInside := rightParent.edge.baseInside) firstEq
  let last := NamedEquivalent.transport lastNames rfl left.lastComparison
  let first := NamedEquivalent.transport firstNames rfl right.firstComparison
  last.symm.trans ((RootChain.lastEquivalent before roots).trans
    ((RootChain.firstEquivalent (castChildren parentsEq roots)).trans first))

/-- Construct the actual literal closing Point/Entry/OwnerJoin cache from the given closed root and geometric chains. -/
def close (geometry : CenteredPathChain (before ++ [parent]) (start := point) (finish := point))
    (roots : RootChain (before ++ [parent]) root root) :
    (Σ related : {value : NamedEquivalent left.upper.sample.certificate.value.name
        rightRetained.sample.certificate.value.name //
      value = closingEquivalent left right before after parentsEq lastEq firstEq roots},
      Joined left (closing_point before after parentsEq lastEq firstEq geometry) related.val) :=
  let related := closingEquivalent left right before after parentsEq lastEq firstEq roots
  ⟨⟨related, rfl⟩, joinGiven left (closing_point before after parentsEq lastEq firstEq geometry) related⟩

end Closing

end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
