module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Order
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Seam
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Split
import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule.Order

/-! # Paid separation of adjacent classes of original crossing occurrences -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds}
  {start middle finish : Rational} {count : Nat}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {finishFibre : RootFibre data finish} {finishInside : interval.Contains finish}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {nextStep : RootFamilyStep budget firstStep.target finishFibre finishInside}
  {firstChart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}
  {nextChart : Projection.Selection (fun index : Fin count => middleFibre.track (firstStep.target.atIndex index).val)}
  {firstCell : ProjectionCell firstStep firstChart} {nextCell : ProjectionCell nextStep nextChart}

variable {change : Transition firstCell nextCell} {names : change.RootNames} {collar : change.Collar}

set_option genInjectivity false in
/-- A boundary keeps the original adjacent classes, their named gap, and the geometric cut search.

A successful result builds two child collars of the original transition.
An unresolved result retains the positive named gap and excludes just the
original table's finite cut candidates inside it. -/
public structure PhaseBoundary
    (classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
      (change.occurrences names collar))
    (left right : Fin classes.groups.length) where
  /-- The indices refer to consecutive classes in the same retained phase order. -/
  adjacent : right.val = left.val + 1
  /-- Every original phase in either neighboring class is paid on its own side. -/
  named : PhaseOrder.Seam (classes.groups.get left) (classes.groups.get right)
  /-- The original conservative event table either pays a literal split or reports its exclusions. -/
  search : collar.CutSearch named.leftUpper named.rightLower

/-- Use the retained insertion comparisons to locate an actual original collar split.

Both bounds constrain all late original phase samples of their respective
adjacent classes. No phase is recomputed from a different root owner. -/
public def phaseBoundary
    (classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
      (change.occurrences names collar))
    (left right : Fin classes.groups.length) (adjacent : right.val = left.val + 1) :
    PhaseBoundary classes left right :=
  let ordered := classes.separation.between left right (adjacent.symm ▸ Nat.lt_succ_self left.val)
  let named := PhaseOrder.Seam.prepare (classes.groups.get left) (classes.groups.get right) ordered
  ⟨adjacent, named, collar.locate named.leftUpper named.rightLower⟩

namespace PhaseBoundary

variable {classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)}
  {left right : Fin classes.groups.length} (boundary : PhaseBoundary classes left right)
  {split : collar.Split}

/-- The named representative immediately to the left is an actual original occurrence of the left child. -/
private theorem leftRepresentative
    (paid : boundary.named.leftUpper < split.cut ∧ split.cut < boundary.named.rightLower) :
    (classes.groups.get left).representative.1.val ∈ split.left.indices := by
  let group := classes.groups.get left
  let occurrence := group.representative
  have sampleBefore := (boundary.named.leftPaid group.present (Nat.le_refl _)).trans paid.1
  exact split.mem_left occurrence.2.1.property occurrence.1.property
    (occurrence.2.2.window boundary.named.stage) sampleBefore

/-- The named representative immediately to the right is an actual original occurrence of the right child. -/
private theorem rightRepresentative
    (paid : boundary.named.leftUpper < split.cut ∧ split.cut < boundary.named.rightLower) :
    (classes.groups.get right).representative.1.val ∈ split.right.indices := by
  let group := classes.groups.get right
  let occurrence := group.representative
  have sampleAfter := paid.2.trans (boundary.named.rightPaid group.present (Nat.le_refl _))
  exact split.mem_right occurrence.2.1.property occurrence.1.property
    (occurrence.2.2.window boundary.named.stage) sampleAfter

/-- Every original occurrence through the left class belongs to the same original left child.

The supplied split pays the selected representative. Earlier original
representatives cannot fall later than that occurrence at a quiet cut.
Retained phase equality keeps every member with its own representative. -/
public theorem mem_left_of_representative
    (adjacentPaid : (classes.groups.get left).representative.1.val ∈ split.left.indices)
    (index : Fin classes.groups.length) (before : index.val ≤ left.val)
    {item : change.Occurrence names collar} (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ split.left.indices :=
  @PhaseOrder.WindowSchedule.mem_left_of_representative
    (change.Occurrence names collar) (fun entry => entry.2.2.source) (change.occurrences names collar)
    count (fun index => (firstStep.target.atIndex index).val.box) firstChart.slope nextChart.slope
    change.events collar split (fun entry => entry.1.val) (fun entry => entry.2.1.val)
    (fun entry => entry.2.1.property) (fun entry => entry.1.property) (fun entry stage => entry.2.2.window stage)
    classes left adjacentPaid index before item member

/-- Every original occurrence from the right class belongs to the same original right child. -/
public theorem mem_right_of_representative
    (adjacentPaid : (classes.groups.get right).representative.1.val ∈ split.right.indices)
    (index : Fin classes.groups.length) (after : right.val ≤ index.val)
    {item : change.Occurrence names collar} (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ split.right.indices :=
  @PhaseOrder.WindowSchedule.mem_right_of_representative
    (change.Occurrence names collar) (fun entry => entry.2.2.source) (change.occurrences names collar)
    count (fun index => (firstStep.target.atIndex index).val.box) firstChart.slope nextChart.slope
    change.events collar split (fun entry => entry.1.val) (fun entry => entry.2.1.val)
    (fun entry => entry.2.1.property) (fun entry => entry.1.property) (fun entry stage => entry.2.2.window stage)
    classes right adjacentPaid index after item member

/-- Every original occurrence through the left class belongs to the left child of the paid named cut. -/
public theorem mem_left
    (paid : boundary.named.leftUpper < split.cut ∧ split.cut < boundary.named.rightLower)
    (index : Fin classes.groups.length) (before : index.val ≤ left.val)
    {item : change.Occurrence names collar} (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ split.left.indices :=
  mem_left_of_representative (boundary.leftRepresentative paid) index before member

/-- Every original occurrence from the right class belongs to the right child of the paid named cut. -/
public theorem mem_right
    (paid : boundary.named.leftUpper < split.cut ∧ split.cut < boundary.named.rightLower)
    (index : Fin classes.groups.length) (after : right.val ≤ index.val)
    {item : change.Occurrence names collar} (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ split.right.indices :=
  mem_right_of_representative (boundary.rightRepresentative paid) index after member

end PhaseBoundary

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
