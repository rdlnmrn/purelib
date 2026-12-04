module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Seam.Collar
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule

/-! # A finite cut schedule on the original affine transition -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open PhaseOrder.WindowSchedule (left right shared)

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

variable {classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)}

/-- The original class bank indexes all successful or unresolved cut requests. -/
public abbrev PhaseSchedule (classes : PhaseOrder.Sorted
    (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)) :=
  PhaseOrder.WindowSchedule collar (fun item => item.1.val) (fun item => item.2.1.val) classes

/-- Prepare one cut attempt per adjacent class from the single original ordered bank.

The exact independently checked result stays attached to each original gap.
Members and representative windows are read from the same continuation. -/
public def phaseSchedule
    (classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
      (change.occurrences names collar)) : PhaseSchedule classes :=
  PhaseOrder.WindowSchedule.prepare collar (fun item => item.1.val) (fun item => item.2.1.val)
    classes (fun item => item.2.1.property) (fun item => item.1.property)

namespace PhaseSchedule

set_option genInjectivity false in
/-- An original collar and the exact classification of its retained crossings. -/
public structure ClassCollar (classes : PhaseOrder.Sorted
    (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)) (center : Fin classes.groups.length) where
  /-- The actual interval and quiet cuts on the original affine transition. -/
  block : change.Collar
  /-- Both endpoints lie within the original parent collar. -/
  contained : collar.interval.lower ≤ block.interval.lower ∧ block.interval.upper ≤ collar.interval.upper
  /-- An original occurrence is active exactly in the collar of its own class. -/
  classifies : ∀ (index : Fin classes.groups.length) {item : change.Occurrence names collar},
    item ∈ (classes.groups.get index).members → (item.1.val ∈ block.indices ↔ index = center)

/-- Any two paid cuts are strictly ordered in the original class bank.

This remains true across an unresolved intervening gap. The earlier cut's
right representative also belongs to the later cut's left collar. -/
public theorem cuts_ordered {first last : Fin (classes.groups.length - 1)}
    {before after : collar.Split} (earlier : first.val < last.val)
    (firstRight : (classes.groups.get (right first)).representative.1.val ∈ before.right.indices)
    (lastLeft : (classes.groups.get (left last)).representative.1.val ∈ after.left.indices) :
    before.cut < after.cut := by
  let common := (classes.groups.get (right first)).representative
  have throughLast : (right first).val ≤ (left last).val := earlier
  have commonAfter := PhaseBoundary.mem_left_of_representative lastLeft (right first) throughLast
    (classes.groups.get (right first)).present
  exact before.lt_of_common after common.2.1.property firstRight commonAfter

/-- Retrieve the original middle collar from two consecutive paid schedule entries.

The two gap outcomes are read from the retained vector. An absent collar
still has its exact unresolved outcome at the corresponding original index. -/
public def middleCollar? (schedule : PhaseSchedule classes)
    (first last : Fin (classes.groups.length - 1)) (consecutive : last.val = first.val + 1) :
    Option (ClassCollar classes (right first)) :=
  (schedule.get first).paid?.bind fun before =>
    (schedule.get last).paid?.map fun after => by
      have center : right first = left last := shared consecutive
      have lastCenter : (classes.groups.get (right first)).representative.1.val ∈ after.val.left.indices :=
        center.symm ▸ after.property.1
      have lastAdjacent : (right last).val = (right first).val + 1 := congrArg (· + 1) consecutive
      exact ⟨PhaseBoundary.middleCollarOfRepresentatives before.property.2 lastCenter,
        ⟨before.val.interior.1.le, after.val.interior.2.le⟩, fun index {item} member =>
          PhaseBoundary.mem_middle_of_representatives rfl lastAdjacent
            before.property.1 before.property.2 lastCenter after.property.2 index (item := item) member⟩

end PhaseSchedule

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
