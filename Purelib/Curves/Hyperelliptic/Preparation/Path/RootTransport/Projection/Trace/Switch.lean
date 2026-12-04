module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Phases

/-! # Phase data for the actual next chart in an original projected trace -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyTrace.Projected

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds}
  {start middle : Rational} {count : Nat}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {firstChart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}

section

variable {next : Rational} {nextFibre : RootFibre data next} {nextInside : interval.Contains next}
  {nextStep : RootFamilyStep budget firstStep.target nextFibre nextInside}
  {nextChart : Projection.Selection (fun index : Fin count => middleFibre.track (firstStep.target.atIndex index).val)}

set_option genInjectivity false in
/-- The exact phase transport between two original consecutive paid cells. -/
public structure Switch (firstCell : RootFamilyStep.ProjectionCell firstStep firstChart)
    (nextCell : RootFamilyStep.ProjectionCell nextStep nextChart)
    (firstPaid : ∀ pair, firstCell.PairPaid pair) (nextPaid : ∀ pair, nextCell.PairPaid pair) where
  /-- The actual chart change on their literal shared restarted frame. -/
  change : firstCell.Transition nextCell
  /-- The chart change is the original transition of these exact paid cells. -/
  change_eq : change = firstCell.transition nextCell firstPaid nextPaid
  /-- All original collars, classes and paid or unresolved gap data at this switch. -/
  phases : change.Phases
  /-- The phase bank is prepared once on this same actual transition. -/
  phases_eq : phases = change.preparePhases

end

variable {finish : Rational} {parts : List Partition.Interval} {route : RootFibreRoute budget middle finish parts}
  {rest : RootFamilyTrace budget count route firstStep.target}

/-- A projected cell has one phase switch precisely when its original tail has a next paid cell. -/
@[expose] public def Following (firstCell : RootFamilyStep.ProjectionCell firstStep firstChart)
    (firstPaid : ∀ pair, firstCell.PairPaid pair) (remaining : Projected budget count rest middleFibre) : Type 2 :=
  match remaining with
  | .nil _ => PUnit
  | .cons _ _ nextCell nextPaid _ => Switch firstCell nextCell firstPaid nextPaid

/-- Build the one actual consecutive chart switch, leaving the final cell without a switch. -/
public def Following.prepare (firstCell : RootFamilyStep.ProjectionCell firstStep firstChart)
    (firstPaid : ∀ pair, firstCell.PairPaid pair) (remaining : Projected budget count rest middleFibre) :
    Following firstCell firstPaid remaining :=
  match remaining with
  | .nil _ => PUnit.unit
  | .cons _ _ nextCell nextPaid _ =>
    let change := firstCell.transition nextCell firstPaid nextPaid
    ⟨change, rfl, change.preparePhases, rfl⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyTrace.Projected
