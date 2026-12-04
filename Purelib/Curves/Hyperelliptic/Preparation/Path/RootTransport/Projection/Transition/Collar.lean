module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Partition
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Order

/-! # Ordered projection blocks at the actual shared endpoint

The block table retains the original indexed pair occurrences on the
restarted source frame. Both reported block directions give strict
orders of that same original frame.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational.Box.Rotation (interpolate interpolate_between)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange (Block Orders)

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

/-- An interpolation block on the literal shared owners of this original transition. -/
public abbrev Collar (change : Transition firstCell nextCell) := Block change.events

/-- Compute the complete ordered block table at this exact shared chart boundary. -/
@[expose] public def collars (change : Transition firstCell nextCell) : List change.Collar := change.events.blocks

/-- The lower and upper cut directions strictly order the original restarted owner boxes. -/
public theorem collar_orders (change : Transition firstCell nextCell) (collar : change.Collar) :
    Orders (fun index => (firstStep.target.atIndex index).val.box)
      (change.slope collar.interval.lower) (change.slope collar.interval.upper) := by
  rw [change.slope_eq, change.slope_eq]
  exact collar.orders change.orders

/-- Reparameterizing this block gives the original transition slope at its corresponding parameter. -/
public theorem collar_slope (change : Transition firstCell nextCell) (collar : change.Collar)
    (parameter : Rational) :
    interpolate (change.slope collar.interval.lower) (change.slope collar.interval.upper) parameter =
      change.slope (interpolate collar.interval.lower collar.interval.upper parameter) := by
  rw [change.slope_eq, change.slope_eq, change.slope_eq]
  exact interpolate_between firstChart.slope nextChart.slope collar.interval.lower collar.interval.upper parameter

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
