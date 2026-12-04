module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
import Purelib.Data.List.Map

/-! # Change of chart at the exact same-fibre boundary of two moving cells

The shared frame is the first cell's literal restarted target and the
next cell's original source. Both original chart payments order this same
frame. Changing the projection direction therefore uses the same owner
boxes, fibre and finite labels throughout.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before interpolate)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected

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

set_option genInjectivity false in
/-- One finite same-fibre change of chart retaining the two original prepared cells.

The two direction slopes are the ones already selected in the cells.
The exact common endpoint owners provide both strict projection orders,
and the signed events use their original finite pair indices.
-/
public structure Transition (firstCell : ProjectionCell firstStep firstChart)
    (nextCell : ProjectionCell nextStep nextChart) where
  /-- The two strict orders concern the exact same original endpoint boxes. -/
  orders : DirectionChange.Orders (fun index => (firstStep.target.atIndex index).val.box)
    firstChart.slope nextChart.slope
  /-- All classifications at the original pair indices, with possible simultaneous events retained. -/
  events : DirectionChange.Events (fun index => (firstStep.target.atIndex index).val.box)
    firstChart.slope nextChart.slope
  /-- The table is the precise finite classification of the two original chart orders. -/
  events_eq : events = DirectionChange.prepare orders

/-- Strict order of a paid cell's samples extends to its literal original source boxes. -/
public theorem source_before {start finish : Rational} {count : Nat} {source : budget.Family start count}
    {startFibre : RootFibre data start} {finishFibre : RootFibre data finish}
    {finishInside : interval.Contains finish} {step : RootFamilyStep budget source finishFibre finishInside}
    {chart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}
    (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair)
    {left right : Fin count} (before : (cell.sample left).upper < (cell.sample right).lower) :
    Before chart.slope (source.atIndex left).val.box (source.atIndex right).val.box :=
  (cell.source_refines left).2.trans_lt
    ((cell.enclosure_before paid before).trans_le (cell.source_refines right).1)

/-- Build the actual signed transition between two consecutive cells on their common original endpoint.

The first cell pays the order of its literal restarted target owners.
The next pays the order of those same owners as its source. The resulting
directions keep the original endpoint labels, even when their order changes.
-/
public def transition (firstCell : ProjectionCell firstStep firstChart)
    (nextCell : ProjectionCell nextStep nextChart)
    (firstPaid : ∀ pair, firstCell.PairPaid pair) (nextPaid : ∀ pair, nextCell.PairPaid pair) :
    Transition firstCell nextCell := by
  let shared := fun index : Fin count => (firstStep.target.atIndex index).val.box
  have targetBefore {left right : Fin count}
      (ordered : (firstCell.sample left).upper < (firstCell.sample right).lower) :
      Before firstChart.slope (shared left) (shared right) :=
    Eq.mpr (congrArg₂ (Before firstChart.slope) (firstStep.target_box left) (firstStep.target_box right))
      (firstCell.target_before firstPaid ordered)
  let orders : DirectionChange.Orders shared firstChart.slope nextChart.slope :=
    ⟨fun _ _ different => (firstCell.sample_order different).imp targetBefore targetBefore,
      fun _ _ different => (nextCell.sample_order different).imp
        (source_before nextCell nextPaid) (source_before nextCell nextPaid)⟩
  exact ⟨orders, DirectionChange.prepare orders, rfl⟩

namespace Transition

variable {firstCell : ProjectionCell firstStep firstChart} {nextCell : ProjectionCell nextStep nextChart}

/-- Read the actual affine direction between the two original selected chart slopes. -/
public def slope (_transition : Transition firstCell nextCell) (parameter : Rational) : Rational :=
  interpolate firstChart.slope nextChart.slope parameter

/-- The transition's reading is the affine interpolation of its two retained chart slopes. -/
public theorem slope_eq (change : Transition firstCell nextCell) (parameter : Rational) :
    change.slope parameter = interpolate firstChart.slope nextChart.slope parameter := by unfold slope; rfl

/-- At parameter zero the direction is exactly the first cell's retained chart. -/
public theorem slope_zero (change : Transition firstCell nextCell) : change.slope 0 = firstChart.slope :=
  Box.Rotation.interpolate_zero firstChart.slope nextChart.slope

/-- At parameter one the direction is exactly the next cell's retained chart. -/
public theorem slope_one (change : Transition firstCell nextCell) : change.slope 1 = nextChart.slope :=
  Box.Rotation.interpolate_one firstChart.slope nextChart.slope

/-- The finite direction vertices are the original interpolation at its certified event-window cuts. -/
public def directions (change : Transition firstCell nextCell) : List Rational :=
  change.events.parameters.map change.slope

/-- The finite direction vertices keep both exact original chart slopes at their endpoints. -/
public theorem directions_eq (change : Transition firstCell nextCell) :
    change.directions = firstChart.slope :: (change.events.interiorCuts.map change.slope ++ [nextChart.slope]) := by
  unfold directions
  rw [DirectionChange.Events.parameters_eq, List.map_cons, Purelib.Data.List.Map.map_append]
  change change.slope 0 :: (change.events.interiorCuts.map change.slope ++ [change.slope 1]) = _
  rw [change.slope_zero, change.slope_one]

/-- Project an actual shared original root box at the direction interpolation parameter. -/
public def atIndex (change : Transition firstCell nextCell) (parameter : Rational) (index : Fin count) : Box :=
  Box.Rotation.enclosure (change.slope parameter) (firstStep.target.atIndex index).val.box

/-- The first projected bridge endpoint reads the literal restarted owner in the first original chart. -/
public theorem atIndex_zero (change : Transition firstCell nextCell) (index : Fin count) :
    change.atIndex 0 index =
      Box.Rotation.enclosure firstChart.slope (firstStep.entries.get index).restarted.owner.val.box := by
  unfold atIndex
  rw [change.slope_zero, firstStep.target_box]

/-- The last projected bridge endpoint reads the old target as the next original source box. -/
public theorem atIndex_one (change : Transition firstCell nextCell) (index : Fin count) :
    change.atIndex 1 index =
      Box.Rotation.enclosure nextChart.slope (firstStep.target.atIndex index).val.box := by
  unfold atIndex
  rw [change.slope_one]

end Transition

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell
