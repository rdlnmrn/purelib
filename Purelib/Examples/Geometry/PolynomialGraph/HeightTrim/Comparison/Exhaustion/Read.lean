module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Exhaustion.Observation
import Purelib.Data.Rat.Fraction.Order.Field

/-! # A bounded original Gauss–Bonnet attempt at the exhaustively advancing caps -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab.ExhaustionPlan

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

set_option genInjectivity false in
/-- The finite enumeration depths permitted for one original trim read.

The automatically chosen cap, ordinate and corner grids share one
maximum depth. The old midpoint cut tree has its own limit. The
remaining fields select the exact native chart and sample schedules.
-/
public structure Budget where
  /-- Maximum depth of any automatically selected cap or original clock subdivision. -/
  scheduleLimit : Nat
  /-- Maximum depth of the original four-child midpoint area tree. -/
  areaLimit : Nat
  /-- Depth of the original bank and winding admission attempt. -/
  chartDepth : Nat
  /-- Depth of the rational quarter-period grid on the same original metric. -/
  periodDepth : Nat
  /-- Depth of the native side and corner quadrature schedule. -/
  nativeClockDepth : Nat
  /-- Depth of the native spatial charts' original quadratures. -/
  spatialDepth : Nat

variable {tailTolerance : Rational} (plan : ExhaustionPlan tailTolerance)

/-- The maximum of the three automatically selected original depths. -/
public def scheduledDepth : Nat := max plan.capDepth (max plan.verticalDepth plan.cornerDepth)

/-- After winding success, retain both actual readings and the outcome of the supplied numerical request. -/
public abbrev GeometryObservation (budget : Budget) (tolerance : Rational)
    (geometry : Sewing.WindingPreparation (plan.stage.sewnDiskRegion plan.proper) budget.chartDepth) : Type 2 :=
  match geometry with
  | .ready .. =>
    (saved : Observation plan (Quadrature.build budget.periodDepth) (Quadrature.build budget.nativeClockDepth)
      budget.spatialDepth) × saved.Payment tolerance
  | .chartsUnresolved .. => PUnit.{3}
  | .antipodal .. => PUnit.{3}

set_option genInjectivity false in
/-- A bounded read retains the plan and one exact reason for its current outcome. -/
public inductive Attempt (budget : Budget) (tolerance : Rational) where
  /-- The returned plan specifies the original selected depths that exceed this schedule limit. -/
  | scheduleLimited (exceeds : budget.scheduleLimit < plan.scheduledDepth)
  /-- The selected old midpoint mesh has not been enumerated because its exact depth exceeds this attempt. -/
  | areaLimited (within : plan.scheduledDepth ≤ budget.scheduleLimit)
      (selected : Nat) (original : selected = plan.areaDepth) (exceeds : budget.areaLimit < selected)
  /-- The retained winding inspection and observed numerical result belong to this same finite cap. -/
  | inspected (within : plan.scheduledDepth ≤ budget.scheduleLimit)
      (selected : Nat) (original : selected = plan.areaDepth) (areaWithin : selected ≤ budget.areaLimit)
      (geometry : Sewing.WindingPreparation (plan.stage.sewnDiskRegion plan.proper) budget.chartDepth)
      (inspection : geometry = (plan.stage.sewnDiskRegion plan.proper).prepareWinding budget.chartDepth)
      (reading : plan.GeometryObservation budget tolerance geometry)

/-- Read at the selected checked original cap, preserving the exact finite obstruction if a budget is exhausted. -/
@[noinline] public def attempt (budget : Budget) (tolerance : Rational) : Attempt plan budget tolerance := by
  if scheduled : plan.scheduledDepth ≤ budget.scheduleLimit then
    let area := plan.areaDepth
    if allowed : area ≤ budget.areaLimit then
      let geometry := (plan.stage.sewnDiskRegion plan.proper).prepareWinding budget.chartDepth
      let attemptReading (geometry : Sewing.WindingPreparation
          (plan.stage.sewnDiskRegion plan.proper) budget.chartDepth) :
          plan.GeometryObservation budget tolerance geometry :=
        match geometry with
        | .ready _ _ native =>
          let grid := Quadrature.build budget.periodDepth
          let clock := Quadrature.build budget.nativeClockDepth
          let observed := plan.observe native grid clock budget.spatialDepth area rfl
          ⟨observed, observed.pay tolerance⟩
        | .chartsUnresolved .. => PUnit.unit
        | .antipodal .. => PUnit.unit
      exact .inspected scheduled area rfl allowed geometry rfl (attemptReading geometry)
    else
      exact .areaLimited scheduled area rfl (Nat.lt_of_not_ge allowed)
  else
    exact .scheduleLimited (Nat.lt_of_not_ge scheduled)

/-- Automatically plan the original geometric tails, then attempt the caller's original full-trim tolerance.

The original tail receives half of the requested absolute error. At
the selected finite cap the recorded signed atlas and legacy samples
supply the remaining observed error. A paid branch encloses Euler
characteristic one for every later original endpoint tag.
-/
public def read (tolerance : Rational) (positive : 0 < tolerance) (budget : Budget) :
    (chosen : ExhaustionPlan (tolerance / 2)) × chosen.Attempt budget tolerance :=
  let chosen := ofPositive (tolerance / 2) (Field.div_pos_direct positive (by decide +kernel))
  ⟨chosen, chosen.attempt budget tolerance⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab.ExhaustionPlan
