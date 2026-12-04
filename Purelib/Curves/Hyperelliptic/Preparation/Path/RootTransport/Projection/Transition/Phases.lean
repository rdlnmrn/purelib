module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Seam.Schedule.Collar
import Purelib.Data.List.Map

/-! # Original phase and cut data at a single actual chart switch -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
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

set_option genInjectivity false in
/-- Retain the ordered classes and cut schedule on one literal original collar. -/
public structure CollarPhases (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) where
  /-- The phase classes of the exact original signed pair occurrences. -/
  classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)
  /-- The stored class bank is the original collar's phase sort. -/
  classes_eq : classes = change.orderPhases names collar
  /-- All adjacent cut results, including the actual unresolved gaps. -/
  schedule : PhaseSchedule classes
  /-- The retained requests were paid from the same original class bank. -/
  schedule_eq : schedule = phaseSchedule classes

/-- The stored phase bank preserves exactly the original collar's signed pair indices. -/
public theorem CollarPhases.indices {change : Transition firstCell nextCell} {names : change.RootNames}
    {collar : change.Collar} (phases : change.CollarPhases names collar) :
    List.Perm collar.indices ((phases.classes.groups.flatMap PhaseOrder.Group.members).map
      (fun item => item.1.val)) := by
  rw [phases.classes_eq]
  exact change.orderPhases_indices names collar

/-- Build the classes and schedule once for one original collar and one retained winding bank. -/
private def prepareCollar (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) : change.CollarPhases names collar :=
  let classes := change.orderPhases names collar
  ⟨classes, rfl, phaseSchedule classes, rfl⟩

set_option genInjectivity false in
/-- Phase transport on one original same-fibre affine chart switch.

All collars consume one bank of the actual restarted root names. Each
original block keeps its complete sorted classes and exact cut outcomes. -/
public structure Phases (change : Transition firstCell nextCell) where
  /-- The shared winding names on the original restarted owners of the chart switch. -/
  names : change.RootNames
  /-- The stored winding cache is built from the exact shared owners. -/
  names_eq : names = change.rootNames
  /-- The original collars with their exact phase and cut data in path order. -/
  collars : List ((collar : change.Collar) × change.CollarPhases names collar)
  /-- Reading the first components returns the ordered original collar list. -/
  collars_eq : collars.map Sigma.fst = change.collars

/-- Attach every actual original phase schedule to this exact switch in its original collar order. -/
public def preparePhases (change : Transition firstCell nextCell) : change.Phases := by
  let names := change.rootNames
  let entry (collar : change.Collar) : (kept : change.Collar) × change.CollarPhases names kept :=
    ⟨collar, change.prepareCollar names collar⟩
  refine ⟨names, rfl, change.collars.map entry, ?_⟩
  rw [Purelib.Data.List.Map.map_map]
  change change.collars.map id = change.collars
  exact Purelib.Data.List.Map.map_id _

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
