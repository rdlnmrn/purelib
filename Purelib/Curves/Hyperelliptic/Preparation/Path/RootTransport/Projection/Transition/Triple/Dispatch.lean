module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Triple.Phase
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Inspection

/-! # Dispatch the original simultaneous classes of a paid collar

An actual sorted class is either a whole three-owner triangle or has a
typed cardinality or incidence obstruction. A recognized class uses the
same root readings and original signs, and the actual outside-pair check
decides whether its localized Artin comparison is paid.
-/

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

/-- The retained phase ordering of the literal original collar occurrences. -/
public abbrev CollarClasses (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :=
  PhaseOrder.Sorted (fun occurrence : change.Occurrence names collar => occurrence.2.2.source)
    (change.occurrences names collar)

/-- The original whole class fails shape inspection or keeps its geometric resolution and quiet result. -/
public abbrev ClassTripleOutcome (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (phaseClass : change.PhaseClass names collar) :=
  Sum
    (PhaseOrder.Group.Triangle.Rejected (count := count) (fun entry : change.Occurrence names collar =>
      entry.1.val) phaseClass)
    ((shape : PhaseOrder.Group.Triangle.Whole (count := count) (fun entry : change.Occurrence names collar =>
        entry.1.val) phaseClass) ×
      (resolution : PhaseTriangle.Resolution (change := change) (names := names) (collar := collar)
        (phaseClass := phaseClass) shape.triangle) × resolution.located.Comparison)

/-- Inspect one retained class and execute its actual three-root resolution and collar check if recognized. -/
private def resolveClass (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (phaseClass : change.PhaseClass names collar) :
    change.ClassTripleOutcome names collar phaseClass :=
  match PhaseOrder.Group.Triangle.inspect (count := count) (fun entry : change.Occurrence names collar =>
      entry.1.val) phaseClass with
  | .inl rejected => .inl rejected
  | .inr shape =>
    let triangle : change.PhaseTriangle names collar phaseClass := shape.triangle
    let resolution := triangle.resolve
    .inr ⟨shape, resolution, resolution.located.compare⟩

/-- A dispatch retains exactly the selected original class and its supported or unresolved outcome. -/
public abbrev ClassTriple (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (classes : change.CollarClasses names collar)
    (index : Fin classes.groups.length) :=
  (retained : {phaseClass : change.PhaseClass names collar // phaseClass = classes.groups.get index}) ×
    change.ClassTripleOutcome names collar retained.val

/-- Dispatch a literal entry of the already computed phase-class bank, preserving every original occurrence.

A wrong class size or failed incidence stays attached to the actual class.
A recognized triangle retains its geometric resolution and the original
quiet check, including any outside pair whose required order fails.
-/
public def dispatchTriple (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (classes : change.CollarClasses names collar)
    (index : Fin classes.groups.length) : change.ClassTriple names collar classes index :=
  let phaseClass := classes.groups.get index
  ⟨⟨phaseClass, rfl⟩, change.resolveClass names collar phaseClass⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
