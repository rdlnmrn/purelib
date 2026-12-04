module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Collar
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase
public import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.RootIsolation.FTA.Positive.Input

/-! # Algebraic phases on the literal original shared chart frame

All readings reuse the original restarted fibre and its original root
track. The row-major crossing keeps its exact event-table index and its
same root caches at both endpoint charts.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational.Box.Rotation (AlgebraicReading)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open Purelib.Riemann.RootContinuation
open Purelib.Data.Fin.Product
open Purelib.Data.Vector (DependentVector)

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

/-- A bank of certified original winding names on the exact restarted owners of the adjacent cells. -/
public abbrev RootNames (_change : Transition firstCell nextCell) :=
  DependentVector (fun index : Fin count =>
    CoherentRoot.CertifiedName (middleFibre.track (firstStep.target.atIndex index).val))

/-- Build each original root name once, using the common original fibre's positive degree. -/
public def rootNames (change : Transition firstCell nextCell) : change.RootNames :=
  DependentVector.ofFn (fun index =>
    CoherentRoot.certifiedName (middleFibre.track (firstStep.target.atIndex index).val)
      middleFibre.input.degreePositive)

/-- Attach the exact original algebraic sidecar to the corresponding retained winding cache. -/
@[expose] public def algebraicReading (change : Transition firstCell nextCell) (names : change.RootNames)
    (index : Fin count) : AlgebraicReading :=
  AlgebraicReading.ofRoot (names.get index) middleFibre.input.toPositive

/-- Every projected reading uses the same retained winding owner and original stage. -/
public theorem algebraicReading_sample (change : Transition firstCell nextCell) (names : change.RootNames)
    (index : Fin count) (stage : Nat) :
    (change.algebraicReading names index).sample stage = (names.get index).approximation.sample stage :=
  AlgebraicReading.ofRoot_sample (names.get index) middleFibre.input.toPositive stage

/-- One phase on a literal entry of the same retained pair table and original root bank. -/
public abbrev Phase (change : Transition firstCell nextCell) (names : change.RootNames)
    (pair : Fin (count * count)) :=
  (crossing : {value : Crossing firstChart.slope nextChart.slope
    (firstStep.target.atIndex (Code.left pair)).val.box (firstStep.target.atIndex (Code.right pair)).val.box //
    change.events.get pair = .crossing value}) ×
      crossing.val.Phase (change.algebraicReading names (Code.left pair))
        (change.algebraicReading names (Code.right pair))

/-- Read the literal indexed crossing phase using the saved original winding names.

The same pair index can be selected from a sorted collar's occurrence
list. A diagonal, reverse orientation or unchanged pair has no phase.
-/
public def phaseAt? (change : Transition firstCell nextCell) (names : change.RootNames)
    (pair : Fin (count * count)) : Option (change.Phase names pair) :=
  match found : change.events.get pair with
  | .crossing crossing =>
      let phase := crossing.phase (change.algebraicReading names (Code.left pair))
        (change.algebraicReading names (Code.right pair))
        (fun stage => (change.algebraicReading_sample names (Code.left pair) stage).symm ▸
          (names.get (Code.left pair)).sample_inside stage)
        (fun stage => (change.algebraicReading_sample names (Code.right pair) stage).symm ▸
          (names.get (Code.right pair)).sample_inside stage)
      some ⟨⟨crossing, found⟩, phase⟩
  | _ => none

/-- Every occurrence listed by the actual collar reads a retained crossing phase. -/
public theorem phaseAt?_present (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) {pair : Fin (count * count)} (active : pair ∈ collar.indices) :
    change.phaseAt? names pair ≠ none := by
  obtain ⟨crossing, found⟩ := collar.crossing_of_mem active
  unfold phaseAt?
  split
  · exact Option.some_ne_none _
  · rename_i missed
    exact (missed crossing found).elim

/-- Each retained crossing phase belongs to the original collar reporting that indexed crossing. -/
public theorem phase_in_collar (change : Transition firstCell nextCell) (names : change.RootNames)
    {pair : Fin (count * count)} (phase : change.Phase names pair) (collar : change.Collar)
    (active : pair ∈ collar.indices) (stage : Nat) :
    collar.interval.lower < (phase.2.source.sample stage).re ∧
      (phase.2.source.sample stage).re < collar.interval.upper := by
  have window := phase.2.window stage
  have paid := (collar.mem_indices phase.1.property).mp active
  exact ⟨paid.1.trans_le window.1, window.2.trans_lt paid.2⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
