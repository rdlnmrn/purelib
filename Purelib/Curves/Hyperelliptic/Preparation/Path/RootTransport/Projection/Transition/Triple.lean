module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Frame

/-! # Actual triple-tie resolution at an adjacent affine chart boundary

The common endpoint is the original restarted frame. The triple reads its
three original owner indices and events from that same transition. The
finite quiet-pair check decides whether the other strands leave its local
Artin comparison isolated.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational.Box.Rotation (Before realBounds interpolate)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange (FrameTriple)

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

/-- A triple on the two exact original charts and the literal original restarted frame at their join. -/
public abbrev Triple (change : Transition firstCell nextCell) (left center right : Fin count) :=
  FrameTriple (fun index => (firstStep.target.atIndex index).val.box)
    firstChart.slope nextChart.slope change.events left center right

/-- Read the original three indexed events at an actual triple tie of contained root readings. -/
public def triple (change : Transition firstCell nextCell) {left center right : Fin count} {parameter : Rational}
    (leftCenter : Before firstChart.slope (firstStep.target.atIndex left).val.box
      (firstStep.target.atIndex center).val.box)
    (centerRight : Before firstChart.slope (firstStep.target.atIndex center).val.box
      (firstStep.target.atIndex right).val.box)
    (unit : 0 ≤ parameter ∧ parameter ≤ 1)
    (a : {point : Canonical // (firstStep.target.atIndex left).val.box.Contains point})
    (b : {point : Canonical // (firstStep.target.atIndex center).val.box.Contains point})
    (c : {point : Canonical // (firstStep.target.atIndex right).val.box.Contains point})
    (room : (firstStep.target.atIndex center).val.box.xLower < b.val.re ∧
      b.val.re < (firstStep.target.atIndex center).val.box.xUpper)
    (leftTie : (rotate (interpolate firstChart.slope nextChart.slope parameter) a.val).re =
      (rotate (interpolate firstChart.slope nextChart.slope parameter) b.val).re)
    (rightTie : (rotate (interpolate firstChart.slope nextChart.slope parameter) b.val).re =
      (rotate (interpolate firstChart.slope nextChart.slope parameter) c.val).re) :
    change.Triple left center right :=
  let middleProjection := realBounds firstChart.slope (firstStep.target.atIndex center).val.box
  let leftRight := leftCenter.trans (middleProjection.valid.trans_lt centerRight)
  FrameTriple.ofReadings change.events leftCenter leftRight centerRight unit a b c room leftTie rightTie

/-- Check every original pair with an outside index for a possible additional crossing.

The invalid case retains its literal ordered pair index and failed
comparison. A successful check certifies the original two chart orders.
-/
public def checkTriple (change : Transition firstCell nextCell) {left center right : Fin count}
    (_triple : change.Triple left center right) :
    Purelib.Data.Fin.Check (FrameTriple.Quiet (fun index => (firstStep.target.atIndex index).val.box)
      firstChart.slope nextChart.slope left center right) :=
  FrameTriple.checkQuiet (fun index => (firstStep.target.atIndex index).val.box)
    firstChart.slope nextChart.slope left center right

/-- Admit the two actual local Artin resolutions using the successful finite quiet check. -/
public theorem triple_isolated (change : Transition firstCell nextCell) {left center right : Fin count}
    (triple : change.Triple left center right)
    (checked : ∀ pair, FrameTriple.Quiet (fun index => (firstStep.target.atIndex index).val.box)
      firstChart.slope nextChart.slope left center right pair) :
    triple.Isolated :=
  ⟨change.orders, checked⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
