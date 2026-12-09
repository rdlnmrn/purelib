module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Leg
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # The original chart directions at a hinge between affine legs -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational
open Box.Rotation (Before realBounds)
open Box.Refinement
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Progressive.Braid.Projected

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}

/-- A retained chart slope with the strict projected order on the exact original endpoint family. -/
public abbrev RootStepBudget.Family.EndpointChart {parameter : Rational} (frame : budget.Family parameter count) :=
  {slope : Rational // ∀ left right : Fin count, left ≠ right →
    Before slope (frame.val.owner left).box (frame.val.owner right).box ∨
    Before slope (frame.val.owner right).box (frame.val.owner left).box}

namespace RootFamilyStep.ProjectionCell

open Purelib.RootIsolation.Track

variable {start finish : Rational} {source : budget.Family start count} {sourceFibre : RootFibre data start}
  {targetFibre : RootFibre data finish} {inside : interval.Contains finish}
  {step : RootFamilyStep budget source targetFibre inside}
  {chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)}

/-- Read the first original chart and its paid order at the exact source owners. -/
public def sourceChart (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair) :
    source.EndpointChart := by
  have before {left right : Fin count} (ordered : (cell.sample left).upper < (cell.sample right).lower) :
      Before chart.slope (source.val.owner left).box (source.val.owner right).box := by
    rw [← source.atIndex_owner left, ← source.atIndex_owner right]
    exact cell.source_before paid ordered
  exact ⟨chart.slope, fun _ _ different => (cell.sample_order different).imp before before⟩

/-- Read the last original chart and its paid order at the exact restarted target owners. -/
public def targetChart (cell : ProjectionCell step chart) (paid : ∀ pair, cell.PairPaid pair) :
    step.target.EndpointChart := by
  have before {left right : Fin count} (ordered : (cell.sample left).upper < (cell.sample right).lower) :
      Before chart.slope (step.target.val.owner left).box (step.target.val.owner right).box := by
    rw [← step.target.atIndex_owner left, ← step.target.atIndex_owner right, step.target_box left,
      step.target_box right]
    exact cell.target_before paid ordered
  exact ⟨chart.slope, fun _ _ different => (cell.sample_order different).imp before before⟩

end RootFamilyStep.ProjectionCell

namespace RootFamilyTrace.Projected

variable {start finish : Rational} {parts : List Partition.Interval}
  {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
  {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start}

/-- Read the actual initial paid chart of a nonempty projected trace. -/
public def firstChart (charts : Projected budget count trace fibre) : Option source.EndpointChart :=
  match charts with
  | .nil _ => none
  | .cons _ proj _ => some (proj.cell.sourceChart proj.payment)

/-- Read the last paid chart, keeping the incoming chart if there are no later cells. -/
private def lastFrom {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start}
    (charts : Projected budget count trace fibre) (incoming : source.EndpointChart) :
    trace.terminal.EndpointChart :=
  match charts with
  | .nil _ => Eq.mpr (congrArg (fun frame => frame.EndpointChart) (RootFamilyTrace.terminal_nil source)) incoming
  | .cons (startInside := startInside) (paid := paidStep) (step := step) (rest := rest) _ proj tail =>
    have terminalEq := RootFamilyTrace.terminal_cons (startInside := startInside) (paid := paidStep) step rest
    Eq.mpr (congrArg (fun frame : budget.Family finish count => frame.EndpointChart) terminalEq)
      (lastFrom tail (proj.cell.targetChart proj.payment))

/-- Read the last original paid chart at the literal terminal family. -/
public def lastChart (charts : Projected budget count trace fibre) : Option trace.terminal.EndpointChart :=
  match charts with
  | .nil _ => none
  | .cons (startInside := startInside) (paid := paidStep) (step := step) (rest := rest) _ proj tail =>
    have terminalEq := RootFamilyTrace.terminal_cons (startInside := startInside) (paid := paidStep) step rest
    some (Eq.mpr (congrArg (fun frame : budget.Family finish count => frame.EndpointChart) terminalEq)
      (lastFrom tail (proj.cell.targetChart proj.payment)))

/-- A retained nonempty cell trace has its original first chart. -/
public theorem firstChart_present (charts : Projected budget count trace fibre) (nonempty : parts ≠ []) :
    charts.firstChart ≠ none := by
  cases charts with
  | nil _ => exact (nonempty rfl).elim
  | cons _ _ _ =>
    unfold firstChart
    exact Option.some_ne_none _

/-- A retained nonempty cell trace has its original last chart. -/
public theorem lastChart_present (charts : Projected budget count trace fibre) (nonempty : parts ≠ []) :
    charts.lastChart ≠ none := by
  cases charts with
  | nil _ => exact (nonempty rfl).elim
  | cons _ _ _ =>
    unfold lastChart
    exact Option.some_ne_none _

end RootFamilyTrace.Projected

namespace RootHinge

/-- Rotation's real interval refines the outer real interval when the original boxes refine. -/
private theorem realBounds_refines (slope : Rational) {inner outer : Box} (within : inner.Refines outer) :
    (realBounds slope outer).lower ≤ (realBounds slope inner).lower ∧
      (realBounds slope inner).upper ≤ (realBounds slope outer).upper := by
  have low := Interval.Arithmetic.scale_contains slope (Box.Intervals.verticalInterval outer)
    (value := inner.yLower) ⟨within.2.2.1, inner.y_valid.trans within.2.2.2⟩
  have high := Interval.Arithmetic.scale_contains slope (Box.Intervals.verticalInterval outer)
    (value := inner.yUpper) ⟨within.2.2.1.trans inner.y_valid, within.2.2.2⟩
  exact ⟨Arithmetic.add_le_add_direct within.1 (Fraction.Order.Basic.le_min low.1 high.1),
    Arithmetic.add_le_add_direct within.2.1 (Fraction.Order.Basic.max_le low.2 high.2)⟩

/-- A strict order remains strict when both of its original boxes are refined. -/
private theorem before_refines {slope : Rational} {left right innerLeft innerRight : Box}
    (before : Before slope left right) (leftFits : innerLeft.Refines left)
    (rightFits : innerRight.Refines right) : Before slope innerLeft innerRight :=
  (realBounds_refines slope leftFits).2.trans_lt (before.trans_le (realBounds_refines slope rightFits).1)

variable {polynomial : CoefficientPolynomial} {source : OwnerFamily polynomial count}
  {start : Rational} {same : polynomial = data.polynomialAt start}
  {fibre : RootFibre data start} {inside : interval.Contains start}

/-- Read both original chart orders at the common refined boxes of two adjacent affine legs.

Both slopes are read from the actual original chart endpoints. The
common winding-one boxes inherit those two strict orders at the original finite root labels.
-/
public theorem directionOrders (hinge : RootHinge source same fibre budget inside)
    (firstSlope : Rational)
    (first : ∀ left right : Fin count, left ≠ right →
      Before firstSlope (source.owner left).box (source.owner right).box ∨
      Before firstSlope (source.owner right).box (source.owner left).box)
    (next : hinge.target.EndpointChart) :
    DirectionChange.Orders hinge.commonBox firstSlope next.val :=
  {
      firstOrder := fun left right different =>
        (first left right different).imp
          (fun before => before_refines before (StrictInterior.refines (hinge.commonBox_strict_source left))
            (StrictInterior.refines (hinge.commonBox_strict_source right)))
          (fun before => before_refines before (StrictInterior.refines (hinge.commonBox_strict_source right))
            (StrictInterior.refines (hinge.commonBox_strict_source left)))
      lastOrder := fun left right different =>
        let fits (index : Fin count) : (hinge.commonBox index).Refines (hinge.target.val.owner index).box :=
          Eq.mp (congrArg (fun owner => (hinge.commonBox index).Refines owner.box)
            (hinge.target.atIndex_owner index)) (StrictInterior.refines (hinge.commonBox_strict_target index))
        (next.property left right different).imp
          (fun before => before_refines before (fits left) (fits right))
          (fun before => before_refines before (fits right) (fits left)) }

/-- Classify every original pair at the two exact shared-root chart orders. -/
public def changeDirection (hinge : RootHinge source same fibre budget inside)
    (firstSlope : Rational)
    (first : ∀ left right : Fin count, left ≠ right →
      Before firstSlope (source.owner left).box (source.owner right).box ∨
      Before firstSlope (source.owner right).box (source.owner left).box)
    (next : hinge.target.EndpointChart) :
    DirectionChange.Events hinge.commonBox firstSlope next.val :=
  DirectionChange.prepare (hinge.directionOrders firstSlope first next)

variable {nextOrigin nextDirection : Canonical} {nextInterval : Interval.Bounds}
  {next : Prepared family nextOrigin nextDirection nextInterval}
  {previousFibre : RootFibre data interval.upper}
  {owners : OwnerFamily (data.polynomialAt interval.upper) count}
  {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}

/-- Read the preceding chart and the literal next first chart on the common hinge boxes. -/
public def Leg.ordersFrom (leg : Leg previousFibre owners meeting next)
    (firstSlope : Rational)
    (first : ∀ left right : Fin count, left ≠ right →
      Before firstSlope (owners.owner left).box (owners.owner right).box ∨
      Before firstSlope (owners.owner right).box (owners.owner left).box) :
    Option ((lastSlope : Rational) × PLift (DirectionChange.Orders leg.hinge.commonBox firstSlope lastSlope)) :=
  match leg.charts.firstChart with
  | none => none
  | some last => some ⟨last.val, ⟨leg.hinge.directionOrders firstSlope first last⟩⟩

/-- Classify the original pair events from the two retained endpoint chart orders. -/
public def Leg.changeFrom (leg : Leg previousFibre owners meeting next)
    (firstSlope : Rational)
    (first : ∀ left right : Fin count, left ≠ right →
      Before firstSlope (owners.owner left).box (owners.owner right).box ∨
      Before firstSlope (owners.owner right).box (owners.owner left).box) :
    Option ((lastSlope : Rational) × DirectionChange.Events leg.hinge.commonBox firstSlope lastSlope) :=
  (leg.ordersFrom firstSlope first).map (fun found => ⟨found.1, DirectionChange.prepare found.2.down⟩)

end RootHinge

namespace RootContinuation

variable {nextOrigin nextDirection : Canonical} {nextInterval : Interval.Bounds}
  {next : Prepared family nextOrigin nextDirection nextInterval}
  {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}

/-- Read the two original paid chart orders on the actual common hinge frame. -/
public def ordersTo (first : data.RootContinuation)
    (charts : RootFamilyTrace.Projected first.budget (data.polynomialAt interval.lower).natDegree
      first.trace first.initialFibre)
    (leg : RootHinge.Leg first.terminalFibre first.terminal.val meeting next) :
    Option ((firstSlope : Rational) × (lastSlope : Rational) ×
      PLift (DirectionChange.Orders leg.hinge.commonBox firstSlope lastSlope)) :=
  match charts.lastChart with
  | none => none
  | some previous =>
    let ordered left right different := Eq.mpr
      (congrArg (fun frame : first.budget.Family interval.upper (data.polynomialAt interval.lower).natDegree =>
        Before previous.val (frame.val.owner left).box (frame.val.owner right).box ∨
          Before previous.val (frame.val.owner right).box (frame.val.owner left).box) first.terminal_trace)
      (previous.property left right different)
    (leg.ordersFrom previous.val ordered).map (fun next => ⟨previous.val, next⟩)

/-- Compute the actual direction switch between the last paid chart of the first leg and the first of the next leg.

The comparison concerns the same original finite labels. Both original
owner families and their strict common winding refinements remain in
the input legs. An empty trace has no chart switch.
-/
public def changeTo (first : data.RootContinuation)
    (charts : RootFamilyTrace.Projected first.budget (data.polynomialAt interval.lower).natDegree
      first.trace first.initialFibre)
    (leg : RootHinge.Leg first.terminalFibre first.terminal.val meeting next) :
    Option ((firstSlope : Rational) × (lastSlope : Rational) ×
      DirectionChange.Events leg.hinge.commonBox firstSlope lastSlope) :=
  (first.ordersTo charts leg).map (fun found => ⟨found.1, found.2.1, DirectionChange.prepare found.2.2.down⟩)

/-- The original event table classifies exactly the retained endpoint chart orders. -/
public theorem changeTo_eq (first : data.RootContinuation)
    (charts : RootFamilyTrace.Projected first.budget (data.polynomialAt interval.lower).natDegree
      first.trace first.initialFibre)
    (leg : RootHinge.Leg first.terminalFibre first.terminal.val meeting next) :
    first.changeTo charts leg = (first.ordersTo charts leg).map
      (fun found => ⟨found.1, found.2.1, DirectionChange.prepare found.2.2.down⟩) := by
  unfold changeTo
  rfl

end RootContinuation

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
