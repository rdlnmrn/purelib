module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Cell
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Radius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Automatic separating charts on uniformly narrow original root steps

The same coefficient-derived uniqueness scale separates the exact initial
and restarted frames. The selected chart uses that scale as its distance
floor and its actual finite slope bound controls the two outward movement
allowances. Every retained step at the paid radius admits this chart.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

/-- The width and common distance floor of the exact original owner frame. -/
public structure RootStepBudget.Family.ProjectionBounds {budget : RootStepBudget bounds}
    {parameter : Rational} {count : Nat} (frame : budget.Family parameter count) (scale : Rational) : Prop where
  /-- Each literal owner has both side lengths at most twice the actual radius. -/
  widths : ∀ index : Fin count,
    (frame.atIndex index).val.box.widthX ≤ 2 * budget.radius ∧
      (frame.atIndex index).val.box.widthY ≤ 2 * budget.radius
  /-- Every pair of actual readings from distinct original owners pays the uniform squared distance. -/
  distance : ∀ left right : Fin count, left ≠ right → ∀ {leftPoint rightPoint : Canonical},
    (frame.atIndex left).val.box.Contains leftPoint → (frame.atIndex right).val.box.Contains rightPoint →
      scale ^ 2 ≤ normSq (leftPoint - rightPoint)

/-- The original initial isolation and retained restarts supply the uniform source projection bounds. -/
public theorem RootSeed.projectionBounds (baseline : RootStepBudget bounds) {parameter : Rational}
    {ambient : Box} {count : Nat} {inside : interval.Contains parameter}
    {output : Exact.Basic.Output (data.polynomialAt parameter) ambient count}
    (seed : RootSeed (baseline.forProjection count) inside output)
    (degreePositive : 0 < (data.polynomialAt parameter).natDegree) :
    seed.owners.ProjectionBounds baseline.radius := by
  constructor
  · intro index
    rw [seed.owners_box index]
    exact ⟨(seed.entries.get index).owner_widths.1.le, (seed.entries.get index).owner_widths.2.le⟩
  · intro left right different leftPoint rightPoint leftInside rightInside
    have takeLeft := Eq.mp (congrArg (fun box : Box => box.Contains leftPoint) (seed.owners_box left)) leftInside
    have takeRight := Eq.mp (congrArg (fun box : Box => box.Contains rightPoint) (seed.owners_box right)) rightInside
    exact (seed.entries.get left).ownersDistanceLower (seed.entries.get right) baseline degreePositive
      (output.trackAt_pairwiseSeparated left right different) (baseline.forProjection_distance count) takeLeft takeRight

/-- The literal restarted target frame supplies the same uniform projection bounds for its next step. -/
public theorem RootFamilyStep.targetProjectionBounds (baseline : RootStepBudget bounds) {start finish : Rational}
    {count : Nat} {source : (baseline.forProjection count).Family start count}
    {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep (baseline.forProjection count) source fibre finishInside) :
    step.target.ProjectionBounds baseline.radius := by
  constructor
  · intro index
    rw [step.target_box index]
    exact ⟨(step.entries.get index).restarted.owner_widths.1.le,
      (step.entries.get index).restarted.owner_widths.2.le⟩
  · intro left right different leftPoint rightPoint leftInside rightInside
    have initialBox (index : Fin count) :
        (fibre.restartTrack (step.entries.get index).bridge.rightOwner).initial.box = (source.atIndex index).val.box :=
      (fibre.restartTrack_initialBox _).trans (step.entries.get index).bridgeBox
    have apart := Eq.mpr (congrArg₂ Box.Separated (initialBox left) (initialBox right)) (source.separated different)
    have takeLeft := Eq.mp (congrArg (fun box : Box => box.Contains leftPoint) (step.target_box left)) leftInside
    have takeRight := Eq.mp (congrArg (fun box : Box => box.Contains rightPoint) (step.target_box right)) rightInside
    exact (step.entries.get left).restarted.ownersDistanceLower (step.entries.get right).restarted baseline
      fibre.input.degreePositive apart (baseline.forProjection_distance count) takeLeft takeRight

/-- A nonnegative bounded slope increases the common side-width bound by at most one plus the slope ceiling. -/
private theorem projectedWidth_le (box : Box) {slope limit width : Rational}
    (nonnegative : 0 ≤ slope) (slopeBound : slope ≤ limit)
    (widths : box.widthX ≤ width ∧ box.widthY ≤ width) :
    (Box.Rotation.realBounds slope box).width ≤ width * (1 + limit) := by
  change (Box.Rotation.enclosure slope box).widthX ≤ _
  rw [Projection.realWidth_eq box nonnegative]
  exact (Arithmetic.add_le_add_direct widths.1
    (Arithmetic.mul_le_mul_direct slopeBound widths.2 box.widthY_nonneg (nonnegative.trans slopeBound))).trans_eq
      (by ring1)

namespace RootFamilyStep.ProjectionCell

/-- The uniform restart radius pays every actual projection gap at the same two original endpoint frames.

The chart uses the uniform same-fibre root distance and the original bound
on its computed slope. The source and target boxes from the actual
retained step have the corresponding paid widths. All outward movements
therefore fit the chart's common margin.
-/
public theorem paidOfUniformRadius (baseline : RootStepBudget bounds) {start finish : Rational} {count : Nat}
    {source : (baseline.forProjection count).Family start count} {sourceFibre : RootFibre data start}
    {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    {step : RootFamilyStep (baseline.forProjection count) source fibre finishInside}
    {chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)}
    (cell : ProjectionCell step chart) (sourceBounds : source.ProjectionBounds baseline.radius)
    (slopeNonnegative : 0 ≤ chart.slope) (slopeBound : chart.slope ≤ ((count * count : Nat) : Rational))
    (margin : chart.margin = (1 / 2 : Rational) * Rotation.separationAccuracy count baseline.radius) :
    ∀ pair, cell.PairPaid pair := by
  let r := (baseline.forProjection count).radius
  let limit : Rational := ((count * count : Nat) : Rational)
  let width := (2 * r) * (1 + limit)
  have allowances (index : Fin count) :
      cell.lowerAllowance index ≤ width + width ∧ cell.upperAllowance index ≤ width + width := by
    let original := Box.Rotation.realBounds chart.slope (source.atIndex index).val.box
    let target := Box.Rotation.realBounds chart.slope (step.entries.get index).restarted.owner.val.box
    have sourceWidth : original.width ≤ width :=
      projectedWidth_le _ slopeNonnegative slopeBound (sourceBounds.widths index)
    have shape := (step.entries.get index).restarted.owner_widths
    have targetWidth : target.width ≤ width :=
      projectedWidth_le _ slopeNonnegative slopeBound ⟨shape.1.le, shape.2.le⟩
    have inside := cell.sample_refines_source index
    have lower : (cell.sample index).lower - original.lower ≤ original.width :=
      Arithmetic.sub_le_sub_right_direct ((cell.sample index).valid.trans inside.2) _
    have upper : original.upper - (cell.sample index).upper ≤ original.width :=
      Arithmetic.sub_le_sub_left_direct (inside.1.trans (cell.sample index).valid) _
    have bounded := cell.allowances_le index
    exact ⟨bounded.1.trans (Arithmetic.add_le_add_direct (lower.trans sourceWidth) targetWidth),
      bounded.2.trans (Arithmetic.add_le_add_direct (upper.trans sourceWidth) targetWidth)⟩
  intro pair
  apply cell.paid_of_margin pair
  calc
    cell.upperAllowance (Code.left pair) + cell.lowerAllowance (Code.right pair) ≤
        (width + width) + (width + width) :=
      Arithmetic.add_le_add_direct (allowances (Code.left pair)).2 (allowances (Code.right pair)).1
    _ = RootStepBudget.projectedPairWidthFactor count * r := by
      unfold width RootStepBudget.projectedPairWidthFactor
      change _ = 8 * (1 + limit) * r
      ring1
    _ ≤ chart.margin := (baseline.forProjection_pairWidth count).trans_eq margin.symm

end RootFamilyStep.ProjectionCell

/-- Compute a separating chart and its complete payment on the exact original retained moving step.

The original source track refines its own owner box to the common request.
The selected chart and all enclosing readings are retained once, with
payment for every pair determined from the computed original radius.
-/
public def RootFamilyStep.prepareProjection (baseline : RootStepBudget bounds) {start finish : Rational}
    {count : Nat} {source : (baseline.forProjection count).Family start count}
    {fibre : RootFibre data finish} {finishInside : interval.Contains finish}
    (step : RootFamilyStep (baseline.forProjection count) source fibre finishInside)
    (sourceFibre : RootFibre data start) (sourceBounds : source.ProjectionBounds baseline.radius) :
    (chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)) ×
      {cell : ProjectionCell step chart // ∀ pair, cell.PairPaid pair} := by
  let tracks := fun index : Fin count => sourceFibre.track (source.atIndex index).val
  have floor (left right : Fin count) (different : left ≠ right) {leftPoint rightPoint : Canonical}
      (leftInside : (tracks left).initial.box.Contains leftPoint)
      (rightInside : (tracks right).initial.box.Contains rightPoint) :
      baseline.radius ^ 2 ≤ normSq (leftPoint - rightPoint) := by
    have takeLeft := Eq.mp (congrArg (fun box : Box => box.Contains leftPoint)
      (sourceFibre.track_initialBox (source.atIndex left).val)) leftInside
    have takeRight := Eq.mp (congrArg (fun box : Box => box.Contains rightPoint)
      (sourceFibre.track_initialBox (source.atIndex right).val)) rightInside
    exact sourceBounds.distance left right different takeLeft takeRight
  let selected := Projection.Selection.ofTracksWithFloor tracks baseline.radius baseline.radiusPositive floor
  let cell := ProjectionCell.build step selected.val
  exact ⟨selected.val, ⟨cell, cell.paidOfUniformRadius baseline sourceBounds selected.property.1
    selected.property.2.1 selected.property.2.2⟩⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
