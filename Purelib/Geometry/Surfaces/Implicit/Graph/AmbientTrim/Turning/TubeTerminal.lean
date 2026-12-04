module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeComparison
-- The proof compares the exact weights and midpoint readings of the original indexed sum.
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Arc
-- The exact terminal enclosure agrees with the original retained arc allowance.
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Independently retained terminal clock schedules within the same original endpoint bracket -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains add_width mul mul_contains mul_width_le scale)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (point)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

set_option genInjectivity false in
/-- A forward terminal reading starts at the actual inside marker and stays in the original exit bracket. -/
public structure ContactTerminalSchedule (clockDepth rootDepth : Nat) where
  /-- The chosen terminal clock continuation. -/
  span : Bounds
  /-- The continuation joins the same original central clock. -/
  start : span.lower = piece.exitClock.lower
  /-- The far endpoint still belongs to the retained original crossing enclosure. -/
  within : span.Refines piece.exitClock
  /-- Each terminal index contains its actual original signed root bracket. -/
  samples : ContactDyadicSamples piece span clockDepth rootDepth
  /-- The retained right endpoint itself is certified by the same original pivot checker. -/
  finish : ContactFiberSample piece span.upper rootDepth

/-- The width allowance retains the full original endpoint uncertainty with the original sign range. -/
public def contactTerminalEnclosure (height : Sparse Rational 2) (grid : Quadrature) : Bounds :=
  let original := (contactTurningRange height piece grid cell.sample.box (fun _ inside => inside)).val
  mul ⟨0, piece.exitClock.width, piece.exitClock.width_nonneg⟩ original

/-- The separate terminal allowance is linear in the actual retained endpoint width. -/
public theorem contactTerminalEnclosure_width_le (height : Sparse Rational 2) (grid : Quadrature) :
    let range := (contactTurningRange height piece grid cell.sample.box (fun _ inside => inside)).val
    (contactTerminalEnclosure piece height grid).width ≤
      piece.exitClock.width * (range.width + range.magnitude) := by
  let range := (contactTurningRange height piece grid cell.sample.box (fun _ inside => inside)).val
  let width := piece.exitClock.width
  let timeWidth : Bounds := ⟨0, width, piece.exitClock.width_nonneg⟩
  have size : timeWidth.width = width := by
    change width - 0 = width
    ring1
  have magnitude : timeWidth.magnitude = width := by
    change max (-(0 : Rational)) width = width
    rw [show -(0 : Rational) = 0 by decide +kernel, Basic.max_eq_right piece.exitClock.width_nonneg]
  have paid := mul_width_le timeWidth range
  rw [size, magnitude] at paid
  exact paid.trans_eq (by ring1)

/-- The original arc and common-refinement readings use exactly the same terminal allowance. -/
public theorem contactArcTurningEnclosure_eq (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock) :
    contactArcTurningEnclosure piece height grid clock =
      add (scale (clock.span piece).width
        (contactTurningRange height piece grid cell.sample.box (fun _ inside => inside)).val)
        (contactTerminalEnclosure piece height grid) := (rfl)

/-- An actual retained original terminal signed reading pays the same common endpoint enclosure. -/
public theorem contactTerminalTurning_enclosed (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) {clockDepth rootDepth : Nat} (tail : ContactTerminalSchedule piece clockDepth rootDepth) :
    (contactTerminalEnclosure piece height grid).Contains
      (contactDyadicTurning piece height grid tail.span clockDepth rootDepth tail.samples) := by
  let domain := tail.span
  let range := (contactTurningRange height piece grid cell.sample.box (fun _ located => located)).val
  let mass (index : Fin (2 ^ clockDepth)) := (ClockCell.dyadicCell domain clockDepth index).signedLength
  let reading (index : Fin (2 ^ clockDepth)) := contactSampleTurning piece height grid (tail.samples index)
  have inside (index : Fin (2 ^ clockDepth)) : range.Contains (reading index) := by
    let time := (ClockCell.dyadicCell domain clockDepth index).start
    let part := ClockCell.dyadicPart domain clockDepth index
    have start : time = part.lower := by
      unfold time part
      rw [ClockCell.dyadicCell_eq_part]
    have refined := ClockCell.dyadicPart_refines domain clockDepth index
    have clockInside : (clock.fullSpan piece).Contains time := start.symm ▸
      ⟨clock.ordered.trans (tail.within.1.trans refined.1), part.valid.trans (refined.2.trans tail.within.2)⟩
    let observed := tail.samples index
    let tag := point piece time (midpoint observed.bracket.interval)
    have located : cell.sample.box.Contains tag := ContactPiece.Clock.point_inside piece clock clockInside
      ⟨observed.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans observed.within.2⟩
    unfold reading contactSampleTurning
    exact (contactTurningRange height piece grid cell.sample.box (fun _ member => member)).property _ located
  have nonnegative (index : Fin (2 ^ clockDepth)) : 0 ≤ mass index := by
    unfold mass
    rw [ClockCell.dyadicCell_signedLength]
    exact Bounds.width_nonneg _
  have lower := sumFin_le (fun index => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (inside index).1 (nonnegative index))
  have upper := sumFin_le (fun index => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (inside index).2 (nonnegative index))
  rw [sumFin_mul_right, ClockCell.sumFin_dyadicLength] at lower upper
  let timeWidth : Bounds := ⟨0, piece.exitClock.width, piece.exitClock.width_nonneg⟩
  have width : timeWidth.Contains domain.width :=
    ⟨domain.width_nonneg, Arithmetic.sub_le_sub_direct tail.within.2 tail.within.1⟩
  have left := (mul_contains timeWidth range width (show range.Contains range.lower from ⟨le_rfl, range.valid⟩)).1
  have right := (mul_contains timeWidth range width (show range.Contains range.upper from ⟨range.valid, le_rfl⟩)).2
  unfold contactDyadicTurning
  exact ⟨left.trans lower, upper.trans right⟩

set_option genInjectivity false in
/-- The directed arc retains independently sampled central and terminal terms on the same original clock. -/
public structure ContactArcSchedule (clock : piece.Clock) (clockDepth rootDepth terminalDepth terminalRoot : Nat) where
  /-- The same original central dyadic interval samples. -/
  central : ContactDyadicSamples piece (clock.span piece) clockDepth rootDepth
  /-- The original continuation inside the retained terminal interval, possibly of zero width. -/
  terminal : ContactTerminalSchedule piece terminalDepth terminalRoot

namespace ContactArcSchedule

variable {piece} {clock : piece.Clock} {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedule : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- Add the signed central and terminal observations on the same original contact arc. -/
@[expose] public def reading (height : Sparse Rational 2) (grid : Quadrature) : Rational :=
  contactDyadicTurning piece height grid (clock.span piece) clockDepth rootDepth schedule.central +
    contactDyadicTurning piece height grid schedule.terminal.span terminalDepth terminalRoot schedule.terminal.samples

end ContactArcSchedule

/-- The shared signed arc enclosure preserves the separately retained original terminal contribution. -/
public def contactArcScheduleEnclosure (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (base rootDepth : Nat) (tubes : ContactCentralTubes piece clock base rootDepth) : Bounds :=
  add (contactCentralTubeEnclosure piece height grid clock base rootDepth tubes)
    (contactTerminalEnclosure piece height grid)

/-- The actual joint width is paid by the shrinking original central allowance and the retained terminal width. -/
public theorem contactArcScheduleEnclosure_width_le (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (base rootDepth : Nat) (tubes : ContactCentralTubes piece clock base rootDepth) :
    (contactArcScheduleEnclosure piece height grid clock base rootDepth tubes).width ≤
      contactTubeCentralAllowance piece height grid clock base rootDepth +
        (contactTerminalEnclosure piece height grid).width := by
  rw [contactArcScheduleEnclosure, add_width]
  exact Arithmetic.add_le_add_right_direct
    (contactCentralTubeEnclosure_width_le piece height grid clock base rootDepth tubes) _

/-- A later original central and terminal schedule stays within the common signed allowance. -/
public theorem contactArcSchedule_enclosed (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (base extra rootDepth laterRoot : Nat) (later : rootDepth ≤ laterRoot)
    (tubes : ContactCentralTubes piece clock base rootDepth) {terminalDepth terminalRoot : Nat}
    (sampled : ContactArcSchedule piece clock (base + extra) laterRoot terminalDepth terminalRoot) :
    (contactArcScheduleEnclosure piece height grid clock base rootDepth tubes).Contains (sampled.reading height grid) :=
  add_contains _ _ (contactDyadicTurning_enclosed piece height grid clock base extra rootDepth laterRoot
    later tubes sampled.central) (contactTerminalTurning_enclosed piece height grid clock sampled.terminal)

end Purelib.Geometry.Surfaces.Implicit.Graph
