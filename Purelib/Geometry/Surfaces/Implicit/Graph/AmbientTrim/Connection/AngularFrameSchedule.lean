module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrame
-- The angular schedule uses these original sums and the same exact retained sample tag.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeComparison
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Tactic.Ring

/-! # Calibration over the original trimmed boundary's clock schedules -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left sumFin_sub sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}

/-- The calibration weights are the original clockwise or counterclockwise schedule's forward clock masses. -/
private theorem weight_nonneg (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    0 ≤ (ClockCell.dyadicCell span depth index).signedLength := by
  rw [ClockCell.dyadicCell_signedLength]
  exact Bounds.width_nonneg _

/-- Bound the error between two readings at all original finite indices. -/
public theorem sum_gap_le {count : Nat} (left right fee : Fin count → Rational)
    (paid : ∀ index, Fraction.abs (left index - right index) ≤ fee index) :
    Fraction.abs (sumFin left - sumFin right) ≤ sumFin fee := by
  have upper := sumFin_le (fun index => (Basic.le_max_left _ _).trans (paid index))
  have lower := sumFin_le (fun index => (Basic.le_max_right _ _).trans (paid index))
  rw [sumFin_sub] at upper
  rw [sumFin_neg, sumFin_sub] at lower
  exact Basic.max_le upper lower

variable (height : Sparse Rational 2) (grid : Quadrature)

/-- The original weighted angular samples read in their calibrated metric frame. -/
@[expose] public def framedDyadic (span : Bounds) (clockDepth rootDepth : Nat)
    (samples : ContactDyadicSamples piece span clockDepth rootDepth) : Rational :=
  sumFin fun index => (ClockCell.dyadicCell span clockDepth index).signedLength *
    contactClockFramedAngular piece height grid (samples index).midpointTag

/-- The original clock masses weight the pointwise calibration coefficients at the same samples. -/
private def frameCoefficient (span : Bounds) (within : span.Refines (clock.fullSpan piece))
    (clockDepth rootDepth : Nat) (samples : ContactDyadicSamples piece span clockDepth rootDepth) : Rational :=
  sumFin fun index => (ClockCell.dyadicCell span clockDepth index).signedLength *
    (contactClockFramedAngularPayment piece height grid (samples index).midpointTag
      (contactDyadicTag_inside within samples index)).val

attribute [local irreducible] contactFrameJet contactClockFramedAngular
  contactClockTurning contactClockConnection in
/-- Pay calibration of a retained dyadic span without resampling any root or changing its clock mass. -/
private theorem framedDyadic_paid (span : Bounds) (within : span.Refines (clock.fullSpan piece))
    (clockDepth rootDepth : Nat) (samples : ContactDyadicSamples piece span clockDepth rootDepth) :
    Fraction.abs (framedDyadic height grid span clockDepth rootDepth samples -
      contactDyadicAngular piece height grid span clockDepth rootDepth samples) ≤
        (1 / 2 : Rational) ^ grid.depth * frameCoefficient height grid span within clockDepth rootDepth samples := by
  let mass (index : Fin (2 ^ clockDepth)) := (ClockCell.dyadicCell span clockDepth index).signedLength
  let frame (index : Fin (2 ^ clockDepth)) := contactClockFramedAngular piece height grid (samples index).midpointTag
  let original (index : Fin (2 ^ clockDepth)) := contactSampleAngular piece height grid (samples index)
  let payment (index : Fin (2 ^ clockDepth)) :=
    contactClockFramedAngularPayment piece height grid (samples index).midpointTag
      (contactDyadicTag_inside within samples index)
  let scale : Rational := (1 / 2 : Rational) ^ grid.depth
  have paid (index : Fin (2 ^ clockDepth)) :
      Fraction.abs (mass index * frame index - mass index * original index) ≤
        scale * (mass index * (payment index).val) := by
    rw [show mass index * frame index - mass index * original index =
      mass index * (frame index - original index) by ring1, abs_mul_direct,
      abs_of_nonnegative (weight_nonneg span clockDepth index)]
    have rearrange : mass index * ((1 / 2 : Rational) ^ grid.depth * (payment index).val) =
        scale * (mass index * (payment index).val) := by
      dsimp only [scale]
      ring1
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (payment index).property.2
      (weight_nonneg span clockDepth index)).trans_eq rearrange
  have total := sum_gap_le (fun index => mass index * frame index) (fun index => mass index * original index) _ paid
  rw [sumFin_mul_left] at total
  exact total

namespace ContactArcSchedule

variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- The original central and terminal tags read in the calibrated frame, using their original directed masses. -/
@[expose] public def framedAngular : Rational :=
  framedDyadic height grid (clock.span piece) clockDepth rootDepth saved.central +
    framedDyadic height grid saved.terminal.span terminalDepth terminalRoot saved.terminal.samples

/-- The two schedule intervals contribute with their actual masses, including a stationary terminal continuation. -/
public def frameErrorCoefficient : Rational :=
  let central : (clock.span piece).Refines (clock.fullSpan piece) := ⟨le_rfl, piece.exitClock.valid⟩
  let terminal : saved.terminal.span.Refines (clock.fullSpan piece) :=
    ⟨clock.ordered.trans saved.terminal.within.1, saved.terminal.within.2⟩
  frameCoefficient height grid (clock.span piece) central clockDepth rootDepth saved.central +
    frameCoefficient height grid saved.terminal.span terminal terminalDepth terminalRoot saved.terminal.samples

/-- Compare the actual two original arc readings in their original and calibrated angular forms. -/
public theorem framedAngular_sub_le :
    Fraction.abs (saved.framedAngular height grid - saved.angularReading height grid) ≤
      (1 / 2 : Rational) ^ grid.depth * saved.frameErrorCoefficient height grid := by
  let span := clock.span piece
  let tail := saved.terminal.span
  let central : span.Refines (clock.fullSpan piece) := ⟨le_rfl, piece.exitClock.valid⟩
  let terminal : tail.Refines (clock.fullSpan piece) := ⟨clock.ordered.trans saved.terminal.within.1,
    saved.terminal.within.2⟩
  let first := framedDyadic height grid span clockDepth rootDepth saved.central
  let last := framedDyadic height grid tail terminalDepth terminalRoot saved.terminal.samples
  let originalFirst := contactDyadicAngular piece height grid span clockDepth rootDepth saved.central
  let originalLast := contactDyadicAngular piece height grid tail terminalDepth terminalRoot saved.terminal.samples
  change Fraction.abs ((first + last) - (originalFirst + originalLast)) ≤ _
  rw [show (first + last) - (originalFirst + originalLast) = (first - originalFirst) + (last - originalLast) by ring1]
  apply (abs_add_le_direct _ _).trans
  have paid := Arithmetic.add_le_add_direct
    (framedDyadic_paid height grid span central clockDepth rootDepth saved.central)
    (framedDyadic_paid height grid tail terminal terminalDepth terminalRoot saved.terminal.samples)
  unfold frameErrorCoefficient
  rw [mul_add]
  exact paid

end ContactArcSchedule

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (samples : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)

/-- The calibrated frame reads the original directed contact loop at its retained central and terminal tags. -/
@[expose] public def scheduleFramedAngular (grid : Quadrature) : Rational :=
  sumFin fun index => (samples index).framedAngular height grid

/-- Sum the calibration coefficients over the same original directed occurrence word. -/
public def scheduleFrameErrorCoefficient (grid : Quadrature) : Rational :=
  sumFin fun index => (samples index).frameErrorCoefficient height grid

/-- The original whole-loop angular reading pays the same weighted per-tag calibration rates. -/
public theorem scheduleFramedAngular_sub_le (grid : Quadrature) :
    Fraction.abs (scheduleFramedAngular samples grid - scheduleAngular grid cycle clocks samples) ≤
      (1 / 2 : Rational) ^ grid.depth * scheduleFrameErrorCoefficient samples grid := by
  unfold scheduleFramedAngular scheduleAngular scheduleFrameErrorCoefficient
  rw [← sumFin_mul_left]
  exact sum_gap_le _ _ _ (fun index => (samples index).framedAngular_sub_le height grid)

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
