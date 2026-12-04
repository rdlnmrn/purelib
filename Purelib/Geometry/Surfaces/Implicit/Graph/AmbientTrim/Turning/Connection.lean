module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Comparison
-- Read the existing directed clock masses and sampled term, including the original terminal tag.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeComparison
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeTerminal
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period
public import Purelib.Geometry.Plane.RationalForm
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # The Green connection on the same retained original contact samples -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_mul_right sum_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Curvature (Expressions)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density (periodConnection periodConnection_value)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityKernel)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (height : Sparse Rational 2) (grid : Quadrature)

/-- The first-axis metric connection along the original directed contact clock in full-turn units. -/
@[expose] public def contactClockConnection (tag : Canonical) : Rational :=
  let atPoint : Point Rational := ⟨tag.re, tag.im⟩
  let direction := levelVelocity level atPoint
  let form := (polynomialMetric height).formAt atPoint
  (grid.density form.determinant * (((polynomialConnection height).along atPoint direction).c / form.matrix.a) /
    contactClockSpeed piece tag) / grid.fullTurnDenominator

/-- The contact connection is the same weighted rational one-form used by the original Green exterior.

The retained period cells integrate the original connection slices. The
original level velocity is contracted before the positive local clock
rescaling and the same whole-turn normalization used in the area density.
-/
public theorem contactClockConnection_eq_period (tag : Canonical) :
    let atPoint : Point Rational := ⟨tag.re, tag.im⟩
    let direction := levelVelocity level atPoint
    let curvature := Expressions.ofConnection (polynomialConnection height)
    contactClockConnection piece height grid tag =
      (ClockCell.taggedReading grid.cells (fun time => RationalForm.value (periodConnection curvature time)
        atPoint direction) / contactClockSpeed piece tag) / grid.fullTurnDenominator := by
  let atPoint : Point Rational := ⟨tag.re, tag.im⟩
  let direction := levelVelocity level atPoint
  let curvature := Expressions.ofConnection (polynomialConnection height)
  let form := (polynomialMetric height).formAt atPoint
  let firstAxis := ((polynomialConnection height).along atPoint direction).c / form.matrix.a
  have terms : ClockCell.taggedReading grid.cells (fun time => RationalForm.value (periodConnection curvature time)
      atPoint direction) = grid.density form.determinant * firstAxis := by
    rw [grid.density_eq_tagged]
    unfold ClockCell.taggedReading
    rw [← sum_mul_right]
    apply sum_congr
    intro interval _
    change interval.signedLength * RationalForm.value (periodConnection curvature interval.start) atPoint direction = _
    rw [periodConnection_value curvature interval.start atPoint (polynomialMetric_admitted height atPoint) direction]
    change _ * (densityKernel form.determinant interval.start * firstAxis) = _
    ring1
  change _ = (ClockCell.taggedReading grid.cells (fun time => RationalForm.value (periodConnection curvature time)
    atPoint direction) / contactClockSpeed piece tag) / grid.fullTurnDenominator
  rw [terms]
  rfl

/-- Observe the same first-axis connection at the exact retained original finite root tag. -/
@[expose] public def contactSampleConnection {time : Rational} {rootDepth : Nat}
    (sample : ContactFiberSample piece time rootDepth) : Rational :=
  contactClockConnection piece height grid sample.midpointTag

/-- The signed connection reading uses the original clock cells and their already retained root tags. -/
@[expose] public def contactDyadicConnection (span : Bounds) (clockDepth rootDepth : Nat)
    (samples : ContactDyadicSamples piece span clockDepth rootDepth) : Rational :=
  sumFin fun index => (ClockCell.dyadicCell span clockDepth index).signedLength *
    contactSampleConnection piece height grid (samples index)

/-- The original rate after removing the Green connection from the same sampled geodesic term. -/
@[expose] public def contactSampleAngular {time : Rational} {rootDepth : Nat}
    (sample : ContactFiberSample piece time rootDepth) :
    Rational :=
  contactSampleTurning piece height grid sample - contactSampleConnection piece height grid sample

/-- Sum the angular part using the same actual clock masses and tags as the two original readings. -/
@[expose] public def contactDyadicAngular (span : Bounds) (clockDepth rootDepth : Nat)
    (samples : ContactDyadicSamples piece span clockDepth rootDepth) : Rational :=
  sumFin fun index => (ClockCell.dyadicCell span clockDepth index).signedLength *
    contactSampleAngular piece height grid (samples index)

/-- Exactly split the original finite geodesic sum into its connection and angular observations. -/
public theorem contactDyadicTurning_eq_add (span : Bounds) (clockDepth rootDepth : Nat)
    (samples : ContactDyadicSamples piece span clockDepth rootDepth) :
    contactDyadicTurning piece height grid span clockDepth rootDepth samples =
      contactDyadicConnection piece height grid span clockDepth rootDepth samples +
      contactDyadicAngular piece height grid span clockDepth rootDepth samples := by
  rw [contactDyadicConnection, contactDyadicAngular, ← sumFin_add]
  unfold contactDyadicTurning
  apply sumFin_congr
  intro index
  unfold contactSampleAngular
  ring1

namespace ContactArcSchedule

variable {piece clockDepth rootDepth terminalDepth terminalRoot}
variable {clock : piece.Clock} (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- Read the Green connection of the original arc, including its actual selected terminal continuation. -/
@[expose] public def connectionReading : Rational :=
  contactDyadicConnection piece height grid (clock.span piece) clockDepth rootDepth saved.central +
    contactDyadicConnection piece height grid saved.terminal.span terminalDepth terminalRoot saved.terminal.samples

/-- Read the actual complementary angular part on the same two original directed intervals. -/
@[expose] public def angularReading : Rational :=
  contactDyadicAngular piece height grid (clock.span piece) clockDepth rootDepth saved.central +
    contactDyadicAngular piece height grid saved.terminal.span terminalDepth terminalRoot saved.terminal.samples

/-- Split the actual original arc reading without dropping its nonrational terminal allowance data. -/
public theorem reading_eq_add :
    saved.reading height grid = saved.connectionReading height grid + saved.angularReading height grid := by
  unfold reading connectionReading angularReading
  rw [contactDyadicTurning_eq_add, contactDyadicTurning_eq_add]
  ring1

end ContactArcSchedule

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen) (clocks : Clocks cycle)
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (samples : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)

/-- Read the Green connection of the same retained original directed contour. -/
@[expose] public def scheduleConnection : Rational :=
  sumFin fun index => (samples index).connectionReading height grid

/-- Read the remaining angular part of the same original directed contour. -/
@[expose] public def scheduleAngular : Rational :=
  sumFin fun index => (samples index).angularReading height grid

/-- Every original geodesic loop reading splits exactly into its original Green connection and angular reading. -/
public theorem clockScheduleReading_eq_add :
    clockScheduleReading cycle clocks grid samples =
      scheduleConnection grid cycle clocks samples + scheduleAngular grid cycle clocks samples := by
  unfold clockScheduleReading scheduleConnection scheduleAngular
  rw [← sumFin_add]
  exact sumFin_congr fun index => (samples index).reading_eq_add height grid

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
