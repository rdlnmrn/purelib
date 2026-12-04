module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingRead
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Terminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameSchedule
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnector
-- Expand the same original measured terms and the original schedule's connection readback.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingArc
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Paid original terminal continuation of the curve in the whole Green comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ sumFin_sub sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.List.OfFn.Basic (ofFn_succ map_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct abs_sub_comm_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (pivotSpan tubeBox)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen}
variable {clockDepth rootDepth : Nat}

namespace GreenArc

variable {contour : OrderedContact bank} {saved : Filling contour clockDepth rootDepth}

variable {index : Fin contour.word.length} (selected : GreenArc saved index)

/-- Separately retain the magnitude of the actual rational exit connector used by this original arc. -/
public def connectorAllowance (grid : Quadrature) : Rational :=
  let arc := (contour.word.get index).2
  let cut := periodWindowBankTerminalCut selected.windows selected.ready
  match selected.terminal with
  | .triangle _ | .discarded .. =>
    periodConnectorAllowance height grid (tubeBox arc arc.exitClock (pivotSpan arc)) cut.start cut.finish
  | .sweep _ | .stationary .. => 0

/-- The signed connector remains on its own actual terminal ribbon. -/
public theorem connector_abs_le (grid spatial : Quadrature) :
    Fraction.abs (selected.connector grid spatial) ≤ selected.connectorAllowance grid := by
  let arc := (contour.word.get index).2
  let cut := periodWindowBankTerminalCut selected.windows selected.ready
  have paid := periodConnector_abs_le height grid spatial (tubeBox arc arc.exitClock (pivotSpan arc))
    cut.start cut.finish cut.vertices_inside.1 cut.vertices_inside.2.1
  unfold connector connectorAllowance
  dsimp only
  cases selected.terminal
  · change Fraction.abs (0 : Rational) ≤ 0
    decide +kernel
  · exact paid
  · change Fraction.abs (0 : Rational) ≤ 0
    decide +kernel
  · exact paid

/-- Both terms belong to the same actual original exit bracket. -/
public def scheduleAllowance (grid : Quadrature) : Rational :=
  contactTerminalConnectionAllowance (contour.word.get index).2 height grid + selected.connectorAllowance grid

/-- Retain the checked central samples and the last checked root as a stationary terminal schedule.

The retained terminal schedule is stationary at the last certified
root bracket. Comparisons still carry the full original exit allowance.
-/
public def centralSchedule : ContactArcSchedule (contour.word.get index).2 selected.clock
    clockDepth rootDepth 0 rootDepth :=
  let arc := (contour.word.get index).2
  let span : Bounds := ⟨arc.exitClock.lower, arc.exitClock.lower, le_rfl⟩
  let finish := periodWindowBankExitSample selected.windows selected.ready
  let sample (index : Fin (2 ^ (0 : Nat))) :
      ContactFiberSample arc (Cell.dyadicCell span 0 index).start rootDepth :=
    have member : Cell.dyadicCell span 0 index ∈ Cell.dyadic span 0 := by
      rw [Cell.dyadicCell_get]
      exact List.getElem_mem (Fin.cast (Cell.dyadic_count span 0).symm index).isLt
    have located := (Cell.dyadic_contained span 0 member).1
    have time : (Cell.dyadicCell span 0 index).start = span.lower :=
      Basic.le_antisymm _ _ located.2 located.1
    time.symm ▸ finish
  ⟨periodWindowBankSamples selected.windows selected.ready,
    ⟨span, rfl, ⟨le_rfl, arc.exitClock.valid⟩, sample, finish⟩⟩

/-- The stationary terminal schedule leaves the original measured angular fold exactly unchanged. -/
public theorem centralSchedule_angular (grid : Quadrature) :
    selected.centralSchedule.angularReading height grid = selected.angular grid := by
  unfold ContactArcSchedule.angularReading GreenArc.centralSchedule GreenArc.angular
  let piece := (contour.word.get index).2
  let finish := piece.exitClock.lower
  have zero : ∀ samples : ContactDyadicSamples piece ⟨finish, finish, le_rfl⟩ 0 rootDepth,
      contactDyadicAngular piece height grid ⟨finish, finish, le_rfl⟩ 0 rootDepth samples = 0 := by
    intro samples
    unfold contactDyadicAngular
    rw [sumFin_succ]
    change (Cell.dyadicCell ⟨finish, finish, le_rfl⟩ 0 0).signedLength * _ + 0 = 0
    rw [Cell.dyadicCell_signedLength, Cell.dyadicPart_width]
    change ((finish - finish) * (1 / 2 : Rational) ^ 0) * _ + 0 = 0
    ring1
  rw [zero]
  ring1

/-- The retained central connection reads whichever checked original samples a caller used at the same clock and depth.

The old window bank and the supplied terminal schedule keep their
separate exact root brackets. Only the terminal connection selected
inside the retained bracket and the actual replacement chord contribute
to the discrepancy.
-/
public theorem scheduleConnection_sub_curve_le (grid spatial : Quadrature) {terminalDepth terminalRoot : Nat}
    (schedule : ContactArcSchedule (contour.word.get index).2 selected.clock
      clockDepth rootDepth terminalDepth terminalRoot) :
    Fraction.abs (schedule.connectionReading height grid -
      (selected.geodesic grid - selected.angular grid + selected.connector grid spatial)) ≤
        selected.scheduleAllowance grid := by
  let arc := (contour.word.get index).2
  let domain := selected.clock.span arc
  let stored := periodWindowBankSamples selected.windows selected.ready
  let certain := contactDyadicConnection arc height grid domain clockDepth rootDepth stored
  let middle := contactDyadicConnection arc height grid domain clockDepth rootDepth schedule.central
  let tail := contactDyadicConnection arc height grid schedule.terminal.span
    terminalDepth terminalRoot schedule.terminal.samples
  let edge := selected.connector grid spatial
  have same : middle = certain := by
    unfold middle certain contactDyadicConnection
    apply sumFin_congr
    intro slot
    rw [ContactFiberSample.same arc (schedule.central slot) (stored slot)]
  have geod : selected.geodesic grid = certain + selected.angular grid :=
    contactDyadicTurning_eq_add arc height grid domain clockDepth rootDepth stored
  unfold ContactArcSchedule.connectionReading
  change Fraction.abs (middle + tail - (selected.geodesic grid - selected.angular grid + edge)) ≤ _
  rw [same, geod, show certain + tail - (certain + selected.angular grid - selected.angular grid + edge) =
    tail + -edge by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (contactTerminalConnection_abs_le arc height grid selected.clock schedule.terminal)
    ((abs_neg_direct _).trans_le (selected.connector_abs_le grid spatial)))

end GreenArc

namespace GreenReading

variable {saved : Filling cycle.orderedContact clockDepth rootDepth}

variable {spatial : Quadrature} {overlayDepth : Nat} (read : GreenReading saved spatial overlayDepth)

/-- The original clocks already checked by the measured Green reading. -/
public theorem clocks (reading : GreenReading saved spatial overlayDepth) : Clocks cycle :=
  fun index => (reading.arcs index).clock

/-- Recover the original certified central schedule directly from the same Green observation. -/
public def centralSchedules : ClockSchedules cycle read.clocks clockDepth rootDepth 0 rootDepth :=
  fun index => (read.arcs index).centralSchedule

/-- Sum the original terminal connection and bracket-representative discrepancy in actual loop order. -/
public def scheduleAllowance : Rational := sumFin fun index => (read.arcs index).scheduleAllowance grid

/-- Indexed sums retain exactly the same materialized rational word. -/
private theorem sum_eq_ofFn {count : Nat} (value : Fin count → Rational) :
    sumFin value = (List.ofFn value).sum := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [sumFin_succ, ofFn_succ]
    exact congrArg (value 0 + ·) (previous fun index => value index.succ)

/-- The original measured loop connection agrees with the scalar terms read from its own actual arc bank. -/
private theorem curve_eq :
    read.curve = sumFin fun index =>
      let arc := read.arcs index
      arc.geodesic grid - arc.angular grid + arc.connector grid spatial := by
  unfold curve
  rw [read.rows_eq, map_ofFn, ← sum_eq_ofFn]
  exact sumFin_congr fun index => readRow_curve read.area index (read.arcs index)

/-- Same-clock original schedules differ from the measured Green curve only at their retained exit brackets. -/
public theorem scheduleConnection_sub_curve_le {terminalDepth terminalRoot : Nat}
    (schedules : ClockSchedules cycle read.clocks clockDepth rootDepth terminalDepth terminalRoot) :
    Fraction.abs (scheduleConnection grid cycle read.clocks schedules - read.curve) ≤ read.scheduleAllowance := by
  let original (index : Fin cycle.word.length) := (schedules index).connectionReading height grid
  let measured (index : Fin cycle.word.length) :=
    (read.arcs index).geodesic grid - (read.arcs index).angular grid + (read.arcs index).connector grid spatial
  let fee (index : Fin cycle.word.length) := (read.arcs index).scheduleAllowance grid
  have localBound (index : Fin cycle.word.length) : Fraction.abs (original index - measured index) ≤ fee index :=
    (read.arcs index).scheduleConnection_sub_curve_le grid spatial (schedules index)
  have upper := sumFin_le (fun index => (Basic.le_max_left _ _).trans (localBound index))
  have lower := sumFin_le (fun index => (Basic.le_max_right _ _).trans (localBound index))
  rw [sumFin_sub] at upper
  rw [sumFin_neg, sumFin_sub] at lower
  rw [read.curve_eq]
  exact Basic.max_le upper lower

/-- Replace the rational terminal connectors by independently supplied original terminal arc readings. -/
public theorem scheduleConnection_value_abs_le {terminalDepth terminalRoot : Nat}
    (schedules : ClockSchedules cycle read.clocks clockDepth rootDepth terminalDepth terminalRoot) :
    Fraction.abs (maskedArea height normal ambient original + read.exposedFlux +
      scheduleConnection grid cycle read.clocks schedules) ≤ read.allowance + read.scheduleAllowance := by
  let reading := scheduleConnection grid cycle read.clocks schedules
  change Fraction.abs (maskedArea height normal ambient original + read.exposedFlux + reading) ≤ _
  rw [show maskedArea height normal ambient original + read.exposedFlux + reading =
      read.value + (reading - read.curve) by rw [read.value_eq_original]; ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct read.value_abs_le
    (read.scheduleConnection_sub_curve_le schedules))

/-- The original Gaussian and geodesic readings share the exact original scheduled angular comparison. -/
public theorem gaussian_add_geodesic_sub_angular_le {terminalDepth terminalRoot : Nat}
    (schedules : ClockSchedules cycle read.clocks clockDepth rootDepth terminalDepth terminalRoot) :
    Fraction.abs (maskedArea height normal ambient original + read.exposedFlux +
      clockScheduleReading cycle read.clocks grid schedules -
      scheduleAngular grid cycle read.clocks schedules) ≤ read.allowance + read.scheduleAllowance := by
  rw [clockScheduleReading_eq_add]
  let area := maskedArea height normal ambient original
  let side := read.exposedFlux
  let curve := scheduleConnection grid cycle read.clocks schedules
  let angle := scheduleAngular grid cycle read.clocks schedules
  change Fraction.abs (area + side + (curve + angle) - angle) ≤ _
  rw [show area + side + (curve + angle) - angle = area + side + curve by ring1]
  exact read.scheduleConnection_value_abs_le schedules

/-- Calibrate the angular term of the same whole original Green schedule.

The original area, exterior sides and directed geodesic reading are retained.
The additional allowance is the sum of the actual weighted frame calibration
coefficients, multiplied by the common period step.
-/
public theorem gaussian_add_geodesic_sub_framedAngular_le {terminalDepth terminalRoot : Nat}
    (schedules : ClockSchedules cycle read.clocks clockDepth rootDepth terminalDepth terminalRoot) :
    Fraction.abs (maskedArea height normal ambient original + read.exposedFlux +
      clockScheduleReading cycle read.clocks grid schedules - scheduleFramedAngular schedules grid) ≤
        (read.allowance + read.scheduleAllowance) +
          (1 / 2 : Rational) ^ grid.depth * scheduleFrameErrorCoefficient schedules grid := by
  let observed := maskedArea height normal ambient original + read.exposedFlux +
    clockScheduleReading cycle read.clocks grid schedules
  let ordinary := scheduleAngular grid cycle read.clocks schedules
  let framed := scheduleFramedAngular schedules grid
  change Fraction.abs (observed - framed) ≤ _
  rw [show observed - framed = (observed - ordinary) + (ordinary - framed) by ring1]
  have paid := scheduleFramedAngular_sub_le schedules grid
  rw [abs_sub_comm_direct framed ordinary] at paid
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (read.gaussian_add_geodesic_sub_angular_le schedules) paid)

end GreenReading

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
