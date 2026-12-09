module

import Purelib.Geometry.Rational.Polygon.Vertical.Period.Clock
import Purelib.Geometry.Rational.Polygon.Vertical.Period.Green
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Preparation
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Tactic.Ring

/-! # Requested rational Gauss–Bonnet readings on the original checked polygon -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)
open Triangles.Surface.SquareBoundaryJets (angleWord)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}
variable {sources : PeriodSources region metric metricDepth}

set_option genInjectivity false in
/-- The original two successful residual payments at native stages selected from a positive request. -/
structure RequestedPeriodReading (sources : PeriodSources region metric metricDepth)
    (request : Observation.Request) where
  /-- The common auxiliary period subdivision depth. -/
  periodDepth : Nat
  /-- The common original area and boundary tag grid depth. -/
  clockDepth : Nat
  /-- The actual original signed area, geodesic curvature and corner reading. -/
  observation : PeriodObservation sources periodDepth clockDepth
  /-- The exact finite original area and connection residual pays its share. -/
  green : observation.greenResidual ≤ Square.pairTarget 4 1 request.targetSq
  /-- The exact finite native boundary and independent Euler residual pays its share. -/
  winding : observation.windingResidual ≤ Square.pairTarget 4 1 request.targetSq

/-- The retained actual normalized signed sum has squared Euler discrepancy below the requested square. -/
theorem RequestedPeriodReading.accurate {request : Observation.Request}
    (saved : RequestedPeriodReading sources request) :
    (saved.observation.total - (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ^ 2 <
      request.targetSq :=
  saved.observation.paid request saved.green saved.winding

/-- Scaling the two original normalized angle comparisons by their exact retained quarter pays winding. -/
private theorem raw_paid (grid : Quadrature) (native framed euler radius : Rational) (positive : 0 < radius)
    (tags : Fraction.abs (framed - native / grid.read 1) ≤ radius / 4)
    (period : Fraction.abs (framed - euler * (4 * grid.read 1)) ≤ radius / 4) :
    Fraction.abs (native - euler * grid.fullTurnDenominator) ≤ radius := by
  let denominator := grid.read 1
  let expected := euler * (4 * denominator)
  let normalized := native / denominator
  let share := radius / 4
  have nonzero : denominator ≠ 0 := ((by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one).ne'
  have quarterNonnegative : 0 ≤ denominator :=
    (by decide +kernel : (0 : Rational) ≤ 1).trans grid.one_le_read_one
  have reverse : Fraction.abs (normalized - framed) ≤ share :=
    (Bounds.Abs.abs_sub_comm_direct normalized framed).trans_le tags
  have paid : Fraction.abs (normalized - expected) ≤ share + share := by
    rw [show normalized - expected = (normalized - framed) + (framed - expected) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct reverse period)
  have readback : native - euler * grid.fullTurnDenominator = (normalized - expected) * denominator := by
    have same : normalized * denominator = native := Fraction.Field.div_mul_cancel_of_ne native denominator nonzero
    have periodEq : euler * grid.fullTurnDenominator = expected * denominator := by
      dsimp only [Quadrature.fullTurnDenominator, expected, denominator]
      ring1
    rw [periodEq, ← same]
    ring1
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct paid quarterNonnegative
  have sharePositive : 0 < share := Field.div_pos_direct positive (by decide +kernel)
  have allowed : 0 ≤ share + share := (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct sharePositive.le sharePositive.le)
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct grid.read_one_le_two allowed
  rw [readback, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative quarterNonnegative]
  refine enlarged.trans (upper.trans_eq ?_)
  calc
    (share + share) * 2 = share * 4 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 4 (by decide +kernel)

namespace PeriodSources

set_option genInjectivity false in
/-- The original polygon accuracy cuts off both independently retained grids.

The same retained source preparation determines the minimum auxiliary
period depth. At any supplied period grid above it, the original native
depth cutoff pays both exact residuals at every later native grid.
-/
structure GridCutoffs (sources : PeriodSources region metric metricDepth) (request : Observation.Request) where
  /-- The maximum of the retained period depth requirements. -/
  period : Nat
  /-- The actual native depth selected for the supplied shared period grid, with both original residual payments. -/
  native : (grid : Quadrature) → period ≤ grid.depth →
    {depth : Nat // ∀ clock : Quadrature, depth ≤ clock.depth →
      let observed := PeriodObservation.observeFrom sources grid clock grid.depth clock.depth rfl rfl
      observed.greenResidual ≤ Square.pairTarget 4 1 request.targetSq ∧
        observed.windingResidual ≤ Square.pairTarget 4 1 request.targetSq}

/-- Calculate both original depth bounds for the selected accuracy once and keep their exact future-grid guarantees. -/
@[noinline] def gridCutoffs (sources : PeriodSources region metric metricDepth) (request : Observation.Request) :
    sources.GridCutoffs request := by
  let green := PeriodSources.Green.prepare sources
  let native := PeriodSources.AngularBank.ofSources sources
  let radius := Square.pairTarget 4 1 request.targetSq
  have positive : 0 < radius := Square.pairTarget_pos (by decide +kernel) (by decide +kernel) request.positive
  let share := radius / 4
  have sharePositive : 0 < share := Field.div_pos_direct positive (by decide +kernel)
  let canonical := Source.build 1 (by decide +kernel)
  let period := canonical.observePeriod
  let components := region.surface.boundary.decomposition.components
  let periodNeeded := WordInputs.componentsPeriodDepth components canonical native.componentCharge share
  let angleDepth := max (native.errorDepth share) periodNeeded
  let periodDepth := max (green.periodDepth radius) angleDepth
  refine ⟨periodDepth, ?_⟩
  intro grid enough
  have longEnough := (Data.Nat.Order.le_max_right (green.periodDepth radius) angleDepth).trans enough
  have periodFiner := (Data.Nat.Order.le_max_right (native.errorDepth share) periodNeeded).trans longEnough
  let frame := PeriodSources.CalibratedBank.ofGrid sources native grid
  let angleClock := frame.clockCutoff canonical period share sharePositive periodFiner
  let clockDepth := max (green.clockDepth grid radius) angleClock.val
  refine ⟨clockDepth, ?_⟩
  intro clock fine
  let observed := PeriodObservation.observeFrom sources grid clock grid.depth clock.depth rfl rfl
  have greenPaid := green.paid observed positive
    ((Data.Nat.Order.le_max_left _ _).trans enough)
    ((Data.Nat.Order.le_max_left _ _).trans fine)
  have tags := native.tagged_paid grid clock share sharePositive
    ((Data.Nat.Order.le_max_left _ _).trans longEnough)
  have signed := angleClock.property clock ((Data.Nat.Order.le_max_right _ _).trans fine)
  let framed := (((angleWord region.surface).map fun item => Cell.taggedReading clock.cells
    (fun time => ((sources.jets.calibratedSource metric grid item).2.turningCoefficient 1 time).re))).sum
  have winding := raw_paid grid
    (sources.jets.smooth sources.connection grid clock - sources.jets.readConnection sources.connection grid clock +
      sources.jets.corners metric grid clock) framed
    (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) radius positive tags signed
  exact ⟨greenPaid, by
    change Fraction.abs (observed.totals.smooth - observed.totals.connection + observed.totals.corners -
      (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) * observed.period) ≤ radius
    rw [observed.totals.smooth_eq, observed.totals.connection_eq, observed.totals.corners_eq, observed.period_eq]
    exact winding⟩

end PeriodSources

/-- Select finite native and period grids for every positive request on the same checked original polygon and metric. -/
@[noinline] private def readFromRates (sources : PeriodSources region metric metricDepth)
    (request : Observation.Request) : RequestedPeriodReading sources request :=
  let selected := sources.gridCutoffs request
  let grid := Quadrature.build selected.period
  let clockNeeded := selected.native grid (Quadrature.build_depth _).symm.le
  let clock := Quadrature.build clockNeeded.val
  let observed := PeriodObservation.observeFrom sources grid clock grid.depth clock.depth rfl rfl
  let paid := clockNeeded.property clock (Quadrature.build_depth _).symm.le
  ⟨grid.depth, clock.depth, observed, paid.1, paid.2⟩

/-- Retain the actual grid and its two exact payments when both are within the request. -/
private def paidObservation {periodDepth clockDepth : Nat}
    (observed : PeriodObservation sources periodDepth clockDepth) (request : Observation.Request) :
    Option (RequestedPeriodReading sources request) :=
  let payments := observed.checkRequest request
  match payments.green, payments.winding with
  | .isTrue green, .isTrue winding =>
    some ⟨periodDepth, clockDepth, observed, payments.radius_eq ▸ green, payments.radius_eq ▸ winding⟩
  | _, _ => none

/-- Read the original polygon to every positive accuracy after trying small exact refinements.

A paid signed observation keeps the original samples and proofs for its
chosen grid. The coarse attempts refine the shared auxiliary grid first.
Further attempts refine both grids. If those exceed a budget, certified
rates select finite depths on the same analytic sources.
-/
@[noinline] def PeriodSources.readRequested (sources : PeriodSources region metric metricDepth)
    (request : Observation.Request) : RequestedPeriodReading sources request :=
  let initial := PeriodObservation.observe sources 5 4
  match paidObservation initial request with
  | some paid => paid
  | none =>
    let finer := Quadrature.build 6
    let refined := PeriodObservation.observeFrom sources finer initial.clock 6 4
      (Quadrature.build_depth _) initial.nativeDepth_eq
    match paidObservation refined request with
    | some paid => paid
    | none =>
      let stages := [5, 6, 7]
      match stages.findSome? (fun depth =>
          paidObservation (PeriodObservation.observe sources (depth + 2) depth) request) with
      | some paid => paid
      | none => readFromRates sources request

set_option genInjectivity false in
/-- The original rational loop description, selected metric and request give a finite checking outcome.

Geometry and metric failures keep their original checked data. Once those
checks pay, the retained reading pays the accuracy request at explicitly
selected finite stages.
-/
inductive LoopsRequestedPeriodOutcome (loops : List (List (Point Rational))) (metric : Field)
    (request : Observation.Request) (metricDepth : Nat) where
  /-- Keep the exact unresolved or obstructed original geometry check. -/
  | geometry (attempt : Region.Preparation loops) (unaccepted : match attempt with
      | .ready _ => False
      | _ => True)
  /-- Keep a failed original metric or affine fan check of this exact accepted region. -/
  | sources (region : Region loops) (attempt : PeriodPreparation region metric metricDepth)
      (unaccepted : match attempt with | .ready _ => False | _ => True)
  /-- Retain the actual original geometry, selected field checks and paid signed observation. -/
  | paid (region : Region loops) (sources : PeriodSources region metric metricDepth)
      (result : RequestedPeriodReading sources request)

/-- Read a prepared polygon and preserve every original unresolved or invalid outcome. -/
def LoopsPeriodPreparation.readRequested {loops : List (List (Point Rational))} {metric : Field}
    {metricDepth : Nat} (prepared : LoopsPeriodPreparation loops metric metricDepth) (request : Observation.Request) :
    LoopsRequestedPeriodOutcome loops metric request metricDepth :=
  match prepared with
  | .geometry attempt unaccepted => .geometry attempt unaccepted
  | .sources region attempt unaccepted => .sources region attempt unaccepted
  | .ready region sources => .paid region sources (sources.readRequested request)

/-- Prepare original oriented rational loops and read their Gauss–Bonnet terms at any positive requested accuracy. -/
@[noinline] def readLoopsRequested (loops : List (List (Point Rational))) (metric : Field)
    (request : Observation.Request) (metricDepth : Nat) :
    LoopsRequestedPeriodOutcome loops metric request metricDepth :=
  (prepareLoopsPeriod loops metric metricDepth).readRequested request

end Purelib.Geometry.Rational.Polygon.Vertical.Region

end
