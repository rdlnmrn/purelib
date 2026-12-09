module

public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Period
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Prepare
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Seam
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Tactic.Ring

/-! # Bounded rational-period readings of original checked polygon loops -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Triangles.Crossing
open Triangles.Surface (SquareBoundaryJets)
open Purelib.Geometry.Plane.Metric.Turning.Period.Budget (paidPeriodEuler)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}

set_option genInjectivity false in
/-- Retained square metric checks, physical admissions and vertex link winding checks for a polygon region. -/
structure PeriodChecks (region : Region loops) (metric : Field) (metricDepth : Nat) where
  /-- The retained producer on the original square domains. -/
  metricProducer : region.surface.SquareMetricTest metric metricDepth
  /-- The actual results of that producer on the original generated square domains. -/
  inspection : region.surface.SquareMetricInspection metric metricDepth metricProducer
  /-- Each retained cell check certified the original selected metric. -/
  metricPaid : inspection.Certified
  /-- The actual physical square floor bank supplied by the selected producer. -/
  physicalAdmissions : (cell : Triangles.Surface.SquareCell region.triangles) →
    metric.Admission (region.surface.squareImage cell)
  /-- The original polygon's link winding checks. -/
  winding : region.WindingCheck
  /-- Every original closed or exterior fan paid its geometry checks. -/
  windingPaid : winding.fans.Accepted

set_option genInjectivity false in
/-- The checked original polygon, its selected metric and its original exterior jet bank.

The actual square metric inspections and exact vertex fan checks are kept
with the original boundary data. The physical expressions are derived
once from the same caller-selected metric.
-/
structure PeriodSources (region : Region loops) (metric : Field) (metricDepth : Nat) where
  /-- Retained square metric checks, physical admissions and vertex link winding checks. -/
  checks : PeriodChecks region metric metricDepth
  /-- The selected metric's partial expressions. -/
  partials : Field.Expressions metric
  /-- Its connection from the same retained partials. -/
  connection : Connection.Expressions metric partials
  /-- Its curvature expression from that same connection. -/
  curvature : Curvature.Expressions connection
  /-- The original directed exterior half-side curves with their exact jets. -/
  jets : region.surface.SquareBoundaryJets
  /-- An optional original Gaussian value shared by all admitted area tags. -/
  constantGaussian : Option (Curvature.ConstantGaussian metric)

namespace PeriodSources

/-- The retained producer on the original square domains. -/
abbrev metricProducer (sources : PeriodSources region metric metricDepth) :
    region.surface.SquareMetricTest metric metricDepth :=
  sources.checks.metricProducer

/-- The actual results of that producer on the original generated square domains. -/
abbrev inspection (sources : PeriodSources region metric metricDepth) :
    region.surface.SquareMetricInspection metric metricDepth sources.metricProducer :=
  sources.checks.inspection

/-- Each retained cell check certified the original selected metric. -/
theorem metricPaid (sources : PeriodSources region metric metricDepth) :
    sources.inspection.Certified :=
  sources.checks.metricPaid

/-- The actual physical square floor bank supplied by the selected producer. -/
abbrev physicalAdmissions (sources : PeriodSources region metric metricDepth) :
    (cell : Triangles.Surface.SquareCell region.triangles) →
      metric.Admission (region.surface.squareImage cell) :=
  sources.checks.physicalAdmissions

/-- The original polygon's link winding checks. -/
abbrev winding (sources : PeriodSources region metric metricDepth) : region.WindingCheck :=
  sources.checks.winding

/-- Every original closed or exterior fan paid its geometry checks. -/
theorem windingPaid (sources : PeriodSources region metric metricDepth) :
    sources.winding.fans.Accepted :=
  sources.checks.windingPaid

/-- Combine one original successful metric producer with its physical admissions and original checked winding. -/
@[noinline] private def ofAccepted (region : Region loops) (metric : Field) (metricDepth : Nat)
    (producer : region.surface.SquareMetricTest metric metricDepth)
    (inspection : region.surface.SquareMetricInspection metric metricDepth producer) (paid : inspection.Certified)
    (admissions : (cell : Triangles.Surface.SquareCell region.triangles) →
      metric.Admission (region.surface.squareImage cell))
    (winding : region.WindingCheck) (wound : winding.fans.Accepted)
    (gaussian : Option (Curvature.ConstantGaussian metric)) : PeriodSources region metric metricDepth :=
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  ⟨⟨producer, inspection, paid, admissions, winding, wound⟩, partials, connection,
    Curvature.Expressions.ofConnection connection, Triangles.Surface.SquareBoundaryJets.ofSurface region.surface,
    gaussian⟩

/-- Combine the original successful bounded geometry and metric checks with the actual reusable physical expressions. -/
@[noinline] def ofChecks (region : Region loops) (metric : Field) (metricDepth : Nat)
    (inspection : region.surface.SquareMetricInspection metric metricDepth) (paid : inspection.Certified)
    (winding : region.WindingCheck) (wound : winding.fans.Accepted) :
    PeriodSources region metric metricDepth :=
  ofAccepted region metric metricDepth _ inspection paid (inspection.physicalAdmission paid) winding wound none

/-- The original selected metric is admitted on each actual physical square image. -/
def admission (sources : PeriodSources region metric metricDepth)
    (cell : Triangles.Surface.SquareCell region.triangles) :
    metric.Admission (region.surface.squareImage cell) :=
  sources.physicalAdmissions cell

end PeriodSources

set_option genInjectivity false in
/-- The specification equalities retained by `PeriodTotals`. -/
structure PeriodTotalsLaws (sources : PeriodSources region metric metricDepth) (grid clock : Quadrature)
    (area smooth connection corners : Rational) : Prop where
  /-- Its readback to the original native area tags. -/
  area_eq : area = region.surface.readSquareCurvature sources.curvature grid clock
  /-- Its readback to the original boundary clocks. -/
  smooth_eq : smooth = sources.jets.smooth sources.connection grid clock
  /-- The connection part comes from the same original boundary clocks. -/
  connection_eq : connection = sources.jets.readConnection sources.connection grid clock
  /-- The signed corner readback uses the same retained original boundary rays. -/
  corners_eq : corners = sources.jets.corners metric grid clock

set_option genInjectivity false in
/-- The four cached signed scalar totals of an original polygon at one auxiliary and native grid pair. -/
structure PeriodTotals (sources : PeriodSources region metric metricDepth) (grid clock : Quadrature) where
  /-- The signed curvature sum in the exact generated charts. -/
  area : Rational
  /-- The signed smooth geodesic curvature from the original half-side jets. -/
  smooth : Rational
  /-- The original actual exterior connection term in the Green fold. -/
  connection : Rational
  /-- The signed turning contributions at the original exterior vertices. -/
  corners : Rational
  /-- The retained specification equalities for the four signed period totals. -/
  laws : PeriodTotalsLaws sources grid clock area smooth connection corners

namespace PeriodTotals

/-- Its readback to the original native area tags. -/
theorem area_eq {sources : PeriodSources region metric metricDepth} {grid clock : Quadrature}
    (s : PeriodTotals sources grid clock) :
    s.area = region.surface.readSquareCurvature sources.curvature grid clock :=
  s.laws.area_eq

/-- Its readback to the original boundary clocks. -/
theorem smooth_eq {sources : PeriodSources region metric metricDepth} {grid clock : Quadrature}
    (s : PeriodTotals sources grid clock) :
    s.smooth = sources.jets.smooth sources.connection grid clock :=
  s.laws.smooth_eq

/-- The connection part comes from the same original boundary clocks. -/
theorem connection_eq {sources : PeriodSources region metric metricDepth} {grid clock : Quadrature}
    (s : PeriodTotals sources grid clock) :
    s.connection = sources.jets.readConnection sources.connection grid clock :=
  s.laws.connection_eq

/-- The signed corner readback uses the same retained original boundary rays. -/
theorem corners_eq {sources : PeriodSources region metric metricDepth} {grid clock : Quadrature}
    (s : PeriodTotals sources grid clock) :
    s.corners = sources.jets.corners metric grid clock :=
  s.laws.corners_eq

end PeriodTotals

set_option genInjectivity false in
/-- Cached per-slot smooth geodesic and corner turning tables for one boundary observation. -/
structure PeriodSlots (sources : PeriodSources region metric metricDepth) (grid clock : Quadrature) where
  /-- Cached per-slot smooth geodesic contributions, computed once alongside `smooth` and `connection`. -/
  smooth : Array Rational
  /-- The cached smooth slot table covers every boundary slot. -/
  smooth_size : smooth.size = region.triangles.mesh.triangulation.boundary.length
  /-- Each cached smooth entry matches `smoothAt` at its slot. -/
  smooth_get : ∀ slot : Fin region.triangles.mesh.triangulation.boundary.length,
    smooth[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt smooth_size.symm) =
      sources.jets.smoothAt sources.connection grid clock slot
  /-- Cached per-slot corner turning contributions, computed once alongside `corners`. -/
  corner : Array Rational
  /-- The cached corner slot table covers every boundary slot. -/
  corner_size : corner.size = region.triangles.mesh.triangulation.boundary.length
  /-- Each cached corner entry matches `cornerAt` at its slot. -/
  corner_get : ∀ slot : Fin region.triangles.mesh.triangulation.boundary.length,
    corner[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt corner_size.symm) =
      sources.jets.cornerAt metric grid clock slot

set_option genInjectivity false in
/-- The actual signed period readings of an original accepted polygon at the given two finite depths.

The same auxiliary period normalizes all terms. The native chart meshes
and original directed boundary and corner clocks use the common
subdivision level of the exact square Green estimate.
-/
structure PeriodObservation (sources : PeriodSources region metric metricDepth)
    (periodDepth nativeDepth : Nat) where
  /-- The original auxiliary rational period grid. -/
  grid : Quadrature
  /-- Its retained finite depth. -/
  gridDepth : grid.depth = periodDepth
  /-- The original native area and boundary subdivision. -/
  clock : Quadrature
  /-- Its retained finite depth. -/
  nativeDepth_eq : clock.depth = nativeDepth
  /-- The actual positive rational whole-turn denominator, computed once. -/
  period : Rational
  /-- The stored denominator comes from the same auxiliary quarter period. -/
  period_eq : period = grid.fullTurnDenominator
  /-- The four cached signed scalar curvature, smooth, connection and corner totals. -/
  totals : PeriodTotals sources grid clock
  /-- The cached per-slot smooth geodesic and corner turning tables. -/
  slots : PeriodSlots sources grid clock

namespace PeriodObservation

variable {sources : PeriodSources region metric metricDepth} {periodDepth nativeDepth : Nat}

/-- Indexed readback into a mapped list without `propext`. -/
private theorem getElem_map_direct {Alpha Beta : Type} (f : Alpha → Beta) :
    ∀ (xs : List Alpha) (i : Nat) (h : i < (xs.map f).length) (h' : i < xs.length),
      (xs.map f)[i]'h = f (xs[i]'h')
  | [], _, h, _ => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, h, h' =>
      getElem_map_direct f xs i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

/-- Read the original signed terms reusing a precomputed certified curvature area.

Each boundary slot is sampled once for `(smoothAt, connectionAt)` and once for `cornerAt`,
caching per-slot readings in arrays so downstream grouped reads incur no recomputation.
-/
@[expose, noinline] def observeFromWithArea (sources : PeriodSources region metric metricDepth)
    (grid clock : Quadrature) (periodDepth nativeDepth : Nat)
    (gridDepth : grid.depth = periodDepth) (clockDepth : clock.depth = nativeDepth)
    (area : Rational)
    (areaEq : area = region.surface.readSquareCurvatureOfAdmissions sources.curvature sources.admission
      sources.constantGaussian grid clock) :
    PeriodObservation sources periodDepth nativeDepth :=
  let pairFn := fun slot => sources.jets.smoothAndConnectionAt sources.connection grid clock slot
  let pairList := List.ofFn pairFn
  let smoothList := pairList.map Prod.fst
  let connList := pairList.map Prod.snd
  let smoothSlots := smoothList.toArray
  let connSlots := connList.toArray
  let cornerFn := fun slot => sources.jets.cornerAt metric grid clock slot
  let cornerList := List.ofFn cornerFn
  let cornerSlots := cornerList.toArray
  have smoothSize : smoothSlots.size = region.triangles.mesh.triangulation.boundary.length := by
    change smoothList.length = _
    rw [Map.length_map]
    exact OfFn.Basic.length_ofFn
  have connSize : connSlots.size = region.triangles.mesh.triangulation.boundary.length := by
    change connList.length = _
    rw [Map.length_map]
    exact OfFn.Basic.length_ofFn
  have cornerSize : cornerSlots.size = region.triangles.mesh.triangulation.boundary.length :=
    OfFn.Basic.length_ofFn
  have smoothGet (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
      smoothSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt smoothSize.symm) =
        sources.jets.smoothAt sources.connection grid clock slot := by
    have boundPair : slot.val < pairList.length := by
      rw [OfFn.Basic.length_ofFn]; exact slot.isLt
    change (pairList.map Prod.fst)[slot.val]'_ = _
    rw [getElem_map_direct Prod.fst pairList slot.val _ boundPair, OfFn.Basic.getElem_ofFn pairFn slot boundPair]
    exact sources.jets.smoothAndConnectionAt_fst sources.connection grid clock slot
  have connGet (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
      connSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt connSize.symm) =
        (sources.jets.smoothAndConnectionAt sources.connection grid clock slot).2 := by
    have boundPair : slot.val < pairList.length := by
      rw [OfFn.Basic.length_ofFn]; exact slot.isLt
    change (pairList.map Prod.snd)[slot.val]'_ = _
    rw [getElem_map_direct Prod.snd pairList slot.val _ boundPair, OfFn.Basic.getElem_ofFn pairFn slot boundPair]
  have cornerGet (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
      cornerSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt cornerSize.symm) =
        sources.jets.cornerAt metric grid clock slot :=
    OfFn.Basic.getElem_ofFn cornerFn slot (Nat.lt_of_lt_of_eq slot.isLt cornerSize.symm)
  let slotList := SquareBoundaryJets.slots region.surface
  let smooth := (slotList.map fun slot => smoothSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt smoothSize.symm)).sum
  let connection := (slotList.map fun slot => connSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt connSize.symm)).sum
  let corners := (slotList.map fun slot => cornerSlots[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt cornerSize.symm)).sum
  have smoothEq : smooth = sources.jets.smooth sources.connection grid clock := by
    rw [sources.jets.smooth_eq_sum]
    exact congrArg List.sum (Map.map_congr_left fun slot _ => smoothGet slot)
  have connEq : connection = sources.jets.readConnection sources.connection grid clock := by
    rw [sources.jets.readConnection_eq_sum]
    exact congrArg List.sum (Map.map_congr_left fun slot _ =>
      (connGet slot).trans (sources.jets.smoothAndConnectionAt_snd sources.connection grid clock slot))
  have cornersEq : corners = sources.jets.corners metric grid clock := by
    rw [sources.jets.corners_eq_sum]
    exact congrArg List.sum (Map.map_congr_left fun slot _ => cornerGet slot)
  ⟨grid, gridDepth, clock, clockDepth, grid.fullTurnDenominator, rfl,
    ⟨area, smooth, connection, corners, by exact
      { area_eq := areaEq.trans (region.surface.readSquareCurvatureOfAdmissions_eq sources.curvature sources.admission
          sources.constantGaussian grid clock)
        smooth_eq := smoothEq
        connection_eq := connEq
        corners_eq := cornersEq }⟩,
    ⟨smoothSlots, smoothSize, smoothGet, cornerSlots, cornerSize, cornerGet⟩⟩

/-- Read the original signed terms using the exact supplied auxiliary and native grids. -/
@[expose, noinline] def observeFrom (sources : PeriodSources region metric metricDepth)
    (grid clock : Quadrature) (periodDepth nativeDepth : Nat)
    (gridDepth : grid.depth = periodDepth) (clockDepth : clock.depth = nativeDepth) :
    PeriodObservation sources periodDepth nativeDepth :=
  observeFromWithArea sources grid clock periodDepth nativeDepth gridDepth clockDepth
    (region.surface.readSquareCurvatureOfAdmissions sources.curvature sources.admission
      sources.constantGaussian grid clock) rfl

/-- Supplying a certified precomputed area yields the exact same observation as `observeFrom`. -/
theorem observeFromWithArea_eq (sources : PeriodSources region metric metricDepth)
    (grid clock : Quadrature) (periodDepth nativeDepth : Nat)
    (gridDepth : grid.depth = periodDepth) (clockDepth : clock.depth = nativeDepth)
    (area : Rational)
    (areaEq : area = region.surface.readSquareCurvatureOfAdmissions sources.curvature sources.admission
      sources.constantGaussian grid clock) :
    observeFromWithArea sources grid clock periodDepth nativeDepth gridDepth clockDepth area areaEq =
      observeFrom sources grid clock periodDepth nativeDepth gridDepth clockDepth := by
  cases areaEq
  rfl

/-- Observe the original signed terms once on the two supplied ordinary finite subdivisions. -/
@[noinline] def observe (sources : PeriodSources region metric metricDepth)
    (periodDepth nativeDepth : Nat) : PeriodObservation sources periodDepth nativeDepth :=
  let grid := Quadrature.build periodDepth
  let clock := Quadrature.build nativeDepth
  observeFrom sources grid clock periodDepth nativeDepth (Quadrature.build_depth _) (Quadrature.build_depth _)

/-- The actual normalized sum of the three signed readings, in full-turn units. -/
@[expose] def total (observed : PeriodObservation sources periodDepth nativeDepth) : Rational :=
  (observed.totals.area + observed.totals.smooth + observed.totals.corners) / observed.period

/-- The signed original chart curvature in the retained full-turn units. -/
def areaInTurns (observed : PeriodObservation sources periodDepth nativeDepth) : Rational :=
  observed.totals.area / observed.period

/-- The smooth geodesic contribution of one original directed boundary slot in the retained full-turn units. -/
@[expose] def smoothAtInTurns (observed : PeriodObservation sources periodDepth nativeDepth)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) : Rational :=
  observed.slots.smooth[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt observed.slots.smooth_size.symm) / observed.period

/-- The cached smooth slot reading agrees with direct `smoothAt` evaluation. -/
theorem smoothAtInTurns_eq (observed : PeriodObservation sources periodDepth nativeDepth)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    observed.smoothAtInTurns slot =
      sources.jets.smoothAt sources.connection observed.grid observed.clock slot / observed.period :=
  congrArg (fun raw => raw / observed.period) (observed.slots.smooth_get slot)

/-- The signed original turn after one directed boundary slot in the retained full-turn units. -/
@[expose] def cornerAtInTurns (observed : PeriodObservation sources periodDepth nativeDepth)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) : Rational :=
  observed.slots.corner[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt observed.slots.corner_size.symm) / observed.period

/-- The cached corner slot reading agrees with direct `cornerAt` evaluation. -/
theorem cornerAtInTurns_eq (observed : PeriodObservation sources periodDepth nativeDepth)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    observed.cornerAtInTurns slot =
      sources.jets.cornerAt metric observed.grid observed.clock slot / observed.period :=
  congrArg (fun raw => raw / observed.period) (observed.slots.corner_get slot)

/-- Summing the normalized slot contributions reproduces the original normalized smooth boundary total. -/
theorem smoothAtInTurns_sum (observed : PeriodObservation sources periodDepth nativeDepth) :
    ((SquareBoundaryJets.slots region.surface).map observed.smoothAtInTurns).sum =
      observed.totals.smooth / observed.period := by
  have hMap : (SquareBoundaryJets.slots region.surface).map observed.smoothAtInTurns =
      (SquareBoundaryJets.slots region.surface).map (fun slot =>
        sources.jets.smoothAt sources.connection observed.grid observed.clock slot / observed.period) :=
    Map.map_congr_left fun slot _ => observed.smoothAtInTurns_eq slot
  rw [hMap, observed.totals.smooth_eq, sources.jets.smooth_eq_sum, Fraction.Field.div_eq_mul_inv_direct]
  exact Rat.Linear.sum_mul_right
    (sources.jets.smoothAt sources.connection observed.grid observed.clock) (observed.period⁻¹) _

/-- Summing the normalized vertex contributions reproduces the original normalized corner total. -/
theorem cornerAtInTurns_sum (observed : PeriodObservation sources periodDepth nativeDepth) :
    ((SquareBoundaryJets.slots region.surface).map observed.cornerAtInTurns).sum =
      observed.totals.corners / observed.period := by
  have hMap : (SquareBoundaryJets.slots region.surface).map observed.cornerAtInTurns =
      (SquareBoundaryJets.slots region.surface).map (fun slot =>
        sources.jets.cornerAt metric observed.grid observed.clock slot / observed.period) :=
    Map.map_congr_left fun slot _ => observed.cornerAtInTurns_eq slot
  rw [hMap, observed.totals.corners_eq, sources.jets.corners_eq_sum, Fraction.Field.div_eq_mul_inv_direct]
  exact Rat.Linear.sum_mul_right
    (sources.jets.cornerAt metric observed.grid observed.clock) (observed.period⁻¹) _

/-- The normalized original seam samples retain the exact common-clock endpoint correction.

The slots keep their own original polygon and connection caches. The shared
grids identify both the determinant weights and the full-turn denominator.
-/
theorem smoothAtInTurns_add_reverse_eq {otherLoops : List (List (Point Rational))}
    {other : Region otherLoops} {otherMetricDepth otherPeriodDepth otherClockDepth : Nat}
    {otherSources : PeriodSources other metric otherMetricDepth}
    (first : PeriodObservation sources periodDepth nativeDepth)
    (last : PeriodObservation otherSources otherPeriodDepth otherClockDepth)
    (sharedGrid : first.grid = last.grid) (sharedClock : first.clock = last.clock)
    (before : Fin region.triangles.mesh.triangulation.boundary.length)
    (after : Fin other.triangles.mesh.triangulation.boundary.length)
    (start : Chain.point (other.triangles.mesh.coordinate (other.surface.exteriorCorner after).vertex) =
      Chain.point (region.triangles.mesh.coordinate (region.surface.exteriorCorner before).next.vertex))
    (finish : Chain.point (other.triangles.mesh.coordinate (other.surface.exteriorCorner after).next.vertex) =
      Chain.point (region.triangles.mesh.coordinate (region.surface.exteriorCorner before).vertex)) :
    let initial := sources.jets.smoothCoefficient sources.connection first.grid before false
    let terminal := sources.jets.smoothCoefficient sources.connection first.grid before true
    first.smoothAtInTurns before + last.smoothAtInTurns after =
      ((1 / 2 : Rational) ^ first.clock.depth * ((initial 0 + terminal 0) - (initial 1 + terminal 1))) /
        first.period := by
  rw [first.smoothAtInTurns_eq before, last.smoothAtInTurns_eq after]
  have samePeriod : last.period = first.period :=
    last.period_eq.trans ((congrArg Quadrature.fullTurnDenominator sharedGrid.symm).trans first.period_eq.symm)
  rw [← sharedGrid, ← sharedClock, samePeriod]
  let a := sources.jets.smoothAt sources.connection first.grid first.clock before
  let b := otherSources.jets.smoothAt otherSources.connection first.grid first.clock after
  have correction := sources.jets.smoothAt_add_reverse_eq otherSources.jets sources.connection
    otherSources.connection first.grid first.clock before after start finish
  calc
    a / first.period + b / first.period = (a + b) / first.period := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := congrArg (fun raw => raw / first.period) correction

/-- The absolute raw Green discrepancy of these exact area and connection observations. -/
@[expose] def greenResidual (observed : PeriodObservation sources periodDepth nativeDepth) : Rational :=
  Fraction.abs (observed.totals.area + observed.totals.connection)

/-- The raw discrepancy against independently counted Euler turns after removing the same connection. -/
@[expose] def windingResidual (observed : PeriodObservation sources periodDepth nativeDepth) : Rational :=
  Fraction.abs (observed.totals.smooth - observed.totals.connection + observed.totals.corners -
    (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) * observed.period)

/-- The exact Green discrepancy has the original cell and actual paired seam bound. -/
theorem green_bound (observed : PeriodObservation sources periodDepth nativeDepth)
    (charts : (cell : Triangles.Surface.SquareCell region.triangles) →
      RationalMap.Expressions (region.surface.squareMap cell)) :
    observed.greenResidual ≤ region.surface.squareGreenBound charts sources.curvature sources.admission
      observed.grid observed.clock + (1 / 2 : Rational) ^ observed.clock.depth *
      Fraction.abs (region.surface.readSquareSeamCorrection sources.curvature observed.grid) := by
  unfold greenResidual
  rw [observed.totals.area_eq, observed.totals.connection_eq,
    sources.jets.readConnection_eq sources.curvature sources.admission]
  exact region.surface.readSquareCurvature_add_exterior_le charts
    sources.curvature sources.admission observed.grid observed.clock

/-- The exact observed Green and winding comparisons pay the requested squared Euler error. -/
theorem paid (observed : PeriodObservation sources periodDepth nativeDepth) (request : Observation.Request)
    (green : observed.greenResidual ≤ Square.pairTarget 4 1 request.targetSq)
    (winding : observed.windingResidual ≤ Square.pairTarget 4 1 request.targetSq) :
    (observed.total - (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq :=
  paidPeriodEuler observed.totals.area observed.totals.smooth observed.totals.corners
    (observed.totals.smooth - observed.totals.connection)
    observed.totals.connection observed.period (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)
    4 request.targetSq (by decide +kernel) (observed.grid.four_le_fullTurnDenominator.trans_eq observed.period_eq.symm)
    request.positive (by ring1) green winding

set_option genInjectivity false in
/-- The two exact decisions on the same original observations and computed rational request radius. -/
structure Payments (observed : PeriodObservation sources periodDepth nativeDepth)
    (request : Observation.Request) where
  /-- The common rational radius tested against both original residuals. -/
  radius : Rational
  /-- The computed radius comes from the original squared request. -/
  radius_eq : radius = Square.pairTarget 4 1 request.targetSq
  /-- The exact first residual comparison. -/
  green : Decidable (observed.greenResidual ≤ radius)
  /-- The exact second residual comparison. -/
  winding : Decidable (observed.windingResidual ≤ radius)

/-- Check the same original observations against both exact residual budgets. -/
def checkRequest (observed : PeriodObservation sources periodDepth nativeDepth) (request : Observation.Request) :
    Payments observed request :=
  let radius := Square.pairTarget 4 1 request.targetSq
  ⟨radius, rfl, inferInstance, inferInstance⟩

end PeriodObservation

set_option genInjectivity false in
/-- The original finite metric and fan checks required to read one checked polygon.

An obstruction retains the original witness or complete unresolved
inventory. A successful preparation retains all original sources and
exact admissions before any accuracy grid is selected.
-/
inductive PeriodPreparation (region : Region loops) (metric : Field) (metricDepth : Nat) where
  /-- An original physical point provably violates the selected metric's admission conditions. -/
  | invalid (inspection : region.surface.SquareMetricInspection metric metricDepth)
      (index : Fin (region.triangles.faces.length * 3))
      (point : Point Rational)
      (inside : region.surface.squareImage (Triangles.Surface.squareCellOfCode region.triangles index) point)
      (violation : ¬ metric.Admitted point)
  /-- The original metric inventory could not resolve every cell within the supplied depth. -/
  | metric (inspection : region.surface.SquareMetricInspection metric metricDepth) (outcome : inspection.Outcome)
      (unresolved : match outcome with | .inconclusive .. => True | _ => False)
  /-- The original affine vertex fan failed the recorded local winding check. -/
  | winding {producer : region.surface.SquareMetricTest metric metricDepth}
      (inspection : region.surface.SquareMetricInspection metric metricDepth producer) (paid : inspection.Certified)
      (attempt : region.WindingCheck) (vertex : Fin region.triangles.mesh.vertices.length)
      (failed : ¬ (attempt.fans.values.get vertex).Accepted)
  /-- The original polygon, field, exact source jets and all required finite admission data. -/
  | ready (sources : PeriodSources region metric metricDepth)

/-- Check the selected metric and original polygon fans before observing any accuracy-dependent grid. -/
@[noinline] def preparePeriod (region : Region loops) (metric : Field) (metricDepth : Nat) :
    PeriodPreparation region metric metricDepth :=
  let metricAttempt := region.surface.prepareSquareMetric metric metricDepth
  let inspection := metricAttempt.1
  match metricAttempt.2 with
  | .invalid index witness _ =>
    let cell := Triangles.Surface.squareCellOfCode region.triangles index
    let point := (region.surface.squareMap cell).eval witness.point
    let failure := Triangles.Surface.SquareMetricInspection.originalViolation index witness
    .invalid inspection index point failure.1 failure.2
  | .inconclusive reports original remaining noInvalid =>
    .metric inspection (.inconclusive reports original remaining noInvalid) True.intro
  | .certified paid =>
    let winding := region.checkWinding
    match winding.result with
    | .invalid vertex failed => .winding inspection paid winding vertex failed
    | .valid wound => .ready (PeriodSources.ofChecks region metric metricDepth inspection paid winding wound)

/-- Prepare the original polygon sources from already checked physical square metric admissions.

The same generated cells, native metric expression indices and winding
checker are used. The retained physical admissions are consumed directly
without reflecting the composed coefficient floors back to the original field.
-/
@[noinline] def preparePeriodOfAdmissions (region : Region loops) (metric : Field) (metricDepth : Nat)
    (admitted : (cell : Triangles.Surface.SquareCell region.triangles) →
      metric.Admission (region.surface.squareImage cell))
    (gaussian : Option (Curvature.ConstantGaussian metric) := none) : PeriodPreparation region metric metricDepth :=
  let checked := region.surface.squareMetricOfAdmissions metric metricDepth admitted
  let winding := region.checkWinding
  match winding.result with
  | .invalid vertex failed => .winding checked.2.val checked.2.property winding vertex failed
  | .valid wound => .ready
    (PeriodSources.ofAccepted region metric metricDepth checked.1 checked.2.val checked.2.property
      admitted winding wound gaussian)

set_option genInjectivity false in
/-- Exact payment or the complete bounded attempt of the original checked polygon.

Successful and unresolved comparisons retain the same signed observations,
metric inventory, winding checks, original geometry and finite depths.
-/
inductive PeriodOutcome (region : Region loops) (metric : Field) (request : Observation.Request)
    (metricDepth periodDepth nativeDepth : Nat) where
  /-- The selected field violates an original metric condition on its original physical square. -/
  | invalid (inspection : region.surface.SquareMetricInspection metric metricDepth)
      (index : Fin (region.triangles.faces.length * 3))
      (point : Point Rational)
      (inside : region.surface.squareImage (Triangles.Surface.squareCellOfCode region.triangles index) point)
      (violation : ¬ metric.Admitted point)
  /-- Retain the entire original inventory when the metric depth leaves unresolved cases. -/
  | metric (inspection : region.surface.SquareMetricInspection metric metricDepth) (outcome : inspection.Outcome)
      (unresolved : match outcome with | .inconclusive .. => True | _ => False)
  /-- The retained original affine fan did not pay its geometry checks at the reported vertex. -/
  | winding {producer : region.surface.SquareMetricTest metric metricDepth}
      (inspection : region.surface.SquareMetricInspection metric metricDepth producer) (paid : inspection.Certified)
      (attempt : region.WindingCheck) (vertex : Fin region.triangles.mesh.vertices.length)
      (failed : ¬ (attempt.fans.values.get vertex).Accepted)
  /-- The exact original signed observations pay both checked comparisons. -/
  | paid (sources : PeriodSources region metric metricDepth)
      (observed : PeriodObservation sources periodDepth nativeDepth)
      (target : Rational) (target_eq : target = Square.pairTarget 4 1 request.targetSq)
      (green : observed.greenResidual ≤ target) (winding : observed.windingResidual ≤ target)
  /-- Retain the exact residuals and failure of one of the same two finite comparisons. -/
  | inconclusive (sources : PeriodSources region metric metricDepth)
      (observed : PeriodObservation sources periodDepth nativeDepth)
      (target : Rational) (target_eq : target = Square.pairTarget 4 1 request.targetSq)
      (green : Decidable (observed.greenResidual ≤ target)) (winding : Decidable (observed.windingResidual ≤ target))
      (failed : ¬ (observed.greenResidual ≤ target ∧ observed.windingResidual ≤ target))

/-- Try a finite metric check and exact finite signed reading of the original accepted polygon. -/
@[noinline] def readPeriod (region : Region loops) (metric : Field) (request : Observation.Request)
    (metricDepth periodDepth nativeDepth : Nat) :
    PeriodOutcome region metric request metricDepth periodDepth nativeDepth :=
  match region.preparePeriod metric metricDepth with
  | .invalid inspection index point inside violation => .invalid inspection index point inside violation
  | .metric inspection outcome unresolved => .metric inspection outcome unresolved
  | .winding inspection paid attempt vertex failed => .winding inspection paid attempt vertex failed
  | .ready sources =>
    let observed := PeriodObservation.observe sources periodDepth nativeDepth
    let payment := observed.checkRequest request
    match payment.green, payment.winding with
    | .isTrue first, .isTrue last => .paid sources observed payment.radius payment.radius_eq first last
    | .isFalse refutes, _ =>
      .inconclusive sources observed payment.radius payment.radius_eq payment.green payment.winding
        (fun both => refutes both.1)
    | _, .isFalse refutes =>
      .inconclusive sources observed payment.radius payment.radius_eq payment.green payment.winding
        (fun both => refutes both.2)

set_option genInjectivity false in
/-- The original rational loop description retains either its failed geometry check or its actual period attempt. -/
inductive LoopsPeriodOutcome (loops : List (List (Point Rational))) (metric : Field) (request : Observation.Request)
    (metricDepth periodDepth nativeDepth : Nat) where
  /-- Keep the exact witnessed or unresolved finite geometry result. -/
  | geometry (attempt : Region.Preparation loops) (unaccepted : match attempt with
      | .ready _ => False
      | _ => True)
  /-- Keep the accepted original polygon and the outcome at the same selected metric and finite depths. -/
  | observed (region : Region loops) (attempt : PeriodOutcome region metric request metricDepth periodDepth nativeDepth)

/-- Prepare the original directed polygon loops and try to read the three signed terms for the selected metric. -/
@[noinline] def readLoops (loops : List (List (Point Rational))) (metric : Field) (request : Observation.Request)
    (metricDepth periodDepth nativeDepth : Nat) :
    LoopsPeriodOutcome loops metric request metricDepth periodDepth nativeDepth :=
  match Region.prepare loops with
  | .ready region => .observed region (region.readPeriod metric request metricDepth periodDepth nativeDepth)
  | .sweep attempt unaccepted => .geometry (.sweep attempt unaccepted) True.intro
  | .triangles sweep triangles attempt unaccepted =>
    .geometry (.triangles sweep triangles attempt unaccepted) True.intro
  | .separation sweep triangles surface pair violation =>
    .geometry (.separation sweep triangles surface pair violation) True.intro
  | .exterior sweep triangles surface attempt unaccepted =>
    .geometry (.exterior sweep triangles surface attempt unaccepted) True.intro

end Purelib.Geometry.Rational.Polygon.Vertical.Region

end
