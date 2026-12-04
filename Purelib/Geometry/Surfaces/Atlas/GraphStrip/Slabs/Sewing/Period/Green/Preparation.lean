module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Green
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period

/-! # Select grids for the original sewn Green estimate -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Data.List.Rat.Linear (sum_add sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Preparation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside} {metric : Field}
  {sources : PeriodSources layout metric} {grid clock : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- One generated cell's preparation and its Green bounds for the exact original source tables. -/
public structure PeriodSources.CellGreen (sources : PeriodSources layout metric)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) where
  /-- The depth used to prepare the actual generated cell. -/
  depth : Nat
  /-- The original local chart domain used for the Green estimate. -/
  checked : Prepared ((layout.banks bank).stripAt cell) [] depth
  /-- The cell bounds use the same original metric and chart sources as the eventual observations. -/
  bounds : PeriodGreenBounds checked sources.curvatureExpressions (sources.cellChart bank cell)
    (sources.cellAdmission bank cell)

/-- The finite vector of retained Green bounds from the original banks and their generated cells. -/
public abbrev PeriodSources.Green (sources : PeriodSources layout metric) :=
  DependentVector (fun bank : Fin bankCount => DependentVector (sources.CellGreen bank))

namespace PeriodSources.Green

/-- Derive the original cell Green bounds from its input bank's retained inspection and chart. -/
@[noinline] public def ofBanks (sources : PeriodSources layout metric)
    (banks : (bank : Fin bankCount) → (depth : Nat) × Prepared (strips bank) (cuts bank) depth)
    (box : Box) (enclosed : ∀ bank point, (strips bank).Contains point → box.Contains ⟨point.x, point.y⟩) :
    sources.Green :=
  DependentVector.ofFn fun bank =>
    let original := (banks bank).2
    let uniform := original.inspection.uniformBounds original.paid
    DependentVector.ofFn fun cell =>
      let selected := uniform.prepareCell (layout.banks bank) cell (layout.regular bank)
      let bound := PeriodGreenBounds.ofMetric selected.2 sources.curvatureExpressions
        (sources.cellChart bank cell) (sources.cellAdmission bank cell) box
        (fun point mem => enclosed bank point ((layout.banks bank).contains_parent cell mem))
      ⟨selected.1, selected.2, bound⟩

/-- The sum of the original cell rates for the period error, independent of both observation grids. -/
public def periodRate (bounds : sources.Green) : Rational :=
  (List.ofFn fun bank => (List.ofFn fun cell => ((bounds.get bank).get cell).bounds.scale).sum).sum

/-- The exact spatial rate of the original chart data and the original seam endpoint correction. -/
public def clockRate (bounds : sources.Green) (grid : QuarterPeriod.Quadrature) : Rational :=
  (List.ofFn fun bank => (List.ofFn fun cell => PeriodGreen.directScale
    ((bounds.get bank).get cell).checked (sources.cellAdmission bank cell) (sources.cellChart bank cell)
    sources.curvatureExpressions grid).sum).sum + sources.cellSeamMagnitude grid

/-- A nonzero rational tolerance selects a finite dyadic stage from a rational error rate. -/
private abbrev depthFor := Plane.Metric.Turning.Period.Budget.halfDepth

/-- Every later dyadic stage pays the same scalar error. -/
private abbrev rate_paid := Plane.Metric.Turning.Period.Budget.halfDepth_paid

/-- Use half of a positive Green allocation to select the common period grid. -/
public def periodDepth (bounds : sources.Green) (radius : Rational) : Nat :=
  depthFor bounds.periodRate (radius / 2)

/-- Reserve the other half for the actual spatial and boundary rates on the selected period grid. -/
public def clockDepth (bounds : sources.Green) (grid : QuarterPeriod.Quadrature) (radius : Rational) : Nat :=
  depthFor (bounds.clockRate grid) (radius / 2)

/-- Pull a common factor outside a finite sum over the original bounded index. -/
private theorem sum_scale {count : Nat} (read : Fin count → Rational) (scale : Rational) :
    (List.ofFn fun index => read index * scale).sum = (List.ofFn read).sum * scale := by
  have pulled := sum_mul_right read scale (List.ofFn fun index : Fin count => index)
  rw [map_ofFn, map_ofFn] at pulled
  exact pulled

/-- Split the finite sum of the two exactly observed rates. -/
private theorem sum_two {count : Nat} (first last : Fin count → Rational) :
    (List.ofFn fun index => first index + last index).sum = (List.ofFn first).sum + (List.ofFn last).sum := by
  have split := sum_add first last (List.ofFn fun index : Fin count => index)
  rw [map_ofFn, map_ofFn, map_ofFn] at split
  exact split

/-- The original chart areas and exterior connection pay a selected positive Green allocation.

Later auxiliary and boundary stages can be chosen for another constraint.
The observation proof ties both rates to exactly the same reusable sources.
-/
public theorem paid (bounds : sources.Green) (samples : PeriodSamples region metric grid clock clock.depth)
    (sameSources : samples.toPeriodSources = sources) {radius : Rational} (positive : 0 < radius)
    (periodLater : bounds.periodDepth radius ≤ grid.depth)
    (clockLater : bounds.clockDepth grid radius ≤ clock.depth) :
    Fraction.abs (samples.rawCurvature + samples.rawConnection) ≤ radius := by
  cases sameSources
  let per (bank : Fin bankCount) (cell : (layout.banks bank).Cell) := ((bounds.get bank).get cell).bounds.scale
  let space (bank : Fin bankCount) (cell : (layout.banks bank).Cell) := PeriodGreen.directScale
    ((bounds.get bank).get cell).checked (samples.toPeriodSources.cellAdmission bank cell)
    (samples.toPeriodSources.cellChart bank cell) samples.curvatureExpressions grid
  let periodWidth := (1 / 2 : Rational) ^ grid.depth
  let clockWidth := (1 / 2 : Rational) ^ clock.depth
  let payment (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :=
    periodWidth * per bank cell + space bank cell * clockWidth
  have localPaid (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
      Fraction.abs (((samples.areas.get bank).get cell).total + samples.cellConnection bank cell) ≤
        payment bank cell :=
    let saved := (bounds.get bank).get cell
    samples.cellGreen_le bank cell saved.checked saved.bounds
  have bound := samples.green_le payment localPaid
  let periodBank (bank : Fin bankCount) := (List.ofFn (per bank)).sum
  let spaceBank (bank : Fin bankCount) := (List.ofFn (space bank)).sum
  have bankPayment (bank : Fin bankCount) :
      (List.ofFn (payment bank)).sum = periodBank bank * periodWidth + spaceBank bank * clockWidth := by
    have reorder : List.ofFn (payment bank) = List.ofFn (fun cell =>
        per bank cell * periodWidth + space bank cell * clockWidth) := by
      apply ofFn_congr
      intro cell
      unfold payment
      ring1
    rw [reorder, sum_two, sum_scale, sum_scale]
  have payments : (List.ofFn fun bank => (List.ofFn (payment bank)).sum).sum =
      (List.ofFn periodBank).sum * periodWidth + (List.ofFn spaceBank).sum * clockWidth := by
    rw [ofFn_congr bankPayment, sum_two, sum_scale, sum_scale]
  have means : (List.ofFn periodBank).sum = bounds.periodRate := by
    unfold periodRate periodBank per
    rfl
  have rate : (List.ofFn spaceBank).sum + samples.toPeriodSources.cellSeamMagnitude grid = bounds.clockRate grid := by
    unfold clockRate spaceBank space
    rfl
  rw [payments, means] at bound
  have addition : bounds.periodRate * periodWidth + (List.ofFn spaceBank).sum * clockWidth +
      clockWidth * samples.toPeriodSources.cellSeamMagnitude grid =
      bounds.periodRate * periodWidth + bounds.clockRate grid * clockWidth := by
    rw [← rate]
    ring1
  rw [addition] at bound
  have halfPositive : 0 < radius / 2 := Field.div_pos_direct positive (by decide +kernel)
  have quarterPaid := rate_paid bounds.periodRate (radius / 2) halfPositive periodLater
  have spatialPaid := rate_paid (bounds.clockRate grid) (radius / 2) halfPositive clockLater
  refine bound.trans ((Arithmetic.add_le_add_direct quarterPaid spatialPaid).trans_eq ?_)
  calc
    _ = (radius / 2) * 2 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 2 (by decide +kernel)

/-- Select common finite grids and read the original signed terms against the sewn Euler count.

The winding estimate pays its share on sufficiently fine common grids. It
uses the same stored geometric sources as the Green estimate, and can
supply a clock threshold depending on the selected period grid.
-/
@[noinline] public def readFromWinding (bounds : sources.Green) (region : Region prepared inside)
    (request : Observation.Request) (periodFloor : Nat)
    (clockFloor : ∀ grid : QuarterPeriod.Quadrature, periodFloor ≤ grid.depth → Nat)
    (winding : ∀ (grid clock : QuarterPeriod.Quadrature)
      (samples : PeriodSamples region metric grid clock clock.depth) (enough : periodFloor ≤ grid.depth),
      samples.toPeriodSources = sources → clockFloor grid enough ≤ clock.depth →
      Fraction.abs (samples.rawAngular + samples.rawCorners -
        (layout.triangulation.eulerCharacteristic : Rational) * samples.divisor) ≤
        Square.pairTarget 4 1 request.targetSq) :
    PaidPeriodReading region metric request := by
  let radius := Square.pairTarget 4 1 request.targetSq
  have positive : 0 < radius := Square.pairTarget_pos (by decide +kernel) (by decide +kernel) request.positive
  let periodStage := max (bounds.periodDepth radius) periodFloor
  let grid := QuarterPeriod.Quadrature.build periodStage
  have greenPeriod : bounds.periodDepth radius ≤ grid.depth :=
    (Data.Nat.Order.le_max_left _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  have windingPeriod : periodFloor ≤ grid.depth :=
    (Data.Nat.Order.le_max_right _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  let clockStage := max (bounds.clockDepth grid radius) (clockFloor grid windingPeriod)
  let clock := QuarterPeriod.Quadrature.build clockStage
  have greenClock : bounds.clockDepth grid radius ≤ clock.depth :=
    (Data.Nat.Order.le_max_left _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  have windingClock : clockFloor grid windingPeriod ≤ clock.depth :=
    (Data.Nat.Order.le_max_right _ _).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  let observed := PeriodSamples.observeFrom region sources grid clock clock.depth
  let greenPay := bounds.paid observed.val observed.property positive greenPeriod greenClock
  let windingPay := winding grid clock observed.val windingPeriod observed.property windingClock
  exact ⟨grid, clock, observed.val, observed.val.paid request greenPay windingPay⟩

end PeriodSources.Green

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
