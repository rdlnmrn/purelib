module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Select the independent grids for the original polygon Green readings -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Triangles.Surface (SquareCell SquareGreenRates squareCells)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}

set_option genInjectivity false in
/-- The original cell Green rates cached in the retained polygon square order.

Each row keeps its exact original cell, map, curvature expression and
admission. Its spatial rate can be evaluated on any supplied auxiliary
period grid without rederiving the physical bounds.
-/
public structure PeriodSources.Green (sources : PeriodSources region metric metricDepth) where
  /-- The physical expressions of the actual original square charts. -/
  charts : (cell : SquareCell region.triangles) → RationalMap.Expressions (region.surface.squareMap cell)
  /-- The original local rate pair for every generated square. -/
  rows : List ((cell : SquareCell region.triangles) ×
    SquareGreenRates region.surface cell (charts cell) sources.curvature (sources.admission cell))
  /-- The stored list comes from the exact chart and original ordered cell inventory. -/
  rows_eq : rows = (squareCells region.triangles).map (fun cell =>
    ⟨cell, region.surface.squareGreenRates cell (charts cell) sources.curvature (sources.admission cell)⟩)

namespace PeriodSources.Green

variable {sources : PeriodSources region metric metricDepth}

/-- Cache the original polygon's exact Green rates once for its selected metric and admitted charts. -/
@[noinline] public def prepare (sources : PeriodSources region metric metricDepth) : sources.Green :=
  let charts (cell : SquareCell region.triangles) := RationalMap.Expressions.ofMap (region.surface.squareMap cell)
  let rates := (squareCells region.triangles).map (fun cell =>
    let chart := Thunk.mk fun _ => charts cell
    ⟨cell, region.surface.squareGreenRatesDeferred cell chart sources.curvature (sources.admission cell)⟩)
  ⟨charts, rates, Map.map_congr_left (fun cell _ => by
    dsimp only
    rw [region.surface.squareGreenRatesDeferred_eq]
    rfl)⟩

/-- The original determinant defect rate summed over the original polygon squares. -/
public def periodRate (green : sources.Green) : Rational :=
  (green.rows.map fun row => row.2.periodRate).sum

/-- The actual spatial Green rate and signed seam correction on the chosen original period grid. -/
public def clockRate (green : sources.Green) (grid : Quadrature) : Rational :=
  (green.rows.map fun row => row.2.nativeRate grid).sum +
    Fraction.abs (region.surface.readSquareSeamCorrection sources.curvature grid)

/-- Choose a finite stage from a rational multiplier and positive target radius. -/
private abbrev depthFor := Plane.Metric.Turning.Period.Budget.halfDepth

/-- Every later stage pays the same original scalar dyadic error. -/
private abbrev rate_paid := Plane.Metric.Turning.Period.Budget.halfDepth_paid

/-- Use half the positive Green allocation to select the original auxiliary period grid. -/
public def periodDepth (green : sources.Green) (radius : Rational) : Nat :=
  depthFor green.periodRate (radius / 2)

/-- Use the other half to select the original spatial grid after the period grid has been retained. -/
public def clockDepth (green : sources.Green) (grid : Quadrature) (radius : Rational) : Nat :=
  depthFor (green.clockRate grid) (radius / 2)

/-- The original Green budget separates exactly into its independently scaled rates.

The two rates come from the cached original square rows and the original
signed paired endpoint sum on the same auxiliary grid.
-/
public theorem budget_eq (green : sources.Green) (grid clock : Quadrature) :
    region.surface.squareGreenBound green.charts sources.curvature sources.admission grid clock +
      (1 / 2 : Rational) ^ clock.depth *
        Fraction.abs (region.surface.readSquareSeamCorrection sources.curvature grid) =
      green.periodRate * (1 / 2 : Rational) ^ grid.depth + green.clockRate grid * (1 / 2 : Rational) ^ clock.depth := by
  let rate (cell : SquareCell region.triangles) :=
    region.surface.squareGreenRates cell (green.charts cell) sources.curvature (sources.admission cell)
  let cells := squareCells region.triangles
  let periodWidth := (1 / 2 : Rational) ^ grid.depth
  let nativeWidth := (1 / 2 : Rational) ^ clock.depth
  let periodSum := (cells.map fun cell => (rate cell).periodRate).sum
  let nativeSum := (cells.map fun cell => (rate cell).nativeRate grid).sum
  let seam := Fraction.abs (region.surface.readSquareSeamCorrection sources.curvature grid)
  have periodRead : green.periodRate = periodSum := by
    unfold periodRate
    rw [green.rows_eq, Map.map_map]
    rfl
  have clockRead : green.clockRate grid = nativeSum + seam := by
    unfold clockRate
    rw [green.rows_eq, Map.map_map]
    rfl
  rw [region.surface.squareGreenBound_rate_eq]
  change periodSum * periodWidth + nativeSum * nativeWidth + nativeWidth * seam =
      green.periodRate * periodWidth + green.clockRate grid * nativeWidth
  rw [periodRead, clockRead]
  ring1

/-- The actual area and exterior connection pay any positive Green allocation at sufficiently fine selected depths.

The original observation retains both grids and the same selected metric
and physical source expressions. Either depth may be increased for an
independent winding estimate.
-/
public theorem paid (green : sources.Green) {periodStage clockStage : Nat}
    (observed : PeriodObservation sources periodStage clockStage) {radius : Rational} (positive : 0 < radius)
    (periodLater : green.periodDepth radius ≤ observed.grid.depth)
    (clockLater : green.clockDepth observed.grid radius ≤ observed.clock.depth) :
    observed.greenResidual ≤ radius := by
  have halfPositive : 0 < radius / 2 := Field.div_pos_direct positive (by decide +kernel)
  have periodPaid := rate_paid green.periodRate (radius / 2) halfPositive periodLater
  have clockPaid := rate_paid (green.clockRate observed.grid) (radius / 2) halfPositive clockLater
  refine ((observed.green_bound green.charts).trans_eq (green.budget_eq observed.grid observed.clock)).trans ?_
  refine (Arithmetic.add_le_add_direct periodPaid clockPaid).trans_eq ?_
  calc
    _ = (radius / 2) * 2 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 2 (by decide +kernel)

end PeriodSources.Green

end Purelib.Geometry.Rational.Polygon.Vertical.Region
