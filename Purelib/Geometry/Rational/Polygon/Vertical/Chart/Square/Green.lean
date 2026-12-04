module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Metric
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Enclosure
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.OneForm.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Direct rational-period Green estimates of the original generated polygon square charts -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}

set_option genInjectivity false in
/-- Original cell Green error rates on separate auxiliary period and native clocks.

The period rate uses the exact original metric determinant and physical
exterior defect bounds. The native rate uses the same actual pulled
one-form evaluations on the chosen auxiliary grid.
-/
structure SquareGreenRates (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (_admission : metric.Admission (surface.squareImage cell)) where
  /-- The original coefficient governing the auxiliary period discrepancy. -/
  periodRate : Rational
  /-- The original native chart rate for each supplied auxiliary grid. -/
  nativeRate : QuarterPeriod.Quadrature → Rational
  /-- The same actual chart area and exact oriented box connection pay these rates. -/
  paid : ∀ grid clock : QuarterPeriod.Quadrature,
    Fraction.abs ((Mesh.uniform Box.unit clock.depth).reading (Period.mappedCurvature chart original grid) +
      Period.directedPeriod Box.unit chart original grid clock.cells) ≤
      periodRate * (1 / 2 : Rational) ^ grid.depth + nativeRate grid * (1 / 2 : Rational) ^ clock.depth

/-- Derive the original Green rates with a shared deferred chart expression.

The period rate uses the physical determinant and defect bounds. The
native rate forces and reuses the chart expression when it needs the
pulled-back connection coefficients.
-/
@[noinline] def squareGreenRatesDeferred (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : Thunk (RationalMap.Expressions (surface.squareMap cell)))
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell)) :
    SquareGreenRates surface cell chart.get original admission := by
  let map := surface.squareMap cell
  let coordinates := surface.squareCoordinateFloors cell
  let ambient := surface.squareEnclosure cell coordinates
  let coefficientFloors := Period.connectionFloors original admission
  have defined (tag : Canonical) (inside : Box.unit.Contains tag) : map.Defined ⟨tag.re, tag.im⟩ :=
    surface.squareMap_defined cell ⟨tag.re, tag.im⟩ inside
  have image (tag : Canonical) (inside : Box.unit.Contains tag) :
      surface.squareImage cell (map.eval ⟨tag.re, tag.im⟩) := ⟨⟨tag.re, tag.im⟩, inside, rfl⟩
  have admitted (tag : Canonical) (inside : Box.unit.Contains tag) :
      metric.Admitted (map.eval ⟨tag.re, tag.im⟩) := admission.admitted _ (image tag inside)
  let floors (time : Rational) :
      {lower : VectorData Rational 2 //
        RationalMap.DenominatorFloors Box.unit (Period.pulledForms chart.get original time) lower} :=
    let physical := vectorOfFn fun direction => (coefficientFloors time direction).val
    RationalMap.pullbackFormFloors Box.unit chart.get (Curvature.Expressions.Density.periodConnection original time)
      coordinates.val coordinates.property defined physical
      (fun index => by
        dsimp only [physical]
        rw [vectorOfFn_apply]
        exact (coefficientFloors time index).property.1)
      (fun tag inside index => by
        dsimp only [physical]
        rw [vectorOfFn_apply]
        exact (coefficientFloors time index).property.2 _ (image tag inside))
  let lower := min admission.determinantLower 1
  let upper := admission.determinantDenominator.magnitudeCeiling ambient.val ambient.property
  let defect := Period.defectCeiling original admission ambient.val ambient.property
  let area := signedArea (triangles.faces[cell.1.val]'cell.1.isLt)
  have areaPositive : 0 < area := surface.positive cell.1
  have unitPositive : (0 : Rational) < 1 := by decide
  have fractionPositive : (0 : Rational) < 1 / 27 :=
    Fraction.Order.Field.div_pos_direct unitPositive (by decide)
  have bounds (tag : Canonical) (inside : Box.unit.Contains tag) :
      let physical := map.eval ⟨tag.re, tag.im⟩
      lower ≤ connection.determinant.eval (environment physical) ∧
        connection.determinant.eval (environment physical) ≤ upper.val := by
    let physical := map.eval ⟨tag.re, tag.im⟩
    have domain := (admitted tag inside).1
    dsimp only
    constructor
    · exact (Basic.min_le_left _ _).trans ((admission.determinant.property.2 physical (image tag inside)).trans_eq
        (connection.determinant_eval physical domain).symm)
    · rw [connection.determinant_eq]
      exact (Basic.le_max_left _ _).trans (upper.property.2 physical (image tag inside))
  have defectBound (tag : Canonical) (inside : Box.unit.Contains tag) :
      Fraction.abs (Curvature.Expressions.Density.periodExteriorDefectScale
        (Curvature.Values.ofExpressions connection _ (admitted tag inside)).differential) *
        Fraction.abs (chart.get.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤
          defect.val * area := by
    have nativePositive : 0 < chart.get.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) :=
      (Arithmetic.mul_pos_direct areaPositive fractionPositive).trans_le
        (surface.squareDeterminantFloor cell chart.get ⟨tag.re, tag.im⟩ inside)
    rw [abs_of_nonnegative nativePositive.le]
    exact Arithmetic.mul_le_mul_direct (defect.property.2 _ (image tag inside))
      (surface.squareDeterminantUpper cell chart.get ⟨tag.re, tag.im⟩ inside) nativePositive.le defect.property.1
  let periodRate := Box.Content.boxContent Box.unit * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * upper.val)) *
    (defect.val * area)
  let nativeRate (grid : QuarterPeriod.Quadrature) := Period.directScale Box.unit chart.get original grid floors
  refine ⟨periodRate, nativeRate, ?_⟩
  intro grid clock
  have paid := Period.uniform_curvature_add_directed_le Box.unit chart.get original grid clock defined admitted floors
    (Basic.lt_min admission.determinant.property.1 unitPositive) (Basic.min_le_right _ _) bounds defectBound
  change _ ≤ periodRate * (1 / 2 : Rational) ^ grid.depth + nativeRate grid * (1 / 2 : Rational) ^ clock.depth
  exact paid.trans_eq (by dsimp only [periodRate, nativeRate]; ring1)

/-- Derive the exact reusable Green rates from the original chart and its admitted physical metric. -/
@[noinline] def squareGreenRates (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell)) :
    SquareGreenRates surface cell chart original admission :=
  surface.squareGreenRatesDeferred cell (Thunk.mk fun _ => chart) original admission

/-- The deferred and supplied chart expressions give the same original Green-rate record. -/
theorem squareGreenRatesDeferred_eq (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : Thunk (RationalMap.Expressions (surface.squareMap cell)))
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell)) :
    surface.squareGreenRatesDeferred cell chart original admission =
      surface.squareGreenRates cell chart.get original admission :=
  (rfl)

/-- Read the exact paid Green estimate at two supplied original grids. -/
@[noinline] def squareGreen (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    {payment : Rational // 0 ≤ payment ∧
      Fraction.abs ((Mesh.uniform Box.unit clock.depth).reading (Period.mappedCurvature chart original grid) +
        Period.directedPeriod Box.unit chart original grid clock.cells) ≤ payment} :=
  let rates := surface.squareGreenRates cell chart original admission
  let saved := rates.paid grid clock
  ⟨_, (Arithmetic.abs_nonneg_direct _).trans saved, saved⟩

/-- The original local Green payment is the sum of its two independently scaled rates. -/
theorem squareGreen_rate_eq (surface : triangles.Surface) (cell : SquareCell triangles)
    (chart : RationalMap.Expressions (surface.squareMap cell))
    (original : Curvature.Expressions connection) (admission : metric.Admission (surface.squareImage cell))
    (grid clock : QuarterPeriod.Quadrature) :
    let rates := surface.squareGreenRates cell chart original admission
    (surface.squareGreen cell chart original admission grid clock).val =
      rates.periodRate * (1 / 2 : Rational) ^ grid.depth + rates.nativeRate grid * (1 / 2 : Rational) ^ clock.depth :=
  (rfl)

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
