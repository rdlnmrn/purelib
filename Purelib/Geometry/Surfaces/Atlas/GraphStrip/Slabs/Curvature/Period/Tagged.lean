module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period.Boundary
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart

/-! # Direct tagged Green comparison for the original graph-strip period slices -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreen

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → AxisCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}

/-- The original directed clock reads the actual physical connection for one auxiliary slice. -/
private theorem directedReading_eq_physical (regular : strip.Regular) (saved : MetricAdmission strip metric)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (time : Rational) (clock : QuarterPeriod.Quadrature) (sides : Boundary.Bank strip) :
    RationalForm.Green.directedReading strip.box
      (Density.Period.pulledForms expressions original time) clock.cells =
      (List.ofFn fun side : Boundary.Index =>
        AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection
          (fun value => QuarterPeriod.densityKernel value time))).sum := by
  unfold RationalForm.Green.directedReading
  apply congrArg List.sum
  apply Purelib.Data.List.OfFn.Basic.ofFn_congr
  intro side
  apply AxisCell.taggedReading_congr
  intro tag member
  have inside := (clock.contained member).1
  exact pulledSide_eq (original := original) rfl expressions regular side (sides.get side) tag.start
    inside.1 inside.2 time saved.admitted

/-- The period-weighted direct spatial rate reads the original graph's pulled denominator floors. -/
@[noinline] public def directScale (checked : Prepared strip cuts depth) (saved : MetricAdmission strip metric)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (grid : QuarterPeriod.Quadrature) : Rational :=
  Density.Period.directScale strip.box expressions original grid (pulledFloors checked expressions original saved)

/-- The weighted rate reads the same generic chart estimate with the original admitted floors. -/
public theorem directScale_eq (checked : Prepared strip cuts depth) (saved : MetricAdmission strip metric)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (grid : QuarterPeriod.Quadrature) :
    directScale checked saved expressions original grid =
      Density.Period.directScale strip.box expressions original grid
        (pulledFloors checked expressions original saved) := (rfl)

/-- The exact weighted direct spatial rate is nonnegative. -/
public theorem directScale_nonnegative (checked : Prepared strip cuts depth) (saved : MetricAdmission strip metric)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (grid : QuarterPeriod.Quadrature) : 0 ≤ directScale checked saved expressions original grid :=
  Density.Period.directScale_nonnegative strip.box expressions original grid
    (pulledFloors checked expressions original saved)

/-- Each original directed side commutes with the same finite auxiliary fold. -/
private theorem connectionReading_eq (grid clock : QuarterPeriod.Quadrature) (sides : Boundary.Bank strip) :
    AxisCell.taggedReading grid.cells (fun time =>
      (List.ofFn fun side : Boundary.Index =>
        AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection
          (fun value => QuarterPeriod.densityKernel value time))).sum) =
      (List.ofFn fun side : Boundary.Index =>
        AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection grid.density)).sum := by
  let indices := List.ofFn (fun side : Boundary.Index => side)
  let observe (side : Boundary.Index) (time : Rational) :=
    AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection
      (fun value => QuarterPeriod.densityKernel value time))
  let occurrence (side : Boundary.Index) (cell : AxisCell) := cell.signedLength * observe side cell.start
  have ofFn (term : Boundary.Index → Rational) : List.ofFn term = indices.map term :=
    (map_ofFn (function := fun side : Boundary.Index => side) (transform := term)).symm
  have same (time : Rational) : (List.ofFn fun index : Boundary.Index => observe index time) =
      indices.map (fun index => observe index time) := ofFn (fun index => observe index time)
  calc
    _ = (grid.cells.map fun cell => (indices.map fun side => occurrence side cell).sum).sum := by
      change (grid.cells.map fun cell =>
        cell.signedLength * (List.ofFn fun side => observe side cell.start).sum).sum = _
      apply sum_congr
      intro cell _
      rw [same]
      calc
        _ = (indices.map fun side => observe side cell.start * cell.signedLength).sum := by
          rw [sum_mul_right, Fraction.Field.mul_comm]
        _ = _ := by
          apply sum_congr
          intro side _
          exact Fraction.Field.mul_comm _ _
    _ = (indices.map fun side => (grid.cells.map (occurrence side)).sum).sum :=
      sum_swap occurrence indices grid.cells
    _ = _ := by
      rw [ofFn (fun side : Boundary.Index =>
        AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection grid.density))]
      apply sum_congr
      intro side _
      exact (sideReading_eq_period (connection := connection) clock grid (sides.get side)).symm

/-- The actual chart's oriented box fold agrees with the same original physical graph sides. -/
public theorem directedPeriod_eq_connection (regular : strip.Regular) (saved : MetricAdmission strip metric)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (grid clock : QuarterPeriod.Quadrature) (sides : Boundary.Bank strip) :
    Density.Period.directedPeriod strip.box expressions original grid clock.cells =
      (List.ofFn fun side : Boundary.Index =>
        AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection grid.density)).sum := by
  change AxisCell.taggedReading grid.cells (fun time =>
    RationalForm.Green.directedReading strip.box
      (Density.Period.pulledForms expressions original time) clock.cells) = _
  rw [← connectionReading_eq grid clock sides]
  apply AxisCell.taggedReading_congr
  intro time _
  exact directedReading_eq_physical regular saved expressions original time.start clock sides

/-- Pay the original auxiliary exterior against the actual physical connection, without reciprocal models.

Both spatial readings use the same native dyadic depth while the common
period retains its own independent tags and weights. The numerical bound
is an exact finite fold of the corresponding local derivative estimates.
-/
public theorem uniform_period_exterior_sub_connection_le (checked : Prepared strip cuts depth)
    (saved : MetricAdmission strip metric) (expressions : RationalMap.Expressions strip.forward)
    (original : Curvature.Expressions connection) (grid clock : QuarterPeriod.Quadrature)
    (sides : Boundary.Bank strip) :
    let mesh := Mesh.uniform strip.box clock.depth
    Fraction.abs
      (mesh.reading (fun tag => Density.Period.exteriorAt original grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) -
        (List.ofFn fun side : Boundary.Index =>
          AxisCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection grid.density)).sum) ≤
      directScale checked saved expressions original grid * (1 / 2 : Rational) ^ clock.depth := by
  have paid := Density.Period.uniform_period_exterior_sub_directed_le strip.box expressions original grid clock
    (fun tag inside => strip.forward_defined checked.regular ⟨tag.re, tag.im⟩ ⟨inside.1, inside.2.1⟩)
    (fun tag inside => saved.admitted _ ((GraphStrip.chart checked.regular).image_mem ⟨tag.re, tag.im⟩ inside))
    (pulledFloors checked expressions original saved)
  dsimp only at paid
  rwa [directedPeriod_eq_connection checked.regular saved expressions original grid clock sides] at paid

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreen
