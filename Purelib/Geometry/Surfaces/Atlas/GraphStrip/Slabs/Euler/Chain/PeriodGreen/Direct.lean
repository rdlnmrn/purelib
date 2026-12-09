module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodGreen
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period.Tagged
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Direct Green payment of the retained signed native observations -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodEulerSamples

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}
variable {saved : PeriodEulerSources checked metric grid}

/-- The true connection coefficient sum is preserved when the original uncut strip is identified with its parent. -/
private theorem connection_cast {first last : GraphStrip} (same : first = last)
    (sides : Boundary.Bank first) {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (clock : List SideCell)
    (weight : Rational → Rational) :
    (List.ofFn fun side : Boundary.Index => SideCell.taggedReading clock
      (((same ▸ sides : Boundary.Bank last).get side).connectionCoefficient connection weight)).sum =
    (List.ofFn fun side : Boundary.Index => SideCell.taggedReading clock
      ((sides.get side).connectionCoefficient connection weight)).sum := by
  cases same
  rfl

/-- The exact signed chart observation and its four original directed connections pay Green's estimate.

The area and side clock share a depth in their respective original parameter
regions. The auxiliary period grid is independent. The bound uses the actual
signed curvature tags and the original side positions.
-/
public theorem uniform_signedArea_add_connection_le
    {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    (checked : Prepared strip cuts depth) (admission : MetricAdmission strip metric)
    (chart : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (bounds : PeriodGreenBounds checked original chart admission) (grid clock : QuarterPeriod.Quadrature)
    (sides : Boundary.Bank strip)
    (area : Mesh.Observation (Mesh.uniform strip.box clock.depth) (fun tag =>
      (original.gaussian.eval (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) *
        chart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) *
      grid.density (metric.determinant.eval (environment (strip.forward.eval ⟨tag.re, tag.im⟩))))) :
    Fraction.abs (area.total + (List.ofFn fun side : Boundary.Index =>
      SideCell.taggedReading clock.cells ((sides.get side).connectionCoefficient connection grid.density)).sum) ≤
      (1 / 2 : Rational) ^ grid.depth * bounds.scale +
        PeriodGreen.directScale checked admission chart original grid * (1 / 2 : Rational) ^ clock.depth := by
  have admitted (tag : Canonical) (inside : strip.box.Contains tag) :
      metric.Admitted (strip.forward.eval ⟨tag.re, tag.im⟩) :=
    admission.admitted _ ((GraphStrip.chart checked.regular).image_mem _ inside)
  have determinant (tag : Canonical) (inside : strip.box.Contains tag) :
      let point := strip.forward.eval ⟨tag.re, tag.im⟩
      bounds.lower ≤ connection.determinant.eval (environment point) ∧
        connection.determinant.eval (environment point) ≤ bounds.upper := by
    let point := strip.forward.eval ⟨tag.re, tag.im⟩
    dsimp only
    rw [connection.determinant_eval point (admitted tag inside).1]
    exact bounds.determinantBounds point ((GraphStrip.chart checked.regular).image_mem _ inside)
  have paid := Period.uniform_curvature_add_directed_le strip.box chart original grid clock
    (fun tag inside => strip.forward_defined checked.regular ⟨tag.re, tag.im⟩ ⟨inside.1, inside.2.1⟩)
    admitted (PeriodGreen.pulledFloors checked chart original admission) bounds.positive bounds.unit
    determinant bounds.defectBound
  dsimp only at paid
  rw [PeriodGreen.directedPeriod_eq_connection checked.regular admission chart original grid clock sides] at paid
  rw [area.total_reading]
  rw [PeriodGreen.directScale_eq]
  exact paid.trans_eq (by unfold PeriodGreenBounds.scale; ring1)

/-- Pay the exact saved Gaussian and directed connection observations with a direct Green bound. -/
public theorem uniform_direct_green_le (samples : PeriodEulerSamples saved)
    (admission : MetricAdmission strip metric)
    (bounds : PeriodGreenBounds checked saved.curvature saved.chart admission)
    (clock : QuarterPeriod.Quadrature) (clock_eq : samples.clock = clock.cells)
    (mesh_eq : samples.mesh = Mesh.uniform strip.box clock.depth) :
    Fraction.abs (samples.curvature.total + samples.connection) ≤
      (1 / 2 : Rational) ^ grid.depth * bounds.scale +
        PeriodGreen.directScale checked admission saved.chart saved.curvature grid *
          (1 / 2 : Rational) ^ clock.depth := by
  let geometry := Boundary.ofSlab checked.uncut checked.uncutCell
  let sides : Boundary.Bank strip := checked.uncut_strip ▸ geometry
  have sameSides : (List.ofFn fun side : Boundary.Index => SideCell.taggedReading clock.cells
      ((sides.get side).connectionCoefficient saved.connection grid.density)).sum = samples.connection := by
    rw [samples.connection_eq, clock_eq]
    refine (connection_cast checked.uncut_strip geometry saved.connection clock.cells grid.density).trans ?_
    apply congrArg List.sum
    apply Purelib.Data.List.OfFn.Basic.ofFn_congr
    intro side
    exact (saved.connectionReading_eq side clock.cells).symm
  let area : Mesh.Observation (Mesh.uniform strip.box clock.depth) saved.nativeCurvature :=
    mesh_eq ▸ samples.curvature
  have sameArea : area.total = samples.curvature.total :=
    area.total_reading.trans ((congrArg (fun mesh => mesh.reading saved.nativeCurvature) mesh_eq).symm.trans
      samples.curvature.total_reading.symm)
  rw [← sameSides, ← sameArea]
  exact uniform_signedArea_add_connection_le checked admission saved.chart saved.curvature bounds grid clock sides area

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodEulerSamples
