module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
public import Purelib.Geometry.Plane.Metric.Turning.Period
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The positive rational-period coframe value of an original unit-clock direction -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Image

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {metric : Field} {partials : Field.Expressions metric}
variable {curve : RationalCurve} {source : Prepared curve 0 1} {position : RationalMap}

/-- The original geometric image reads the same first-axis coframe at its actual physical point and direction. -/
theorem calibratedPosition (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (image : Image metric (calibratedDensity metric grid (grid.read 1)) position source) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0) (positionDefined : position.Defined ⟨time, 0⟩)
    (admitted : metric.Admitted (position.eval ⟨time, 0⟩)) :
    image.direction.position 1 time =
      (metric.formAt (position.eval ⟨time, 0⟩)).calibratedDirection grid ⟨1, 0⟩ (source.chartPoint time) := by
  let point := position.eval ⟨time, 0⟩
  let velocity := source.chartPoint time
  let density := calibratedDensity metric grid (grid.read 1)
  let form := metric.formAt point
  have densityRead := calibratedDensity_readings connection grid (grid.read 1) point admitted 0
  have read := (image.point_of_domains time sourceDefined positionDefined admitted densityRead.1).2
  let matrix := Matrix.RationalFunctions.eval (environment point) (DeterminantFactor.frameExpressions metric density)
  have matrixRead : matrix =
      ⟨form.matrix.a, form.matrix.b, 0, grid.density form.determinant / grid.read 1⟩ := by
    apply Matrix.ext
    · rfl
    · rfl
    · exact RationalFunction.eval_constant _ _
    · change density.eval (environment point) = _
      rw [densityRead.2.1, Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
  have formRead : (⟨(transform matrix velocity).x, (transform matrix velocity).y⟩ : Pair Rational 1) =
      form.calibratedDirection grid ⟨1, 0⟩ velocity := by
    rw [matrixRead]
    apply Pair.ext <;>
      dsimp only [transform, Gram.calibratedDirection, Gram.turn, Gram.pairing, Point.Determinant.positionDeterminant]
    · ring1
    · ring1
  exact (Pair.ext (congrArg Canonical.re read) (congrArg Canonical.im read)).trans formRead

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Image

end
