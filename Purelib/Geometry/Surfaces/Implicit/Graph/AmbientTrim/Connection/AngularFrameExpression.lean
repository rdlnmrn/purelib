module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrame
-- The expression readback preserves the exact cached product-rule jet of the original frame.
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Tactic.Ring

/-! # Original rational coefficient expressions of the calibrated contact frame -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityDerivative)

/-- Multiply both original partials by the supplied physical direction in their original coordinate order. -/
private def directional (expression : RationalFunction 2) (point direction : Point Rational) : Rational :=
  direction.x * (expression.derivative 0).eval point.environment +
    direction.y * (expression.derivative 1).eval point.environment

/-- The original two-coordinate product rule contracts with the same physical direction. -/
private theorem directional_mul (left right : RationalFunction 2) (point direction : Point Rational)
    (first : left.Defined point.environment) (last : right.Defined point.environment) :
    directional (left.mul right) point direction =
      directional left point direction * right.eval point.environment +
        left.eval point.environment * directional right point direction := by
  dsimp only [directional]
  rw [RationalFunction.derivative_eval_mul 0 _ _ _ first last, RationalFunction.derivative_eval_mul 1 _ _ _ first last]
  ring1

/-- The original partial sum contracts with the same physical direction. -/
private theorem directional_add (left right : RationalFunction 2) (point direction : Point Rational)
    (first : left.Defined point.environment) (last : right.Defined point.environment) :
    directional (left.add right) point direction =
      directional left point direction + directional right point direction := by
  dsimp only [directional]
  rw [RationalFunction.derivative_eval_add 0 _ _ _ first last, RationalFunction.derivative_eval_add 1 _ _ _ first last]
  ring1

/-- The original level-velocity components as polynomial quotients on physical coordinates. -/
private def contactVelocityExpressions (level : Sparse Rational 2) : RationalFunction 2 × RationalFunction 2 :=
  (RationalFunction.ofPolynomial (level.derivative 1).neg, RationalFunction.ofPolynomial (level.derivative 0))

/-- The actual retained rational expressions of the two calibrated frame coordinates.

The horizontal coordinate uses the original metric's first row and the
original two level derivatives. The vertical uses the same original
calibrated determinant density and second tangent component.
-/
public def contactFrameExpressions (level height : Sparse Rational 2) (grid : Quadrature) :
    RationalFunction 2 × RationalFunction 2 :=
  let metric := polynomialMetric height
  let velocity := contactVelocityExpressions level
  let density := calibratedDensity metric grid (grid.read 1)
  ((metric.xx.mul velocity.1).add (metric.xy.mul velocity.2), density.mul velocity.2)

/-- Both literal original frame coordinate denominators are defined throughout the physical graph. -/
public theorem contactFrameExpressions_defined (level height : Sparse Rational 2) (grid : Quadrature)
    (point : Point Rational) :
    let expressions := contactFrameExpressions level height grid
    expressions.1.Defined point.environment ∧ expressions.2.Defined point.environment := by
  let metric := polynomialMetric height
  let velocity := contactVelocityExpressions level
  let formed := polynomialMetric_admitted height point
  have first := RationalFunction.defined_ofPolynomial point.environment (level.derivative 1).neg
  have last := RationalFunction.defined_ofPolynomial point.environment (level.derivative 0)
  have density := (calibratedDensity_readings (polynomialConnection height) grid (grid.read 1) point formed 0).1
  exact ⟨RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ metric.xx velocity.1 formed.1.1 first)
    (RationalFunction.defined_mul _ metric.xy velocity.2 formed.1.2.1 last),
    RationalFunction.defined_mul _ _ _ density last⟩

/-- The true rational expression values equal both coordinates of the actual original frame jet. -/
public theorem contactFrameExpressions_position (level height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let expressions := contactFrameExpressions level height grid
    (contactFrameJet level height grid tag).1 =
      ⟨expressions.1.eval point.environment, expressions.2.eval point.environment⟩ := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let metric := polynomialMetric height
  let admitted := polynomialMetric_admitted height point
  let original := contactVelocityExpressions level
  let density := calibratedDensity metric grid (grid.read 1)
  have vx : original.1.Defined point.environment :=
    RationalFunction.defined_ofPolynomial point.environment (level.derivative 1).neg
  have vy : original.2.Defined point.environment :=
    RationalFunction.defined_ofPolynomial point.environment (level.derivative 0)
  have atX : original.1.eval point.environment = (levelVelocity level point).x := by
    dsimp only [original, contactVelocityExpressions, levelVelocity, polynomialSlope]
    rw [RationalFunction.eval_ofPolynomial, Sparse.eval_neg]
  have atY : original.2.eval point.environment = (levelVelocity level point).y :=
    RationalFunction.eval_ofPolynomial _ _
  have densityRead := calibratedDensity_readings (polynomialConnection height) grid (grid.read 1) point admitted 0
  have matrix := Gram.ofCoefficients_matrix
    (metric.xx.eval point.environment) (metric.xy.eval point.environment) (metric.yy.eval point.environment)
  have formA : (metric.formAt point).matrix.a = metric.xx.eval point.environment := by
    rw [Field.formAt, matrix]
  have formB : (metric.formAt point).matrix.b = metric.xy.eval point.environment := by
    rw [Field.formAt, matrix]
  change (contactFrameJet level height grid tag).1 =
    ⟨((metric.xx.mul original.1).add (metric.xy.mul original.2)).eval point.environment,
      (density.mul original.2).eval point.environment⟩
  rw [contactFrameJet_direction, Gram.calibratedDirection_axis, formA, formB,
    RationalFunction.eval_add _ _ _ (RationalFunction.defined_mul _ _ _ admitted.1.1 vx)
      (RationalFunction.defined_mul _ _ _ admitted.1.2.1 vy),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul, atX, atY, densityRead.2.1]
  apply Pair.ext
  · rfl
  · rw [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Contracting the actual frame expression partials reproduces its original product-rule jet.

The direction is the original level velocity, so contracting the two
native polynomial partials gives precisely the retained level
acceleration. The density derivative uses the same original tags and
the original determinant derivative in both coordinates.
-/
public theorem contactFrameExpressions_tangent (level height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let velocity := levelVelocity level point
    let expressions := contactFrameExpressions level height grid
    (contactFrameJet level height grid tag).2 =
      ⟨velocity.x * (expressions.1.derivative 0).eval point.environment +
         velocity.y * (expressions.1.derivative 1).eval point.environment,
       velocity.x * (expressions.2.derivative 0).eval point.environment +
         velocity.y * (expressions.2.derivative 1).eval point.environment⟩ := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let acceleration := levelAcceleration level point
  let metric := polynomialMetric height
  let admitted := polynomialMetric_admitted height point
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point admitted
  let original := contactVelocityExpressions level
  let density := calibratedDensity metric grid (grid.read 1)
  have vx : original.1.Defined point.environment :=
    RationalFunction.defined_ofPolynomial point.environment (level.derivative 1).neg
  have vy : original.2.Defined point.environment :=
    RationalFunction.defined_ofPolynomial point.environment (level.derivative 0)
  have xRead : original.1.eval point.environment = velocity.x := by
    dsimp only [original, contactVelocityExpressions, velocity, levelVelocity, polynomialSlope]
    rw [RationalFunction.eval_ofPolynomial, Sparse.eval_neg]
  have yRead : original.2.eval point.environment = velocity.y :=
    RationalFunction.eval_ofPolynomial _ _
  have dxRead : directional original.1 point velocity = acceleration.x := by
    dsimp only [directional, original, contactVelocityExpressions, acceleration, levelAcceleration, polynomialHessian]
    rw [RationalFunction.derivative_eval_ofPolynomial, RationalFunction.derivative_eval_ofPolynomial,
      Sparse.eval_partial_neg, Sparse.eval_partial_neg]
    change _ = -( ((level.derivative 1).derivative 0).eval point.environment * velocity.x +
      ((level.derivative 1).derivative 1).eval point.environment * velocity.y)
    ring1
  have dyRead : directional original.2 point velocity = acceleration.y := by
    dsimp only [directional, original, contactVelocityExpressions, acceleration, levelAcceleration, polynomialHessian]
    rw [RationalFunction.derivative_eval_ofPolynomial, RationalFunction.derivative_eval_ofPolynomial]
    change _ = ((level.derivative 0).derivative 0).eval point.environment * velocity.x +
      ((level.derivative 0).derivative 1).eval point.environment * velocity.y
    ring1
  have matrix := Gram.ofCoefficients_matrix
    (metric.xx.eval point.environment) (metric.xy.eval point.environment) (metric.yy.eval point.environment)
  have a : data.form.matrix.a = metric.xx.eval point.environment := by
    rw [data.form_eq, Field.formAt, matrix]
  have b : data.form.matrix.b = metric.xy.eval point.environment := by
    rw [data.form_eq, Field.formAt, matrix]
  have da : (data.firstVariation velocity).a = directional metric.xx point velocity := by
    dsimp only [Field.Differential.firstVariation, Matrix.add, Matrix.scalarScale, directional]
    rw [data.first_original 0, data.first_original 1]
    rfl
  have db : (data.firstVariation velocity).b = directional metric.xy point velocity := by
    dsimp only [Field.Differential.firstVariation, Matrix.add, Matrix.scalarScale, directional]
    rw [data.first_original 0, data.first_original 1]
    rfl
  have source := calibratedDensity_readings (polynomialConnection height) grid (grid.read 1) point admitted 0
  have target := calibratedDensity_readings (polynomialConnection height) grid (grid.read 1) point admitted 1
  have dValue : density.eval point.environment = grid.density data.form.determinant / grid.read 1 := by
    rw [source.2.1, data.form_eq, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have dVariation : directional density point velocity =
      (grid.read 1)⁻¹ * Cell.taggedReading grid.cells (densityDerivative data.form.determinant) *
        (velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1) := by
    have atX := source.2.2
    have atY := target.2.2
    rw [data.determinant_derivative 0, ← data.form_eq] at atX
    rw [data.determinant_derivative 1, ← data.form_eq] at atY
    dsimp only [directional, density]
    rw [atX, atY]
    ring1
  let expressions := contactFrameExpressions level height grid
  change (contactFrameJet level height grid tag).2 =
    ⟨directional expressions.1 point velocity, directional expressions.2 point velocity⟩
  apply Pair.ext
  · change (data.firstVariation velocity).a * velocity.x + (data.firstVariation velocity).b * velocity.y +
      (data.form.matrix.a * acceleration.x + data.form.matrix.b * acceleration.y) =
      directional ((metric.xx.mul original.1).add (metric.xy.mul original.2)) point velocity
    rw [directional_add _ _ _ _ (RationalFunction.defined_mul _ _ _ admitted.1.1 vx)
      (RationalFunction.defined_mul _ _ _ admitted.1.2.1 vy),
      directional_mul _ _ _ _ admitted.1.1 vx, directional_mul _ _ _ _ admitted.1.2.1 vy,
      xRead, yRead, dxRead, dyRead, da, db, a, b]
    ring1
  · change grid.density data.form.determinant / grid.read 1 * acceleration.y +
      ((grid.read 1)⁻¹ * Cell.taggedReading grid.cells (densityDerivative data.form.determinant) *
        (velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1)) * velocity.y =
      directional (density.mul original.2) point velocity
    rw [directional_mul _ _ _ _ source.1 vy, yRead, dyRead, dValue, dVariation]
    ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
