module

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Expression
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # Rational period calibration of a moving curve's first-axis frame -/

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityDerivative)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original determinant period density normalized by a supplied Euclidean quarter. -/
@[expose] public def calibratedDensity (metric : Field) (grid : Quadrature) (quarter : Rational) :
    RationalFunction 2 :=
  RationalFunction.mul (RationalFunction.constant quarter⁻¹) (grid.densityExpression metric.determinant)

/-- The normalized density and first derivative read the same original determinant and the same period tags.

The quadratic metric must be admitted at the point. The calibration is a
constant with respect to both original physical coordinates.
-/
public theorem calibratedDensity_readings {metric : Field} {partials : Field.Expressions metric}
    (connection : Expressions metric partials) (grid : Quadrature) (quarter : Rational) (point : Point Rational)
    (admitted : metric.Admitted point) (direction : Fin 2) :
    let density := calibratedDensity metric grid quarter
    let determinant := (metric.formAt point).determinant
    density.Defined (environment point) ∧
      density.eval (environment point) = quarter⁻¹ * grid.density determinant ∧
      (density.derivative direction).eval (environment point) =
        quarter⁻¹ * Cell.taggedReading grid.cells (densityDerivative determinant) *
          (metric.determinant.derivative direction).eval (environment point) := by
  have determinantDefined := connection.determinant_defined point admitted.1
  have determinantValue := connection.determinant_eval point admitted.1
  rw [connection.determinant_eq] at determinantDefined determinantValue
  have positive : 0 < metric.determinant.eval (environment point) := determinantValue.symm ▸ admitted.2.2
  have original := grid.densityExpression_readings metric.determinant (environment point)
    determinantDefined positive direction
  let constantDefined := RationalFunction.defined_constant (environment point) quarter⁻¹
  refine ⟨RationalFunction.defined_mul _ _ _ constantDefined original.1, ?_, ?_⟩
  · unfold calibratedDensity
    rw [RationalFunction.eval_mul, RationalFunction.eval_constant, original.2.1, determinantValue]
  · unfold calibratedDensity
    rw [RationalFunction.derivative_eval_mul _ _ _ _ constantDefined original.1,
      RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, original.2.2, determinantValue]
    ring1

/-- The velocity contraction of the original density partials pays the original determinant's logarithmic rate. -/
public theorem calibratedDensity_along_error_le {metric : Field} {partials : Field.Expressions metric}
    (connection : Expressions metric partials) (grid : Quadrature) (quarter : Rational)
    (point velocity : Point Rational) (admitted : metric.Admitted point)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1) (floor : lower ≤ (metric.formAt point).determinant) :
    let determinant := (metric.formAt point).determinant
    let derivative := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
      velocity.y * (metric.determinant.derivative 1).eval (environment point)
    let density := calibratedDensity metric grid quarter
    let scale := density.eval (environment point)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
      velocity.y * (density.derivative 1).eval (environment point)
    Fraction.abs (scaleTangent - scale * (derivative / (2 * determinant))) ≤
      Fraction.abs (quarter⁻¹ * derivative / 2) *
        ((1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * determinant))) := by
  dsimp only
  have first := calibratedDensity_readings connection grid quarter point admitted 0
  have last := calibratedDensity_readings connection grid quarter point admitted 1
  rw [first.2.2, last.2.2, first.2.1]
  let parameter := (metric.formAt point).determinant
  let tangent := velocity.x * (metric.determinant.derivative 0).eval (environment point) +
    velocity.y * (metric.determinant.derivative 1).eval (environment point)
  let slope := Cell.taggedReading grid.cells (densityDerivative parameter)
  have contraction :
      velocity.x * (quarter⁻¹ * slope * (metric.determinant.derivative 0).eval (environment point)) +
        velocity.y * (quarter⁻¹ * slope * (metric.determinant.derivative 1).eval (environment point)) =
      quarter⁻¹ * slope * tangent := by
    unfold tangent
    ring1
  change Fraction.abs
    ((velocity.x * (quarter⁻¹ * slope * (metric.determinant.derivative 0).eval (environment point)) +
      velocity.y * (quarter⁻¹ * slope * (metric.determinant.derivative 1).eval (environment point))) -
        quarter⁻¹ * grid.density parameter * (tangent / (2 * parameter))) ≤ _
  rw [contraction]
  exact grid.derivativeRatio_error_le (positive.trans_le floor) quarter⁻¹ tangent
    (grid.parameter_law_error positive unit floor)

/-- The coframe's actual scale defects bound its difference from the original weighted angular coefficient.

The Euclidean source uses the same physical tangent and acceleration as
the original metric coefficient. The metric's first variation and the
density derivative both read along that original curve.
-/
public theorem angularCoefficient_relativeError_le {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential)
    (acceleration : differential.tangentCurve.Differential)
    (connection : Expressions metric partials) (weight : Rational → Rational) (time : Rational)
    (point : Point Rational) (original : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point)
    (admitted : metric.Admitted point) (nonzero : differential.tangent time ≠ 0)
    (scale scaleTangent : Rational) (scalePositive : 0 < scale)
    (derivativeError squareError : Rational) :
    let velocity : Point Rational := ⟨(differential.tangent time).re, (differential.tangent time).im⟩
    let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
    let data := Field.Differential.ofPoint partials point admitted
    let row := data.form.matrix
    let first := data.firstVariation velocity
    let parameter := data.form.determinant
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    let image : Pair Rational 1 := ⟨row.a * velocity.x + row.b * velocity.y, scale * velocity.y⟩
    let imageTangent : Pair Rational 1 :=
      ⟨first.a * velocity.x + first.b * velocity.y + (row.a * derivative.x + row.b * derivative.y),
        scale * derivative.y + scaleTangent * velocity.y⟩
    weight parameter = scale →
    Fraction.abs (scaleTangent - scale * (parameterTangent / (2 * parameter))) ≤ derivativeError →
    Fraction.abs (scale * scale - parameter) ≤ squareError →
    Fraction.abs (Differential.eta image imageTangent -
      weightedAngularCoefficient differential acceleration connection weight time) ≤
      (derivativeError +
        Fraction.abs (weightedAngularCoefficient differential acceleration connection (fun _ => 1) time) *
          squareError) / scale := by
  let velocity : Point Rational := ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
  let data := Field.Differential.ofPoint partials point admitted
  let row := data.form.matrix
  let first := data.firstVariation velocity
  let parameter := data.form.determinant
  let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let tangent : Pair Rational parameter :=
    ⟨first.a * velocity.x + first.b * velocity.y + (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
  let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  have positionNonzero : position ≠ 0 := by
    intro zero
    have vertical : velocity.y = 0 := congrArg Pair.im zero
    have horizontal : row.a * velocity.x + row.b * velocity.y = 0 := congrArg Pair.re zero
    rw [vertical, Fraction.Field.mul_zero_direct, add_zero] at horizontal
    have firstZero := Fraction.mul_left_cancel_of_nonzero data.positive.1.ne'
      (horizontal.trans (Fraction.Field.mul_zero_direct _).symm)
    exact nonzero (Purelib.Data.Gaussian.Basic.ext firstZero vertical)
  dsimp only
  intro densityOriginal derivativePaid squarePaid
  have density := weightedAngularCoefficient_eq_eta differential acceleration connection weight time
    point original admitted nonzero
  have plain := weightedAngularCoefficient_eq_eta differential acceleration connection (fun _ => 1) time
    point original admitted nonzero
  change weightedAngularCoefficient differential acceleration connection weight time =
    weight parameter * Differential.VariableParameter.eta position tangent parameterTangent at density
  change weightedAngularCoefficient differential acceleration connection (fun _ => 1) time =
    1 * Differential.VariableParameter.eta position tangent parameterTangent at plain
  rw [densityOriginal] at density
  rw [Fraction.Field.one_mul] at plain
  rw [density, plain]
  exact Differential.VariableParameter.verticalScale_relativeError_le data.positive.2 position tangent positionNonzero
    parameterTangent scale scaleTangent scalePositive derivativeError squareError derivativePaid squarePaid

end Purelib.Geometry.Plane.Metric.Connection.Geodesic
