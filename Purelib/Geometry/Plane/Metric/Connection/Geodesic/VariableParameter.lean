module

public import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Connection.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Metric.Connection.Comparison
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # Intrinsic turning in the original varying determinant parameter -/

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted}

/-- The original covariant alternating product divided by the original metric quadrance.

The scalar is the intrinsic turning rate per unit of the determinant density.
The original connection, value and derivative are used at the same point.
-/
@[expose] public def covariantTurning (connection : Connection data)
    (velocity value derivative : Point Rational) : Rational :=
  Point.Determinant.positionDeterminant value
    (connection.covariantDerivative velocity value derivative) / data.form.quadrance value

/-- Evaluate the unweighted intrinsic turning from the original connection expressions.

The side's actual point, velocity and coordinate derivative provide the
three pointwise inputs. Reading the expression uses its existing coefficient
caches.
-/
@[expose] public def covariantTurningExpression {metric : Field} {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) (point velocity value derivative : Point Rational) : Rational :=
  Point.Determinant.positionDeterminant value
    (expressions.covariantDerivative point velocity value derivative) / (metric.formAt point).quadrance value

/-- Read the original curve's intrinsic geodesic turning with a supplied determinant density.

The same position and the retained first and second jets supply the connection
evaluation and the determinant at the original curve parameter.
-/
@[expose] public def weightedTurningCoefficient {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential)
    (acceleration : differential.tangentCurve.Differential) (connection : Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  let point := curve.point time
  let velocity := differential.tangent time
  let derivative := acceleration.tangent time
  let atPoint : Point Rational := ⟨point.re, point.im⟩
  let direction : Point Rational := ⟨velocity.re, velocity.im⟩
  weight (metric.formAt atPoint).determinant *
    covariantTurningExpression connection atPoint direction direction ⟨derivative.re, derivative.im⟩

/-- Read the first-axis connection on the original directed curve with the same determinant density. -/
@[expose] public def weightedConnectionCoefficient {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential) (connection : Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  let point := curve.point time
  let velocity := differential.tangent time
  let atPoint : Point Rational := ⟨point.re, point.im⟩
  let direction : Point Rational := ⟨velocity.re, velocity.im⟩
  let gram := metric.formAt atPoint
  weight gram.determinant * ((connection.along atPoint direction).c / gram.matrix.a)

/-- Remove the first-axis connection from the intrinsic turn of the same original curve. -/
@[expose] public def weightedAngularCoefficient {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential)
    (acceleration : differential.tangentCurve.Differential) (connection : Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  weightedTurningCoefficient differential acceleration connection weight time -
    weightedConnectionCoefficient differential connection weight time

/-- A constant multiple of the determinant density scales the same whole angular coefficient. -/
public theorem weightedAngularCoefficient_scale {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential)
    (acceleration : differential.tangentCurve.Differential) (connection : Expressions metric partials)
    (weight : Rational → Rational) (factor time : Rational) :
    weightedAngularCoefficient differential acceleration connection (fun value => weight value * factor) time =
      weightedAngularCoefficient differential acceleration connection weight time * factor := by
  dsimp only [weightedAngularCoefficient, weightedTurningCoefficient, weightedConnectionCoefficient]
  ring1

/-- The expression reading agrees with the same original admitted metric and pointwise connection. -/
public theorem covariantTurningExpression_eq {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) (retained : data.expressions = partials)
    (connection : Connection data) (velocity value derivative : Point Rational) :
    covariantTurningExpression expressions point velocity value derivative =
      covariantTurning connection velocity value derivative := by
  dsimp only [covariantTurningExpression, covariantTurning]
  rw [expressions.covariantDerivative_eval point admitted data retained connection velocity value derivative,
    data.form_eq]

/-- Signed reparameterization multiplies the original unweighted turning by the actual speed.

Both velocity arguments carry the same nonzero speed. The acceleration
term parallel to velocity contributes zero to the alternating product,
and the metric quadrance contributes the square of the speed.
-/
public theorem covariantTurningExpression_reparameterization {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) (point velocity acceleration : Point Rational)
    (speed speedDerivative : Rational) (nonzero : speed ≠ 0) :
    covariantTurningExpression expressions point
        ⟨speed * velocity.x, speed * velocity.y⟩
        ⟨speed * velocity.x, speed * velocity.y⟩
        ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
          speed * speed * acceleration.y + speedDerivative * velocity.y⟩ =
      speed * covariantTurningExpression expressions point velocity velocity acceleration := by
  have numerator :
      Point.Determinant.positionDeterminant
        (⟨speed * velocity.x, speed * velocity.y⟩ : Point Rational)
        (expressions.covariantDerivative point
          ⟨speed * velocity.x, speed * velocity.y⟩
          ⟨speed * velocity.x, speed * velocity.y⟩
          ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
            speed * speed * acceleration.y + speedDerivative * velocity.y⟩) =
      (speed * speed) * (speed * Point.Determinant.positionDeterminant velocity
        (expressions.covariantDerivative point velocity velocity acceleration)) := by
    dsimp only [Point.Determinant.positionDeterminant, Expressions.covariantDerivative,
      Expressions.along, Matrix.add, Matrix.scalarScale]
    ring1
  have denominator : (metric.formAt point).quadrance ⟨speed * velocity.x, speed * velocity.y⟩ =
      (speed * speed) * (metric.formAt point).quadrance velocity :=
    ((metric.formAt point).quadrance_scale speed velocity).trans (by ring1)
  dsimp only [covariantTurningExpression]
  rewrite [numerator, denominator,
    Fraction.Field.mul_div_mul_left_direct (speed * speed) _ _
      (Fraction.Field.mul_ne_zero_direct nonzero nonzero)]
  change (speed * _) * _⁻¹ = speed * (_ * _⁻¹)
  ring1

/-- Same-point coefficient identities preserve the unweighted intrinsic geodesic coefficient.

The two original metrics and connections keep their admitted datums. The
coefficient identities identify the actual Gram forms and first metric jets,
which give the same Levi–Civita derivative and metric quadrance.
-/
public theorem covariantTurning_eq_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy)
    (velocity value derivative : Point Rational) :
    covariantTurning firstConnection velocity value derivative =
      covariantTurning lastConnection velocity value derivative := by
  have comparison := Field.Differential.form_first_eq_of_identities firstData lastData xx xy yy
  have covariant := firstConnection.covariantDerivative_eq_of_first lastConnection
    comparison.1 comparison.2 velocity value derivative
  dsimp only [covariantTurning]
  rewrite [covariant, comparison.1]
  rfl

/-- The velocity contraction of the original two determinant partials. -/
private def determinantVariation (data : Field.Differential metric point admitted)
    (velocity : Point Rational) : Rational :=
  velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1

/-- The logarithmic density rate is the contracted trace of the original connection. -/
private theorem determinantVariation_div (connection : Connection data) (velocity : Point Rational) :
    determinantVariation data velocity / (2 * data.form.determinant) =
      (connection.along velocity).trace := by
  have nonzero := Fraction.Field.mul_ne_zero_direct
    (show (2 : Rational) ≠ 0 by decide +kernel) data.positive.2.ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  dsimp only [determinantVariation]
  rw [connection.determinant_derivative 0, connection.determinant_derivative 1]
  dsimp only [Connection.along, Matrix.trace, Matrix.add, Matrix.scalarScale]
  ring1

/-- The varying triangular-frame turn and original connection give the intrinsic turning rate.

The frame keeps the original metric's first row and uses the native vertical
coordinate. Its change of determinant contributes the trace term. A single
period density multiplies the whole equality to give physical angle units.
-/
public theorem covariantTurning_eq_variableParameter (connection : Connection data)
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let metricRow := data.form.matrix
    let first := data.firstVariation velocity
    let position : Pair Rational data.form.determinant :=
      ⟨metricRow.a * value.x + metricRow.b * value.y, value.y⟩
    let tangent : Pair Rational data.form.determinant :=
      ⟨first.a * value.x + first.b * value.y +
        (metricRow.a * derivative.x + metricRow.b * derivative.y), derivative.y⟩
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    covariantTurning connection velocity value derivative =
      Turn.Differential.VariableParameter.eta position tangent parameterTangent +
        (connection.along velocity).c / metricRow.a := by
  let change := Pair.ParameterMap.identity data.form.determinant (by decide +kernel)
  let frame := Gram.Frame.ofAxis data.positive change (show (0 : Rational) < 1 by decide +kernel)
    ⟨1, 0⟩ (by decide +kernel)
  have matrix : frame.map.matrix = ⟨data.form.matrix.a, data.form.matrix.b, 0, 1⟩ :=
    frame.first_axis_matrix
  have fixed := Frame.turning connection change frame velocity value derivative nonzero
  dsimp only at fixed ⊢
  dsimp only [Frame.variation] at fixed
  rw [matrix] at fixed
  dsimp only [Point.Vector.transform, Turn.Differential.eta] at fixed
  dsimp only [Turn.Differential.VariableParameter.eta, covariantTurning]
  rw [show (velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1) /
      (2 * data.form.determinant) = (connection.along velocity).trace from
    determinantVariation_div connection velocity]
  have sameTurning :
      ((data.form.matrix.a * value.x + data.form.matrix.b * value.y) * derivative.y -
        value.y * ((data.firstVariation velocity).a * value.x +
          (data.firstVariation velocity).b * value.y +
          (data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y)) +
        (data.form.matrix.a * value.x + data.form.matrix.b * value.y) * value.y *
          (connection.along velocity).trace) /
          (⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, value.y⟩ :
            Pair Rational data.form.determinant).norm =
      (1 / data.form.quadrance value) * Point.Determinant.positionDeterminant value
        (connection.covariantDerivative velocity value derivative) -
        (1 / data.form.matrix.a) * (connection.along velocity).c := by
    refine Eq.trans ?_ fixed
    simp only [zero_mul, one_mul, zero_add]
    apply congrArg (fun numerator : Rational => numerator /
      (⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, value.y⟩ :
        Pair Rational data.form.determinant).norm)
    ring1
  rw [sameTurning]
  simp only [Fraction.Field.div_eq_mul_inv_direct, one_mul]
  ring1

/-- The original angular coefficient has the exact first-axis varying-determinant turn.

Only the original curve position and two retained derivatives enter the
metric first variation. The nonzero velocity is used in the same
pointwise coframe identity as the intrinsic geodesic expression.
-/
public theorem weightedAngularCoefficient_eq_eta {metric : Field} {partials : Field.Expressions metric}
    {curve : RationalCurve} (differential : curve.Differential)
    (acceleration : differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials) (weight : Rational → Rational) (time : Rational)
    (point : Point Rational)
    (original : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point)
    (admitted : metric.Admitted point) (nonzero : differential.tangent time ≠ 0) :
    let velocity : Point Rational := ⟨(differential.tangent time).re, (differential.tangent time).im⟩
    let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
    let metricData := Field.Differential.ofPoint partials point admitted
    let row := metricData.form.matrix
    let first := metricData.firstVariation velocity
    let parameter := metricData.form.determinant
    let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
    let tangent : Pair Rational parameter := ⟨first.a * velocity.x + first.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
    let parameterTangent := velocity.x * metricData.determinantDerivative 0 +
      velocity.y * metricData.determinantDerivative 1
    weightedAngularCoefficient differential acceleration connection weight time =
      weight parameter * Turn.Differential.VariableParameter.eta position tangent parameterTangent := by
  subst point
  let point : Point Rational := ⟨(curve.point time).re, (curve.point time).im⟩
  let velocity : Point Rational := ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
  let metricData := Field.Differential.ofPoint partials point admitted
  let actual := Connection.ofDifferential metricData
  have velocityNonzero : velocity ≠ ⟨0, 0⟩ := by
    intro zero
    exact nonzero (Purelib.Data.Gaussian.Basic.ext (congrArg Point.x zero) (congrArg Point.y zero))
  have covariant := covariantTurningExpression_eq connection rfl actual velocity velocity derivative
  have along := connection.along_eval point admitted metricData rfl actual velocity
  have turn := covariantTurning_eq_variableParameter actual velocity velocity derivative velocityNonzero
  dsimp only [weightedAngularCoefficient, weightedTurningCoefficient, weightedConnectionCoefficient]
  change weight metricData.form.determinant *
      covariantTurningExpression connection point velocity velocity derivative -
    weight metricData.form.determinant * ((connection.along point velocity).c / metricData.form.matrix.a) = _
  rw [covariant, along, turn]
  ring1

end Purelib.Geometry.Plane.Metric.Connection.Geodesic
