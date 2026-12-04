module

public import Purelib.Geometry.Plane.Metric.Curvature.Density
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-! # Rational quarter-period slices of the original metric density -/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The rational quadratic norm at a fixed auxiliary quarter-period coordinate. -/
private def periodDenominator (determinant : RationalFunction 2) (time : Rational) : RationalFunction 2 :=
  RationalFunction.add (RationalFunction.constant ((1 - time) ^ 2))
    (RationalFunction.mul determinant (RationalFunction.constant (time ^ 2)))

/-- The spatial density expression at one auxiliary quarter-period coordinate.

Its numerator is the original determinant and its denominator is the
same determinant's weighted quadratic norm along the quarter-turn segment. -/
def periodDensity (determinant : RationalFunction 2) (time : Rational) : RationalFunction 2 :=
  RationalFunction.div determinant (periodDenominator determinant time)

/-- The auxiliary norm expression is defined at any original determinant evaluation point. -/
private theorem periodDenominator_defined (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate) :
    (periodDenominator determinant time).Defined coordinate :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ defined (RationalFunction.defined_constant _ _))

/-- The spatial norm expression reads the original auxiliary scalar norm. -/
private theorem periodDenominator_eval (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate) :
    (periodDenominator determinant time).eval coordinate = QuarterPeriod.norm (determinant.eval coordinate) time := by
  unfold periodDenominator
  rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ defined (RationalFunction.defined_constant _ _)),
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_constant]
  rfl

/-- A positive original determinant makes each auxiliary quadratic norm nonzero. -/
private theorem norm_ne_zero {determinant : Rational} (positive : 0 < determinant) (time : Rational) :
    QuarterPeriod.norm determinant time ≠ 0 := (QuarterPeriod.norm_pos positive time).ne'

/-- The density slice is defined wherever the original determinant is defined and positive. -/
theorem periodDensity_defined (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate)
    (positive : 0 < determinant.eval coordinate) : (periodDensity determinant time).Defined coordinate := by
  have nonzero := norm_ne_zero positive time
  rw [← periodDenominator_eval determinant time coordinate defined] at nonzero
  exact RationalFunction.defined_div _ _ _ defined nonzero

/-- The density slice reads the original determinant-weighted period kernel. -/
theorem periodDensity_eval (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate)
    (positive : 0 < determinant.eval coordinate) :
    (periodDensity determinant time).eval coordinate =
      QuarterPeriod.densityKernel (determinant.eval coordinate) time := by
  have nonzero := norm_ne_zero positive time
  rw [← periodDenominator_eval determinant time coordinate defined] at nonzero
  unfold periodDensity
  rewrite [RationalFunction.eval_div _ _ _ (periodDenominator_defined _ _ _ defined) nonzero,
    periodDenominator_eval _ _ _ defined]
  rfl

/-- The literal slice denominator reads the squared original denominator times the positive quarter norm.

Both occurrences of the input denominator come from the retained
quotient expression. The displayed factorization uses its actual
evaluation instead of substituting a reduced expression. -/
theorem periodDensity_denominator_eval (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate) :
    (periodDensity determinant time).denominator.eval coordinate =
      determinant.denominator.eval coordinate ^ 2 * QuarterPeriod.norm (determinant.eval coordinate) time := by
  let norm := periodDenominator determinant time
  have normDefined := periodDenominator_defined determinant time coordinate defined
  change (Sparse.mul determinant.denominator norm.numerator).eval coordinate = _
  rewrite [Sparse.eval_mul, RationalFunction.numerator_eval _ _ normDefined]
  have normDenominator : norm.denominator.eval coordinate = determinant.denominator.eval coordinate := by
    change (Sparse.mul (Sparse.constant 1)
      (Sparse.mul determinant.denominator (Sparse.constant 1))).eval coordinate = _
    rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_constant,
      Fraction.Field.one_mul, Fraction.Field.mul_one_direct]
  rewrite [normDenominator]
  change _ * ((periodDenominator determinant time).eval coordinate * _) = _
  rewrite [periodDenominator_eval _ _ _ defined]
  ring1

/-- A spatial derivative of the norm multiplies the determinant partial by the auxiliary squared coordinate. -/
private theorem periodDenominator_derivative (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate) (direction : Fin 2) :
    ((periodDenominator determinant time).derivative direction).eval coordinate =
      (determinant.derivative direction).eval coordinate * time ^ 2 := by
  unfold periodDenominator
  rewrite [RationalFunction.derivative_eval_add _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ defined (RationalFunction.defined_constant _ _)),
    RationalFunction.derivative_eval_mul _ _ _ _ defined (RationalFunction.defined_constant _ _),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant]
  ring1

/-- The spatial density partial is the period-kernel parameter partial times the actual determinant partial. -/
theorem periodDensity_derivative (determinant : RationalFunction 2) (time : Rational)
    (coordinate : Fin 2 → Rational) (defined : determinant.Defined coordinate)
    (positive : 0 < determinant.eval coordinate) (direction : Fin 2) :
    ((periodDensity determinant time).derivative direction).eval coordinate =
      (determinant.derivative direction).eval coordinate *
        QuarterPeriod.densityDerivative (determinant.eval coordinate) time := by
  have nonzero := norm_ne_zero positive time
  have inverse := Fraction.Field.mul_inv_cancel _ nonzero
  have denominatorNonzero := nonzero
  rw [← periodDenominator_eval determinant time coordinate defined] at denominatorNonzero
  unfold periodDensity
  rewrite [RationalFunction.derivative_eval_div _ _ _ _ defined
      (periodDenominator_defined _ _ _ defined) denominatorNonzero,
    periodDenominator_eval _ _ _ defined, periodDenominator_derivative _ _ _ defined]
  let norm := QuarterPeriod.norm (determinant.eval coordinate) time
  let slope := (determinant.derivative direction).eval coordinate
  change (slope * norm - determinant.eval coordinate * (slope * time ^ 2)) / (norm * norm) = _
  unfold QuarterPeriod.densityDerivative QuarterPeriod.parameterDerivative QuarterPeriod.kernel
  change _ = slope * (norm⁻¹ + determinant.eval coordinate * (-(time ^ 2) * norm⁻¹ ^ 2))
  calc
    _ = slope * (norm * norm⁻¹) * norm⁻¹ -
        determinant.eval coordinate * (slope * time ^ 2) * norm⁻¹ ^ 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1
    _ = _ := by
      change norm * norm⁻¹ = 1 at inverse
      rewrite [inverse]
      ring1

variable {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} (original : Expressions connection)
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {pointConnection : Connection data}
variable (differential : Connection.Differential connection data retained pointConnection)

/-- A spatial period-density derivative differs from its trace term by an auxiliary segment derivative.

The determinant partial and Levi–Civita trace come from the same original
metric data. The factor alongside the auxiliary primitive derivative is
constant in the auxiliary coordinate. -/
theorem period_trace_defect (time : Rational) (direction : Fin 2) :
    (((periodDensity connection.determinant time).derivative direction).eval (Point.environment point) -
      (periodDensity connection.determinant time).eval (Point.environment point) *
        (differential.forms.get direction).trace) =
      ((metric.determinant.derivative direction).eval (Point.environment point) / 2) *
        QuarterPeriod.primitiveDerivative data.form.determinant time := by
  have defined := connection.determinant_defined point admitted.1
  have readback := (connection.determinant_eval point admitted.1).trans
    (congrArg Gram.determinant data.form_eq).symm
  have positive : 0 < connection.determinant.eval (Point.environment point) :=
    readback ▸ data.positive.2
  rewrite [periodDensity_derivative _ _ _ defined positive,
    periodDensity_eval _ _ _ defined positive, readback, connection.determinant_eq,
    trace_eq_determinant differential direction]
  let determinant := data.form.determinant
  let slope := (metric.determinant.derivative direction).eval (Point.environment point)
  have nonzero := Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) data.positive.2.ne'
  have identity := QuarterPeriod.density_derivative_identity determinant time (norm_ne_zero data.positive.2 time)
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = slope * (2 * determinant * QuarterPeriod.densityDerivative determinant time -
        QuarterPeriod.densityKernel determinant time) := by
      change (slope * QuarterPeriod.densityDerivative determinant time -
        QuarterPeriod.densityKernel determinant time * (slope / (2 * determinant))) *
          (2 * determinant) = _
      calc
        _ = slope * (2 * determinant * QuarterPeriod.densityDerivative determinant time) -
            QuarterPeriod.densityKernel determinant time * ((slope / (2 * determinant)) *
              (2 * determinant)) := by ring1
        _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1
    _ = (slope / 2 * QuarterPeriod.primitiveDerivative determinant time) * (2 * determinant) := by
      rewrite [identity]
      calc
        _ = ((slope / 2) * 2) * (determinant * QuarterPeriod.primitiveDerivative determinant time) := by
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
        _ = _ := by ring1

/-- The two original normalized connection coefficients weighted by one auxiliary period density slice.

Both coefficients consume the same retained rational density-to-metric ratio. -/
def periodConnection (time : Rational) : Data.Vector (RationalFunction 2) 2 :=
  let ratio := RationalFunction.div (periodDensity connection.determinant time) metric.xx
  vectorOfFn fun direction => RationalFunction.mul ratio (original.forms.get direction).c

/-- Each auxiliary connection coefficient is built from the original form and the common density ratio. -/
theorem periodConnection_eq (time : Rational) (direction : Fin 2) :
    (periodConnection original time).get direction =
      RationalFunction.mul (RationalFunction.div (periodDensity connection.determinant time) metric.xx)
        (original.forms.get direction).c := by
  unfold periodConnection
  rw [vectorOfFn_apply]

/-- Read the literal denominator of the original period-weighted connection coefficient. -/
theorem periodConnection_denominator_eval (time : Rational) (point : Point Rational)
    (admitted : metric.Admitted point) (direction : Fin 2) :
    let coordinate := Point.environment point
    ((periodConnection original time).get direction).denominator.eval coordinate =
      (connection.determinant.denominator.eval coordinate ^ 2 *
        QuarterPeriod.norm (connection.determinant.eval coordinate) time) *
      metric.xx.numerator.eval coordinate * (original.forms.get direction).c.denominator.eval coordinate := by
  dsimp only
  rw [periodConnection_eq original time direction]
  change (Sparse.mul (Sparse.mul (periodDensity connection.determinant time).denominator metric.xx.numerator)
    (original.forms.get direction).c.denominator).eval (Point.environment point) = _
  rw [Sparse.eval_mul, Sparse.eval_mul, periodDensity_denominator_eval _ _ _
    (connection.determinant_defined point admitted.1)]

/-- The original Gaussian curvature weighted by one auxiliary period density slice. -/
def periodGaussian (time : Rational) : RationalFunction 2 :=
  RationalFunction.mul original.gaussian (periodDensity connection.determinant time)

/-- Every auxiliary connection coefficient is defined at the same admitted point of the original metric. -/
theorem periodConnection_defined (time : Rational) (point : Point Rational) (admitted : metric.Admitted point)
    (direction : Fin 2) : ((periodConnection original time).get direction).Defined (Point.environment point) := by
  have positive := (connection.determinant_eval point admitted.1).symm ▸ admitted.2.2
  have densityDefined := periodDensity_defined connection.determinant time (Point.environment point)
    (connection.determinant_defined point admitted.1) positive
  rewrite [periodConnection_eq original time direction]
  exact RationalFunction.defined_mul _ _ _
    (RationalFunction.defined_div _ _ _ densityDefined admitted.2.1.ne')
    (original.forms_defined point admitted direction).2.2.1

/-- The actual period connection slice contracts the original connection with the same velocity and period weight. -/
theorem periodConnection_value (time : Rational) (point : Point Rational) (admitted : metric.Admitted point)
    (velocity : Point Rational) :
    RationalForm.value (periodConnection original time) point velocity =
      QuarterPeriod.densityKernel (metric.formAt point).determinant time *
        ((connection.along point velocity).c / (metric.formAt point).matrix.a) := by
  let values := Curvature.Values.ofExpressions connection point admitted
  let density := periodDensity connection.determinant time
  let ratio := RationalFunction.div density metric.xx
  have positive := (connection.determinant_eval point admitted.1).symm ▸ admitted.2.2
  rw [value original values.differential density ratio (periodConnection original time) rfl
      (periodConnection_eq original time) velocity,
    connection.along_eval point admitted values.data values.retained values.connection velocity,
    values.differential.forms_eq 0, values.differential.forms_eq 1]
  dsimp only [density]
  rw [periodDensity_eval _ _ _ (connection.determinant_defined point admitted.1) positive,
    connection.determinant_eval point admitted.1, values.data.form_eq]
  dsimp only [Connection.along, Matrix.add, Matrix.scalarScale]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The weighted Gaussian slice reads the same original curvature and the determinant-weighted period kernel. -/
theorem periodGaussian_eval (time : Rational) (curvature : Curvature differential) :
    (periodGaussian original time).eval (Point.environment point) =
      curvature.gaussian * QuarterPeriod.densityKernel data.form.determinant time := by
  have readback := (connection.determinant_eval point admitted.1).trans
    (congrArg Gram.determinant data.form_eq).symm
  have positive : 0 < connection.determinant.eval (Point.environment point) := readback ▸ data.positive.2
  unfold periodGaussian
  rewrite [RationalFunction.eval_mul, original.gaussian_eval curvature,
    periodDensity_eval _ _ _ (connection.determinant_defined point admitted.1) positive, readback]
  rfl

/-- The spatial exterior coefficient of an original auxiliary connection slice. -/
def periodExterior (time : Rational) : RationalFunction 2 :=
  let forms := periodConnection original time
  RationalFunction.sub ((forms.get 1).derivative 0) ((forms.get 0).derivative 1)

/-- The exterior slice is the curl of its actual retained connection coefficient bank. -/
theorem periodExterior_eq_forms (time : Rational) :
    periodExterior original time =
      RationalFunction.sub (((periodConnection original time).get 1).derivative 0)
        (((periodConnection original time).get 0).derivative 1) := (rfl)

/-- The coefficient of the auxiliary derivative in the original curvature exterior identity. -/
def periodExteriorDefectScale : Rational :=
  (((metric.determinant.derivative 0).eval (Point.environment point) / 2) / data.form.matrix.a) *
    (differential.forms.get 1).c -
  (((metric.determinant.derivative 1).eval (Point.environment point) / 2) / data.form.matrix.a) *
    (differential.forms.get 0).c

/-- The defect scale is the alternating original determinant derivatives and connection entries. -/
theorem periodExteriorDefectScale_eq :
    periodExteriorDefectScale differential =
      (((metric.determinant.derivative 0).eval (Point.environment point) / 2) / data.form.matrix.a) *
        (differential.forms.get 1).c -
      (((metric.determinant.derivative 1).eval (Point.environment point) / 2) / data.form.matrix.a) *
        (differential.forms.get 0).c := (rfl)

/-- Each original period-weighted connection slice satisfies the signed exterior identity up to a segment derivative.

The discrepancy is the derivative of the quarter-period primitive times a
coefficient independent of the auxiliary time. Its two endpoint values
are zero, so auxiliary integration recovers the signed curvature identity. -/
theorem periodExterior_eq (time : Rational) (curvature : Curvature differential) :
    (periodExterior original time).eval (Point.environment point) +
      (periodGaussian original time).eval (Point.environment point) =
        periodExteriorDefectScale differential * QuarterPeriod.primitiveDerivative data.form.determinant time := by
  let density := periodDensity connection.determinant time
  let ratio := RationalFunction.div density metric.xx
  let forms := periodConnection original time
  let derivatives := vectorOfFn fun (direction : Fin 2) =>
    vectorOfFn fun (formIndex : Fin 2) => (forms.get formIndex).derivative direction
  let exterior := periodExterior original time
  have derivativesEq (direction formIndex : Fin 2) :
      (derivatives.get direction).get formIndex = (forms.get formIndex).derivative direction := by
    dsimp only [derivatives]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    rfl
  have exteriorEq : exterior = RationalFunction.sub
      ((derivatives.get 0).get 1) ((derivatives.get 1).get 0) := by
    rewrite [derivativesEq 0 1, derivativesEq 1 0]
    rfl
  have positive := (connection.determinant_eval point admitted.1).symm ▸ admitted.2.2
  have densityDefined := periodDensity_defined connection.determinant time (Point.environment point)
    (connection.determinant_defined point admitted.1) positive
  have defect := exterior_defect original differential density ratio forms derivatives exterior
    rfl (periodConnection_eq original time) derivativesEq exteriorEq densityDefined curvature
  unfold periodGaussian
  rewrite [RationalFunction.eval_mul, original.gaussian_eval curvature]
  change exterior.eval (Point.environment point) + curvature.gaussian * density.eval (Point.environment point) = _
  rewrite [defect]
  dsimp only [density]
  rewrite [period_trace_defect differential time 0, period_trace_defect differential time 1]
  unfold periodExteriorDefectScale
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
