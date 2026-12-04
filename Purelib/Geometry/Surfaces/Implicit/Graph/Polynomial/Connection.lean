module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
-- The comparison reduces the three original polynomial metric expressions.
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Values
-- The intrinsic curvature readback reduces the original Gram matrix product rule.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # The original induced connection of a rational polynomial graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The exact second partials of the same original sparse polynomial height. -/
@[expose] public def polynomialHessian (height : Sparse Rational 2) (point : Point Rational) : Matrix Rational :=
  ⟨((height.derivative 0).derivative 0).eval point.environment,
   ((height.derivative 0).derivative 1).eval point.environment,
   ((height.derivative 1).derivative 0).eval point.environment,
   ((height.derivative 1).derivative 1).eval point.environment⟩

/-- The original retained Levi–Civita expression bank of the graph metric. -/
public def polynomialConnection (height : Sparse Rational 2) :
    Connection.Expressions (polynomialMetric height) (Field.Expressions.ofMetric (polynomialMetric height)) :=
  Connection.Expressions.ofPartials (Field.Expressions.ofMetric (polynomialMetric height))

/-- Differentiating the original metric takes the product rule of its actual two height partials. -/
private theorem metricDerivative_eq (height : Sparse Rational 2) (point : Point Rational) (axis : Fin 2) :
    let a := (height.derivative 0).eval point.environment
    let b := (height.derivative 1).eval point.environment
    let da := ((height.derivative 0).derivative axis).eval point.environment
    let db := ((height.derivative 1).derivative axis).eval point.environment
    (polynomialMetric height).derivative point axis =
      ⟨2 * a * da, da * b + a * db, da * b + a * db, 2 * b * db⟩ := by
  dsimp only [Field.derivative, Field.coefficientMatrix, Field.differentiate, polynomialMetric]
  apply Matrix.ext <;>
    simp only [-eq_self, -iff_self, RationalFunction.derivative_eval_ofPolynomial, Sparse.eval_partial_add,
      Sparse.eval_partial_mul, Sparse.eval_partial_constant] <;> ring1

/-- The original lowered connection matrices are the same height Hessian times each slope. -/
private theorem lowered_eq (height : Sparse Rational 2) (point : Point Rational) :
    let data := Field.Differential.ofPoint (Field.Expressions.ofMetric (polynomialMetric height)) point
      (polynomialMetric_admitted height point)
    let slope := polynomialSlope height point
    let second := polynomialHessian height point
    Connection.firstKind data 0 = Matrix.scalarScale slope.x second ∧
      Connection.firstKind data 1 = Matrix.scalarScale slope.y second := by
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric (polynomialMetric height)) point
    (polynomialMetric_admitted height point)
  let slope := polynomialSlope height point
  let second := polynomialHessian height point
  have mixed := Sparse.eval_partial_commute 1 0 point.environment height
  have half (input out : Rational) (twice : input = out * 2) : input / 2 = out := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide +kernel)
    exact (Fraction.Field.div_mul_cancel_of_ne input 2 (by decide +kernel)).trans twice
  change Connection.firstKind data 0 = Matrix.scalarScale slope.x second ∧
    Connection.firstKind data 1 = Matrix.scalarScale slope.y second
  constructor
  · unfold Connection.firstKind
    rw [data.first_original 0, data.first_original 1, metricDerivative_eq, metricDerivative_eq]
    apply Matrix.ext <;> apply half <;>
      dsimp only [Matrix.scalarScale, polynomialSlope, polynomialHessian, slope, second]
    all_goals
      first
      | rw [mixed]
        ring1
      | ring1
  · unfold Connection.firstKind
    rw [data.first_original 0, data.first_original 1, metricDerivative_eq, metricDerivative_eq]
    apply Matrix.ext <;> apply half <;>
      dsimp only [Matrix.scalarScale, polynomialSlope, polynomialHessian, slope, second]
    all_goals
      first
      | rw [mixed]
        ring1
      | ring1

/-- The original graph inverse sends the slope covector to the slope divided by its Gram determinant. -/
private theorem inverse_slope (slope : Point Rational) :
    let original := gram slope
    original.inverse.a * slope.x + original.inverse.b * slope.y = slope.x / original.determinant ∧
      original.inverse.c * slope.x + original.inverse.d * slope.y = slope.y / original.determinant := by
  dsimp only [Gram.inverse]
  rw [gram, Gram.ofCoefficients_matrix]
  dsimp only [tangentX, tangentY, Vector3.dot]
  constructor <;> simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Same-point covariant acceleration of the original induced graph metric.

The exact Hessian of the original height supplies its second directional
derivative. The correction uses the original slope and metric determinant.
-/
public theorem polynomialCovariantAcceleration_eq (height : Sparse Rational 2)
    (point velocity second : Point Rational) :
    let slope := polynomialSlope height point
    let hessian := polynomialHessian height point
    let determinant := (gram slope).determinant
    let changeHeight := hessian.a * velocity.x ^ 2 +
      (hessian.b + hessian.c) * velocity.x * velocity.y + hessian.d * velocity.y ^ 2
    (polynomialConnection height).covariantDerivative point velocity velocity second =
      ⟨second.x + (slope.x / determinant) * changeHeight,
        second.y + (slope.y / determinant) * changeHeight⟩ := by
  let admitted := polynomialMetric_admitted height point
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric (polynomialMetric height)) point admitted
  let connection := Connection.ofDifferential data
  let slope := polynomialSlope height point
  let hessian := polynomialHessian height point
  let determinant := (gram slope).determinant
  let changeHeight := hessian.a * velocity.x ^ 2 +
    (hessian.b + hessian.c) * velocity.x * velocity.y + hessian.d * velocity.y ^ 2
  have read := (polynomialConnection height).covariantDerivative_eval point admitted data rfl connection
    velocity velocity second
  change (polynomialConnection height).covariantDerivative point velocity velocity second =
    ⟨second.x + (slope.x / determinant) * changeHeight,
      second.y + (slope.y / determinant) * changeHeight⟩
  rw [read]
  have lowered := lowered_eq height point
  have source : data.inverse = (gram slope).inverse := by
    rw [data.inverse_eq, data.form_eq, polynomialMetric_formAt]
  have raised₀ : connection.coefficients.get 0 = Matrix.scalarScale (slope.x / determinant) hessian := by
    rw [connection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.b (connection.lowered.get 1)) = _
    rw [connection.lowered_eq 0, connection.lowered_eq 1, lowered.1, lowered.2, source, ← (inverse_slope slope).1]
    apply Matrix.ext <;> dsimp only [Matrix.scalarScale, Matrix.add] <;> ring1
  have raised₁ : connection.coefficients.get 1 = Matrix.scalarScale (slope.y / determinant) hessian := by
    rw [connection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale data.inverse.c (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.d (connection.lowered.get 1)) = _
    rw [connection.lowered_eq 0, connection.lowered_eq 1, lowered.1, lowered.2, source, ← (inverse_slope slope).2]
    apply Matrix.ext <;> dsimp only [Matrix.scalarScale, Matrix.add] <;> ring1
  dsimp only [Connection.covariantDerivative, Connection.along]
  rw [raised₀, raised₁]
  apply Point.ext <;>
    dsimp only [Connection.formMatrix, Matrix.scalarScale, Matrix.add, changeHeight] <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
      ite_eq_right (by decide +kernel : (1 : Fin 2).val ≠ 0)] <;> ring1

/-- A true horizontal ambient level arc reads the original intrinsic turning through its planar jets.

The two equations express vanishing of the vertical components of the
original physical velocity and acceleration. The scalar is the intrinsic
unweighted alternating quotient, retaining one exact Gram determinant.
-/
public theorem polynomialLevelTurning_eq (height : Sparse Rational 2) (point velocity second : Point Rational)
    (horizontal : let slope := polynomialSlope height point
      slope.x * velocity.x + slope.y * velocity.y = 0)
    (secondHorizontal : let slope := polynomialSlope height point
      let hessian := polynomialHessian height point
      hessian.a * velocity.x ^ 2 + (hessian.b + hessian.c) * velocity.x * velocity.y + hessian.d * velocity.y ^ 2 +
        (slope.x * second.x + slope.y * second.y) = 0) :
    Connection.Geodesic.covariantTurningExpression (polynomialConnection height) point velocity velocity second =
      (positionDeterminant velocity second / ((polynomialMetric height).formAt point).determinant) /
        (velocity.x ^ 2 + velocity.y ^ 2) := by
  let slope := polynomialSlope height point
  let hessian := polynomialHessian height point
  let determinant := (gram slope).determinant
  let heightAcceleration := hessian.a * velocity.x ^ 2 +
    (hessian.b + hessian.c) * velocity.x * velocity.y + hessian.d * velocity.y ^ 2
  have detNonzero : determinant ≠ 0 :=
    ((show (0 : Rational) < 1 by decide +kernel).trans_le (gram_determinant_floor slope)).ne'
  have vertical : heightAcceleration = -(slope.x * second.x + slope.y * second.y) := by
    calc
      _ = (heightAcceleration + (slope.x * second.x + slope.y * second.y)) -
          (slope.x * second.x + slope.y * second.y) := by ring1
      _ = _ := by rw [secondHorizontal]; ring1
  have numerator :
      positionDeterminant velocity ((polynomialConnection height).covariantDerivative point velocity velocity second) =
        positionDeterminant velocity second / determinant := by
    rw [polynomialCovariantAcceleration_eq]
    change positionDeterminant velocity
      ⟨second.x + (slope.x / determinant) * heightAcceleration,
        second.y + (slope.y / determinant) * heightAcceleration⟩ = _
    apply Fraction.Field.mul_right_cancel_of_ne detNonzero
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ detNonzero]
    have first := Fraction.Field.div_mul_cancel_of_ne slope.x determinant detNonzero
    have last := Fraction.Field.div_mul_cancel_of_ne slope.y determinant detNonzero
    dsimp only [positionDeterminant]
    calc
      _ = determinant * (velocity.x * second.y - second.x * velocity.y) +
          heightAcceleration * (velocity.x * (slope.y / determinant * determinant) -
            (slope.x / determinant * determinant) * velocity.y) := by ring1
      _ = (velocity.x * second.y - second.x * velocity.y) +
          (slope.x * velocity.x + slope.y * velocity.y) * (slope.x * second.y - second.x * slope.y) := by
        rw [first, last, vertical, show determinant = (gram slope).determinant from rfl, gram_determinant]
        ring1
      _ = _ := by rw [horizontal]; ring1
  have norm : ((polynomialMetric height).formAt point).quadrance velocity = velocity.x ^ 2 + velocity.y ^ 2 := by
    rw [polynomialMetric_formAt]
    change (gram slope).quadrance velocity = _
    dsimp only [Gram.quadrance, Gram.pairing]
    rw [gram, Gram.ofCoefficients_matrix]
    dsimp only [tangentX, tangentY, Vector3.dot]
    calc
      _ = velocity.x ^ 2 + velocity.y ^ 2 + (slope.x * velocity.x + slope.y * velocity.y) ^ 2 := by ring1
      _ = _ := by rw [horizontal]; ring1
  rw [Connection.Geodesic.covariantTurningExpression, numerator, norm, polynomialMetric_formAt]

/-- The original polynomial graph curvature reads the exact induced height Hessian quotient.

The two shared third derivatives arise from the actual ordered second
partials of the polynomial metric. The intrinsic graph identity cancels
those terms from the original Levi–Civita expression.
-/
public theorem polynomialGaussian_eq (height : Sparse Rational 2) (point : Point Rational)
    {partials : Field.Expressions (polynomialMetric height)}
    {connection : Connection.Expressions (polynomialMetric height) partials}
    (expression : Curvature.Expressions connection) :
    expression.gaussian.eval point.environment =
      (polynomialHessian height point).determinant / ((polynomialMetric height).formAt point).determinant ^ 2 := by
  let admitted := polynomialMetric_admitted height point
  let values := Curvature.Values.ofExpressions connection point admitted
  let first := polynomialSlope height point
  let second := polynomialHessian height point
  let environment := point.environment
  let xxy := (((height.derivative 0).derivative 1).derivative 0).eval environment
  let xyy := (((height.derivative 1).derivative 1).derivative 0).eval environment
  have mixed := Sparse.eval_partial_commute 0 1 environment height
  have thirdX := Sparse.eval_partial_commute_after 0 0 1 environment height
  have thirdY := (Sparse.eval_partial_commute_after 1 0 1 environment height).symm.trans
    (Sparse.eval_partial_commute 0 1 environment (height.derivative 1)).symm
  have symmetric : second.c = second.b := mixed
  have firstForm : values.data.form = gram first :=
    values.data.form_eq.trans (polynomialMetric_formAt height point)
  have dx : values.data.first.get 0 = gramDerivative first ⟨second.a, second.b⟩ := by
    rw [values.data.first_original, metricDerivative_eq]
    unfold gramDerivative
    dsimp only [first, second, polynomialSlope, polynomialHessian]
    rw [mixed]
  have dy : values.data.first.get 1 = gramDerivative first ⟨second.b, second.d⟩ := by
    rw [values.data.first_original, metricDerivative_eq]
    rfl
  have cross : ((values.data.second.get 0).get 1).b =
      xxy * first.y + second.b ^ 2 + second.a * second.d + first.x * xyy := by
    rw [values.data.second_original]
    dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix, polynomialMetric,
      first, second, polynomialSlope, polynomialHessian, xxy, xyy, environment]
    rw [RationalFunction.derivative_eval_second_ofPolynomial, Sparse.eval_partial_second_mul, mixed]
    ring1
  have xx : ((values.data.second.get 0).get 0).d = 2 * (second.b ^ 2 + first.y * xxy) := by
    rw [values.data.second_original]
    dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix, polynomialMetric,
      first, second, polynomialSlope, polynomialHessian, xxy, environment]
    rw [RationalFunction.derivative_eval_second_ofPolynomial, Sparse.eval_partial_second_add,
      Sparse.eval_partial_second_constant, Sparse.eval_partial_second_mul, mixed, thirdX]
    ring1
  have yy : ((values.data.second.get 1).get 1).a = 2 * (second.b ^ 2 + first.x * xyy) := by
    rw [values.data.second_original]
    dsimp only [Field.secondDerivative, Field.differentiate, Field.coefficientMatrix, polynomialMetric,
      first, second, polynomialSlope, polynomialHessian, xyy, environment]
    rw [RationalFunction.derivative_eval_second_ofPolynomial, Sparse.eval_partial_second_add,
      Sparse.eval_partial_second_constant, Sparse.eval_partial_second_mul, thirdY]
    ring1
  have formula := intrinsic_gaussian values.curvature first second symmetric firstForm dx dy xxy xyy cross xx yy
  have read := expression.gaussian_eval values.curvature
  rw [values.data.form_eq] at formula
  exact read.trans formula

end Purelib.Geometry.Surfaces.Implicit.Graph
