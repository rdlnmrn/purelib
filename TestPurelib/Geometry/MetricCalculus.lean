module

import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Cast
import Purelib.LinearAlgebra.Coordinates2.Matrix

/-!
# Levi–Civita construction for a varying nonconformal rational metric

Both diagonal entries vary in both original coordinates, while the actual
off-diagonal entry varies in the first coordinate. The construction retains
the original coefficient partials and inverse across its connection caches.
Its actual differentiated connection and Gaussian curvature consume the same
retained metric second bank and original rational connection expressions.
-/

namespace TestPurelib.Geometry.MetricCalculus

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original positive quadratic diagonal coefficient table. -/
private def diagonal : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]

/-- The original varying symmetric field with distinct diagonal and off-diagonal owners. -/
private def metric : Field :=
  ⟨RationalFunction.ofPolynomial diagonal, RationalFunction.coordinate 0,
    RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) diagonal)⟩

/-- The original coordinate point at which the metric is admitted. -/
private def point : Point Rational := ⟨1, 2⟩

/-- Exact denominator and positivity evidence for that same metric and point. -/
private theorem admitted : metric.Admitted point := by decide

/-- The original metric's retained symbolic first and second coordinate partials. -/
private def expressions : metric.Expressions := Field.Expressions.ofMetric metric

/-- The retained metric, inverse and derivative readings of the original admitted point. -/
private def differential : metric.Differential point admitted :=
  Field.Differential.ofPoint expressions point admitted

/-- The actual connection constructed from those same retained inverse and derivative caches. -/
private def connection : Connection differential := Connection.ofDifferential differential

/-- The point builder retains the supplied derivative-bank owner literally. -/
example : differential.expressions = expressions := rfl

/-- The original varying field has the expected metric coefficients at the admitted point. -/
private theorem form_values : differential.form.matrix = ⟨6, 1, 1, 12⟩ := by decide

/-- The first partial retains both changing diagonal coefficients and the changing off-diagonal coefficient. -/
private theorem dx_values : differential.first.get 0 = ⟨2, 1, 1, 4⟩ := by decide

/-- The cached second coordinate partial uses the two actual changing diagonal coefficients. -/
private theorem dy_values : differential.first.get 1 = ⟨4, 0, 0, 8⟩ := by decide

/-- The displayed determinant literal has its owned denominator-one readback. -/
private theorem determinant_literal : (71 : Rational) = Fraction.Cast.fromInt 71 := by
  change ((71 : Nat) : Rational) = _
  exact Fraction.Cast.natCast_eq_fromInt 71

/-- The actual retained inverse has the original determinant seventy-one. -/
private theorem inverse_values : differential.inverse = ⟨12 / 71, -1 / 71, -1 / 71, 6 / 71⟩ := by
  have determinant : differential.form.determinant = 71 := by
    rewrite [Gram.determinant_coordinate, form_values]
    change (6 : Rational) * 12 - 1 * 1 = 71
    rewrite [determinant_literal]
    decide
  rewrite [differential.inverse_eq, Gram.inverse, form_values, determinant]
  rfl

/-- The first-kind cache consumes the actual two retained derivative matrices. -/
private theorem lowered_first : connection.lowered.get 0 = ⟨1, 2, 2, -2⟩ := by
  rewrite [connection.lowered_eq 0]
  dsimp only [Connection.firstKind]
  rewrite [dx_values, dy_values]
  decide

/-- The second first-kind cache consumes the actual two retained derivative matrices. -/
private theorem lowered_second : connection.lowered.get 1 = ⟨-1, 2, 2, 4⟩ := by
  rewrite [connection.lowered_eq 1]
  dsimp only [Connection.firstKind]
  rewrite [dx_values, dy_values]
  decide

/-- The first raised coefficient matrix is constructed from the actual retained metric differential. -/
private theorem coefficients_first : connection.coefficients.get 0 = ⟨13 / 71, 22 / 71, 22 / 71, -28 / 71⟩ := by
  rewrite [connection.coefficients_eq 0]
  dsimp only [Connection.raise]
  rewrite [inverse_values, lowered_first, lowered_second]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The second raised coefficient matrix is constructed from the actual retained metric differential. -/
private theorem coefficients_second : connection.coefficients.get 1 = ⟨-7 / 71, 10 / 71, 10 / 71, 26 / 71⟩ := by
  rewrite [connection.coefficients_eq 1]
  dsimp only [Connection.raise]
  rewrite [inverse_values, lowered_first, lowered_second]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- Both retained raised coefficient matrices satisfy the original torsion-free coordinate law. -/
example (index : Fin 2) : (connection.coefficients.get index).c =
    (connection.coefficients.get index).b := connection.torsion_free index

/-- All six independent original metric-compatibility equations follow from the constructed connection. -/
example : connection.Compatible := connection.metric_compatibility

/-- The actual rational connection expressions use the same retained original metric partial bank. -/
private def connectionExpressions := Connection.Expressions.ofPartials expressions

/-- The actual differentiated connection uses those same expressions, point and connection caches. -/
private def connectionDifferential :=
  Connection.Differential.ofConnection connectionExpressions differential rfl connection

/-- The original varying nonconformal metric's actual curvature construction. -/
private def curvature := Curvature.ofDifferential connectionDifferential

/-- Read the displayed integer numerators over the direct original determinant-square denominator. -/
private def matrixReading (a b c d : Int) : Matrix Rational :=
  let denominator := Fraction.Cast.fromInt 5041
  ⟨Fraction.Cast.fromInt a / denominator, Fraction.Cast.fromInt b / denominator,
    Fraction.Cast.fromInt c / denominator, Fraction.Cast.fromInt d / denominator⟩

/-- The original metric retains its determinant seventy-one. -/
private theorem determinant_value : differential.form.determinant = Fraction.Cast.fromInt 71 := by
  rewrite [Gram.determinant_coordinate, form_values]
  decide

/-- Both original same-coordinate second coefficient partials have the displayed constant readings. -/
private theorem second_diagonal : (differential.second.get 0).get 0 = ⟨2, 0, 0, 4⟩ ∧
    (differential.second.get 1).get 1 = ⟨2, 0, 0, 4⟩ := by
  constructor <;> rewrite [differential.second_original] <;> decide

/-- Both original mixed coefficient partials vanish, with their original source bank preserved. -/
private theorem second_mixed : (differential.second.get 0).get 1 = ⟨0, 0, 0, 0⟩ ∧
    (differential.second.get 1).get 0 = ⟨0, 0, 0, 0⟩ := by
  constructor <;> rewrite [differential.second_original] <;> decide

/-- The actual first coordinate inverse partial reads the quotient variation of the original cache. -/
private theorem inverse_dx : differential.inverseDerivative 0 = matrixReading (-268) (-25) (-25) (-134) := by
  rewrite [Field.Differential.inverseDerivative, Field.Differential.determinantDerivative,
    dx_values, determinant_value, form_values]
  decide

/-- The actual second coordinate inverse partial reads the same original quotient variation. -/
private theorem inverse_dy : differential.inverseDerivative 1 = matrixReading (-584) 96 96 (-292) := by
  rewrite [Field.Differential.inverseDerivative, Field.Differential.determinantDerivative,
    dy_values, determinant_value, form_values]
  decide

/-- The first actual coordinate partial of the first raised coefficient cache. -/
private theorem coefficients_dx_first : (connectionDifferential.derivatives.get 0).get 0 =
    matrixReading 609 (-728) (-728) (-1268) := by
  rewrite [connectionDifferential.derivative_eq, Connection.derivativeFormula, inverse_dx,
    lowered_first, lowered_second, inverse_values, Connection.firstKindDerivative,
    Connection.firstKindDerivative, second_diagonal.1, second_mixed.1]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The first actual coordinate partial of the second raised coefficient cache. -/
private theorem coefficients_dx_second : (connectionDifferential.derivatives.get 0).get 1 =
    matrixReading 38 534 534 (-344) := by
  rewrite [connectionDifferential.derivative_eq, Connection.derivativeFormula, inverse_dx,
    lowered_first, lowered_second, inverse_values, Connection.firstKindDerivative,
    Connection.firstKindDerivative, second_diagonal.1, second_mixed.1]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The second actual coordinate partial of the first raised coefficient cache. -/
private theorem coefficients_dy_first : (connectionDifferential.derivatives.get 1).get 0 =
    matrixReading (-609) (-124) (-124) 1410 := by
  rewrite [connectionDifferential.derivative_eq, Connection.derivativeFormula, inverse_dy,
    lowered_first, lowered_second, inverse_values, Connection.firstKindDerivative,
    Connection.firstKindDerivative, second_mixed.2, second_diagonal.2]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The second actual coordinate partial of the second raised coefficient cache. -/
private theorem coefficients_dy_second : (connectionDifferential.derivatives.get 1).get 1 =
    matrixReading (-38) (-463) (-463) (-508) := by
  rewrite [connectionDifferential.derivative_eq, Connection.derivativeFormula, inverse_dy,
    lowered_first, lowered_second, inverse_values, Connection.firstKindDerivative,
    Connection.firstKindDerivative, second_mixed.2, second_diagonal.2]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The actual differentiated connection has the displayed nonzero curvature matrix. -/
private theorem curvature_value : curvature.matrix = matrixReading (-95) (-1140) 570 95 := by
  rewrite [curvature.matrix_eq]
  dsimp only [Curvature.matrixFormula, Connection.Differential.formDerivative]
  rewrite [coefficients_dx_first, coefficients_dx_second,
    coefficients_dy_first, coefficients_dy_second, connectionDifferential.forms_eq,
    connectionDifferential.forms_eq, coefficients_first, coefficients_second]
  simp only [determinant_literal, -eq_self, -iff_self]
  decide

/-- The actual varying nonconformal metric has exact Gaussian curvature minus ninety-five over 5041. -/
example : curvature.gaussian = Fraction.Cast.fromInt (-95) / Fraction.Cast.fromInt 5041 := by
  rewrite [curvature.gaussian_eq, Curvature.gaussianFormula, curvature_value, form_values, determinant_value]
  decide

/-- The same original rational Gaussian expression reads that exact nonconformal curvature. -/
example : (Curvature.Expressions.ofConnection connectionExpressions).gaussian.eval (Point.environment point) =
    Fraction.Cast.fromInt (-95) / Fraction.Cast.fromInt 5041 := by
  rewrite [Curvature.Expressions.gaussian_eval _ curvature, curvature.gaussian_eq, Curvature.gaussianFormula,
    curvature_value, form_values, determinant_value]
  decide

/-- The actual varying nonconformal connection contractions differentiate to the original metric second partials. -/
example (direction formIndex : Fin 2) :
    connectionDifferential.metricDerivative direction formIndex =
      (differential.second.get direction).get formIndex :=
  connectionDifferential.metric_derivative direction formIndex

/-- The same actual nonflat curvature is skew with respect to its original varying metric. -/
example : Matrix.add (Matrix.mul curvature.matrix.transpose differential.form.matrix)
    (Matrix.mul differential.form.matrix curvature.matrix) = ⟨0, 0, 0, 0⟩ := curvature.metric_skew

/-- The same varying nonconformal curvature has the exact sectional formula on all original vector pairs. -/
example (first second : Point Rational) :
    differential.form.pairing first (curvature.apply first second second) =
      curvature.gaussian * (differential.form.quadrance first * differential.form.quadrance second -
        differential.form.pairing first second ^ 2) := curvature.sectional first second

end TestPurelib.Geometry.MetricCalculus
