module

import Purelib.Geometry.Plane.Metric.UpperHalfPlane.Mobius
import Purelib.Geometry.Plane.Metric.UpperHalfPlane.Geodesic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.UpperHalfPlane
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual curvature of a nonflat varying rational metric

The conformal coefficient is the original polynomial `1+x²+y²`. The complete
connection expressions and their actual rational derivatives supply its
curvature at the origin, independently of the asserted scalar result.
-/

namespace TestPurelib.Geometry.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Every original two-coordinate index is one of the displayed two indices. -/
private theorem index_cases (index : Fin 2) : index = 0 ∨ index = 1 := by
  have cases : index.val = 0 ∨ index.val = 1 := by omega0
  cases cases with
  | inl zero => exact Or.inl (Fin.ext zero)
  | inr one => exact Or.inr (Fin.ext one)

/-- The original nonconstant conformal coefficient table. -/
private def coefficient : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]

/-- The original varying conformal field, retaining the same coefficient owner on both axes. -/
private def metric : Field :=
  let value := RationalFunction.ofPolynomial coefficient
  ⟨value, RationalFunction.constant 0, value⟩

/-- The original exact coordinate point. -/
private def point : Point Rational := ⟨0, 0⟩

/-- The original metric and all its coefficient denominators are admitted at the origin. -/
private theorem admitted : metric.Admitted point := by decide

/-- The retained original first and second coefficient partials. -/
private def partials := Field.Expressions.ofMetric metric

/-- The actual rational connection expressions constructed from that same partial bank. -/
private def expressions := Connection.Expressions.ofPartials partials

/-- The retained metric, inverse and derivative readings of the original admitted point. -/
private def data := Field.Differential.ofPoint partials point admitted

/-- The actual pointwise Levi–Civita connection using the retained inverse. -/
private def connection := Connection.ofDifferential data

/-- The actual differentiated connection retaining the same original partial bank and point. -/
private def differential := Connection.Differential.ofConnection expressions data rfl connection

/-- The original connection's actual curvature construction. -/
private def curvature := Curvature.ofDifferential differential

/-- The retained original form is the identity at this exact point. -/
private theorem form_value : data.form = Gram.ofCoefficients 1 0 1 := by
  rewrite [data.form_eq]
  change Gram.ofCoefficients
    (metric.xx.eval (Point.environment point)) (metric.xy.eval (Point.environment point))
    (metric.yy.eval (Point.environment point)) = _
  have xx : metric.xx.eval (Point.environment point) = 1 := by decide
  have xy : metric.xy.eval (Point.environment point) = 0 := by decide
  have yy : metric.yy.eval (Point.environment point) = 1 := by decide
  rewrite [xx, xy, yy]
  rfl

/-- The actual original inverse cache is the identity at this point. -/
private theorem inverse_value : data.inverse = ⟨1, 0, 0, 1⟩ := by
  rewrite [data.inverse_eq, form_value]
  decide

/-- Both original first coefficient derivatives vanish at the origin. -/
private theorem first_value (index : Fin 2) : data.first.get index = ⟨0, 0, 0, 0⟩ := by
  rewrite [data.first_original]
  have cases := index_cases index
  cases cases with
  | inl zero => rewrite [zero]; decide
  | inr one => rewrite [one]; decide

/-- The original two same-coordinate second coefficient derivatives equal twice the identity. -/
private theorem second_diagonal (index : Fin 2) :
    (data.second.get index).get index = ⟨2, 0, 0, 2⟩ := by
  rewrite [data.second_original]
  have cases := index_cases index
  cases cases with
  | inl zero => rewrite [zero]; decide
  | inr one => rewrite [one]; decide

/-- The two original mixed coordinate second coefficient derivatives vanish. -/
private theorem second_mixed : (data.second.get 0).get 1 = ⟨0, 0, 0, 0⟩ ∧
    (data.second.get 1).get 0 = ⟨0, 0, 0, 0⟩ := by
  constructor <;> rewrite [data.second_original] <;> decide

/-- Both actual first-kind connection matrices vanish at this original point. -/
private theorem lowered_zero (index : Fin 2) :
    (expressions.lowered.get index).coefficientMatrix point = ⟨0, 0, 0, 0⟩ := by
  rewrite [expressions.lowered_eval point admitted data rfl index, Connection.firstKind,
    first_value 0, first_value 1]
  split <;> decide

/-- The first actual coordinate derivative of the first raised coefficient matrix. -/
private theorem first_derivative : (differential.derivatives.get 0).get 0 = ⟨1, 0, 0, -1⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 0 0, inverse_value]
  change Matrix.add (Matrix.scalarScale 1 (Connection.firstKindDerivative data 0 0))
    (Matrix.scalarScale 0 (Connection.firstKindDerivative data 0 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_diagonal 0, second_mixed.1]
  decide

/-- The second actual coordinate derivative of the second raised coefficient matrix. -/
private theorem second_derivative : (differential.derivatives.get 1).get 1 = ⟨-1, 0, 0, 1⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 1 1, inverse_value]
  change Matrix.add (Matrix.scalarScale 0 (Connection.firstKindDerivative data 1 0))
    (Matrix.scalarScale 1 (Connection.firstKindDerivative data 1 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_mixed.2, second_diagonal 1]
  decide

/-- The actual derivative cache also retains the remaining first-coordinate component. -/
private theorem first_second_derivative : (differential.derivatives.get 0).get 1 = ⟨0, 1, 1, 0⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 0 1, inverse_value]
  change Matrix.add (Matrix.scalarScale 0 (Connection.firstKindDerivative data 0 0))
    (Matrix.scalarScale 1 (Connection.firstKindDerivative data 0 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_diagonal 0, second_mixed.1]
  decide

/-- The actual derivative cache retains the remaining second-coordinate component. -/
private theorem second_first_derivative : (differential.derivatives.get 1).get 0 = ⟨0, 1, 1, 0⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 1 0, inverse_value]
  change Matrix.add (Matrix.scalarScale 1 (Connection.firstKindDerivative data 1 0))
    (Matrix.scalarScale 0 (Connection.firstKindDerivative data 1 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_mixed.2, second_diagonal 1]
  decide

/-- Both actual original connection forms vanish at this point. -/
private theorem forms_zero (direction : Fin 2) : differential.forms.get direction = ⟨0, 0, 0, 0⟩ := by
  have coefficients (index : Fin 2) : connection.coefficients.get index = ⟨0, 0, 0, 0⟩ := by
    rewrite [connection.coefficients_eq, Connection.raise, connection.lowered_eq 0, connection.lowered_eq 1,
      ← expressions.lowered_eval point admitted data rfl 0,
      ← expressions.lowered_eval point admitted data rfl 1, lowered_zero 0, lowered_zero 1]
    split <;> apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;>
      simp only [mul_zero, add_zero, -eq_self, -iff_self] <;> rfl
  rewrite [differential.forms_eq, coefficients 0, coefficients 1, Connection.formMatrix]
  split <;> rfl

/-- The original connection's actual mixed-coordinate curvature matrix. -/
private theorem curvature_value : curvature.matrix = ⟨0, -2, 2, 0⟩ := by
  rewrite [curvature.matrix_eq]
  dsimp only [Curvature.matrixFormula, Connection.Differential.formDerivative]
  rewrite [first_derivative, first_second_derivative,
    second_first_derivative, second_derivative, forms_zero 0, forms_zero 1]
  decide

/-- The actual mixed-coordinate curvature matrix has nonzero rotation coefficient. -/
example : curvature.matrix = ⟨0, -2, 2, 0⟩ := curvature_value

/-- The original varying metric has exact Gaussian curvature minus two at the origin. -/
example : curvature.gaussian = -2 := by
  rewrite [curvature.gaussian_eq, Curvature.gaussianFormula, curvature_value, form_value]
  decide

/-- The original rational Gaussian expression evaluates to the same exact nonflat curvature. -/
example : (Curvature.Expressions.ofConnection expressions).gaussian.eval (Point.environment point) = -2 := by
  rewrite [Curvature.Expressions.gaussian_eval _ curvature, curvature.gaussian_eq,
    Curvature.gaussianFormula, curvature_value, form_value]
  decide

/-- The Gaussian curvature is the sectional quotient of the same retained actual curvature matrix. -/
example : curvature.gaussian * data.form.determinant =
    data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d :=
  curvature.gaussian_mul_determinant

/-- The same retained original metric second bank obeys the derived coordinate commutation law. -/
example (first second : Fin 2) : (data.second.get first).get second = (data.second.get second).get first :=
  data.second_commute first second

/-- The same metric has curvature minus one at a point of negative height. -/
example :
    (Curvature.Expressions.ofConnection (.ofPartials (.ofMetric
      Purelib.Geometry.Plane.Metric.UpperHalfPlane.metric))).gaussian.eval
        (Point.environment ⟨0, -2⟩) = -1 :=
  Purelib.Geometry.Plane.Metric.UpperHalfPlane.gaussian ⟨0, -2⟩ (by decide +kernel)

end TestPurelib.Geometry.Curvature

namespace TestPurelib.Geometry.UpperHalfPlane

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Metric.UpperHalfPlane

/-- The inversion with determinant one acts on a non-unit vertical point exactly. -/
example : (Mobius.mk 0 (-1) 1 0 (by decide +kernel)).apply ⟨0, 2⟩ =
    (⟨0, 1 / 2⟩ : Canonical) := by
  decide +kernel

/-- Möbius transformations preserve two-point separation, tangent quadrance, and group laws. -/
example (map : Mobius) (z w direction : Canonical) (hz : 0 < z.im) (hw : 0 < w.im) :
    Mobius.separation (map.apply z) (map.apply w) = Mobius.separation z w ∧
    (metric.formAt ⟨(map.apply z).re, (map.apply z).im⟩).quadrance
      ⟨(map.tangent z direction).re, (map.tangent z direction).im⟩ =
      (metric.formAt ⟨z.re, z.im⟩).quadrance ⟨direction.re, direction.im⟩ ∧
    map.inv.apply (map.apply z) = z :=
  ⟨map.separation_eq hz hw, map.tangent_quadrance_eq hz direction, map.apply_inv hz⟩

/-- Points with different abscissae determine a unique symmetric boundary-centred circle. -/
example :
    let first : Canonical := ⟨0, 1⟩
    let second : Canonical := ⟨1, 1⟩
    (Geodesic.through first second (by decide +kernel)).Contains second ∧
    Geodesic.through first second (by decide +kernel) =
      Geodesic.through second first (by decide +kernel) :=
  ⟨Geodesic.through_second _ _ (by decide +kernel) (by decide +kernel),
   Geodesic.through_symm (by decide +kernel) (by decide +kernel)⟩

end TestPurelib.Geometry.UpperHalfPlane
