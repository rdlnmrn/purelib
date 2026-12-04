module

import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Actual scaled curvature of a varying nonconformal rational metric

The density has varying numerator and denominator. The original metric has a
nonzero off-diagonal entry and determinant `2 lambda²`, preserving the supplied
parameter two. Its actual constructed connection gives the scaled exterior
coefficient five quarters and curvature-density coefficient minus five quarters at the origin.
The same retained parameter-two frame gives intrinsic turning minus one
third in its original quadratic turning units.
-/

namespace TestPurelib.Geometry.ScaledConnection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric (Field Connection Curvature Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original nonconstant rational density with its exact sparse coefficient tables. -/
private def density : RationalFunction 2 :=
  ⟨Sparse.ofTerms [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 1⟩],
    Sparse.ofTerms [⟨.cons 0 (.cons 0 .nil), 2⟩, ⟨.cons 0 (.cons 2 .nil), 1⟩]⟩

/-- The original varying nonconformal field retains the same density in its actual three coefficients. -/
private def metric : Field := ⟨density, density, RationalFunction.mul (RationalFunction.constant 3) density⟩

/-- The actual canonical coefficient certificate retains determinant parameter two. -/
private theorem coefficient_identity : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant 2)) := by decide +kernel

/-- The actual supplied factor keeps the original parameter, density, denominator and positivity witnesses. -/
private theorem factor : Field.DeterminantFactor metric 2 density :=
  Field.DeterminantFactor.ofIdentity (metric := metric) (parameter := 2) (density := density)
    (by decide) (fun _ admitted => admitted.1.1) (fun _ admitted => admitted.2.1) coefficient_identity

/-- The original exact chart point. -/
private def point : Point Rational := ⟨0, 0⟩

/-- All original coefficient denominators and metric principal minors are admitted at that point. -/
private theorem admitted : metric.Admitted point := by decide

/-- The actual original first and second metric partial bank. -/
private def partials := Field.Expressions.ofMetric metric

/-- The retained original rational Levi–Civita expressions. -/
private def expressions := Connection.Expressions.ofPartials partials

/-- The actual original metric, inverse and derivative caches at the admitted point. -/
private def data := Field.Differential.ofPoint partials point admitted

/-- The constructed pointwise connection consuming that same retained inverse. -/
private def connection := Connection.ofDifferential data

/-- The original pointwise connection with its actual retained rational partials. -/
private def differential := Connection.Differential.ofConnection expressions data rfl connection

/-- The same actual connection's retained pointwise curvature. -/
private def curvature := Curvature.ofDifferential differential

/-- The retained rational curvature expressions from that same original connection bank. -/
private def curvatureExpressions := Curvature.Expressions.ofConnection expressions

/-- The actual scaled forms retain the supplied density, parameter and same original curvature bank. -/
private def scaled := Connection.Scaled.ofCurvature curvatureExpressions factor.factorization

/-- Every actual two-coordinate index is one of the two displayed indices. -/
private theorem index_cases (index : Fin 2) : index = 0 ∨ index = 1 := by
  have values : index.val = 0 ∨ index.val = 1 := by omega0
  cases values with
  | inl zero => exact Or.inl (Fin.ext zero)
  | inr one => exact Or.inr (Fin.ext one)

/-- The original metric form reads its nonconformal coefficients at this point. -/
private theorem form_value : data.form = Gram.ofCoefficients (1 / 2) (1 / 2) (3 / 2) := by
  rewrite [data.form_eq]
  change Gram.ofCoefficients
    (metric.xx.eval (Point.environment point)) (metric.xy.eval (Point.environment point))
    (metric.yy.eval (Point.environment point)) = _
  have xx : metric.xx.eval (Point.environment point) = 1 / 2 := by decide
  have xy : metric.xy.eval (Point.environment point) = 1 / 2 := by decide
  have yy : metric.yy.eval (Point.environment point) = 3 / 2 := by decide
  rewrite [xx, xy, yy]
  rfl

/-- The original inverse cache reads the nonconformal adjugate quotient. -/
private theorem inverse_value : data.inverse = ⟨3, -1, -1, 1⟩ := by
  rewrite [data.inverse_eq, form_value]
  decide

/-- Both original first metric partials vanish at this point. -/
private theorem first_value (index : Fin 2) : data.first.get index = ⟨0, 0, 0, 0⟩ := by
  rewrite [data.first_original]
  cases index_cases index with
  | inl zero => rewrite [zero]; decide
  | inr one => rewrite [one]; decide

/-- The original first-coordinate second partial reads the retained nonconformal matrix. -/
private theorem second_dx : (data.second.get 0).get 0 = ⟨1, 1, 1, 3⟩ := by
  rewrite [data.second_original]
  decide

/-- The original second-coordinate second partial has the opposite nonconformal quarter reading. -/
private theorem second_dy : (data.second.get 1).get 1 = ⟨-1 / 2, -1 / 2, -1 / 2, -3 / 2⟩ := by
  rewrite [data.second_original]
  decide

/-- Both original mixed coordinate partials vanish at this point. -/
private theorem second_mixed : (data.second.get 0).get 1 = ⟨0, 0, 0, 0⟩ ∧
    (data.second.get 1).get 0 = ⟨0, 0, 0, 0⟩ := by
  constructor <;> rewrite [data.second_original] <;> decide

/-- The actual retained first-kind expression readings vanish at this point. -/
private theorem lowered_zero (index : Fin 2) :
    (expressions.lowered.get index).coefficientMatrix point = ⟨0, 0, 0, 0⟩ := by
  rewrite [expressions.lowered_eval point admitted data rfl index, Connection.firstKind,
    first_value 0, first_value 1]
  split <;> decide

/-- Both actual retained coordinate connection forms vanish at this original point. -/
private theorem forms_zero (direction : Fin 2) : differential.forms.get direction = ⟨0, 0, 0, 0⟩ := by
  have coefficients (index : Fin 2) : connection.coefficients.get index = ⟨0, 0, 0, 0⟩ := by
    rewrite [connection.coefficients_eq, Connection.raise, connection.lowered_eq 0, connection.lowered_eq 1,
      ← expressions.lowered_eval point admitted data rfl 0,
      ← expressions.lowered_eval point admitted data rfl 1, lowered_zero 0, lowered_zero 1, inverse_value]
    split <;> decide
  rewrite [differential.forms_eq, coefficients 0, coefficients 1, Connection.formMatrix]
  split <;> rfl

/-- The actual first-coordinate partial of the second raised coefficient cache. -/
private theorem derivative_dx_second : (differential.derivatives.get 0).get 1 =
    ⟨1 / 2, 3 / 2, 3 / 2, 3 / 2⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 0 1, inverse_value]
  change Matrix.add (Matrix.scalarScale (-1) (Connection.firstKindDerivative data 0 0))
    (Matrix.scalarScale 1 (Connection.firstKindDerivative data 0 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_dx, second_mixed.1]
  decide

/-- The actual second-coordinate partial of the second raised coefficient cache. -/
private theorem derivative_dy_second : (differential.derivatives.get 1).get 1 =
    ⟨1 / 4, 1 / 4, 1 / 4, -1 / 4⟩ := by
  rewrite [differential.derivative_original, expressions.coefficient_derivative_at_zero point admitted data rfl
    (lowered_zero 0) (lowered_zero 1) 1 1, inverse_value]
  change Matrix.add (Matrix.scalarScale (-1) (Connection.firstKindDerivative data 1 0))
    (Matrix.scalarScale 1 (Connection.firstKindDerivative data 1 1)) = _
  rewrite [Connection.firstKindDerivative, Connection.firstKindDerivative, second_mixed.2, second_dy]
  decide

/-- The actual scaled exterior derivative is five quarters, with the original supplied parameter two retained. -/
private theorem exterior_value : scaled.exteriorCoefficient.eval (Point.environment point) = 5 / 4 := by
  rewrite [scaled.exteriorCoefficient_eq, RationalFunction.eval_sub _ _ _
    (scaled.derivatives_defined point admitted (factor.density_defined point admitted) 0 1)
    (scaled.derivatives_defined point admitted (factor.density_defined point admitted) 1 0),
    scaled.derivatives_formula (differential := differential) (factor.density_defined point admitted) 0 1,
    scaled.derivatives_formula (differential := differential) (factor.density_defined point admitted) 1 0,
    forms_zero 0, forms_zero 1]
  dsimp only [Connection.Differential.formDerivative]
  rewrite [derivative_dx_second, derivative_dy_second, form_value]
  have densityValue : density.eval (Point.environment point) = 1 / 2 := by decide
  rewrite [densityValue]
  decide

/-- The actual nonconformal scaled connection has exact exterior coefficient five quarters. -/
example : scaled.exteriorCoefficient.eval (Point.environment point) = 5 / 4 := exterior_value

/-- The actual retained Gaussian density coefficient is minus five quarters by the derived scaled exterior law. -/
example : scaled.curvatureCoefficient.eval (Point.environment point) = -5 / 4 := by
  have identity := scaled.exterior_eval (factor.density_defined point admitted) curvature
  rewrite [exterior_value] at identity
  calc
    _ = -(-scaled.curvatureCoefficient.eval (Point.environment point)) := by ring1
    _ = -(5 / 4 : Rational) := congrArg Neg.neg identity.symm
    _ = -5 / 4 := by decide

/-- The actual parameter-two density and original metric Gram cache give one retained coordinate frame. -/
private def geodesicFrame := factor.frame data

/-- The same original density has value one half at the admitted point. -/
private theorem geodesic_density_value : density.eval (Point.environment point) = 1 / 2 := by decide

/-- The retained parameter-two frame reads the same metric first row and actual density. -/
private theorem geodesic_frame_value : geodesicFrame.map.matrix = ⟨1 / 2, 1 / 2, 0, 1 / 2⟩ := by
  apply (factor.frame_matrix data geodesicFrame).trans
  apply Matrix.ext
  · exact congrArg (fun form : Gram Rational => form.matrix.a) form_value
  · exact congrArg (fun form : Gram Rational => form.matrix.b) form_value
  · rfl
  · exact geodesic_density_value

/-- Every velocity contraction uses the same vanishing original connection forms at this point. -/
private theorem geodesic_along_zero (velocity : Point Rational) :
    connection.along velocity = ⟨0, 0, 0, 0⟩ := by
  dsimp only [Connection.along]
  rewrite [← differential.forms_eq 0, ← differential.forms_eq 1, forms_zero 0, forms_zero 1]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The original covariant derivative of the displayed nonzero field is its supplied coordinate variation. -/
private theorem geodesic_covariant_value :
    connection.covariantDerivative ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ = ⟨1, 0⟩ := by
  dsimp only [Connection.covariantDerivative]
  rewrite [geodesic_along_zero]
  decide

/-- The retained first metric bank and connection trace give zero variation of this same frame. -/
private theorem geodesic_frame_variation :
    Connection.Frame.variation connection geodesicFrame ⟨0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  dsimp only [Connection.Frame.variation, Field.Differential.firstVariation]
  rewrite [first_value 0, first_value 1, geodesic_along_zero, geodesic_frame_value]
  decide

/-- The original scaled connection contraction vanishes using its same retained first metric bank. -/
private theorem geodesic_connection_value : RationalForm.value scaled.forms point ⟨0, 1⟩ = 0 :=
  RationalForm.value_zero_of_coefficients _ _ _
    (scaled.forms_zero_of_first (differential := differential) first_value)

/-- The actual parameter-two intrinsic quotient reads minus one third on this original nonconformal metric. -/
private theorem geodesic_value :
    Connection.Geodesic.value factor.factorization connection ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ = -1 / 3 := by
  dsimp only [Connection.Geodesic.value]
  rewrite [geodesic_density_value, geodesic_covariant_value, form_value]
  decide

/-- The same parameter-two frame and original connection satisfy the intrinsic frame decomposition. -/
private theorem geodesic_decomposition :
    Connection.Geodesic.value factor.factorization connection ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ =
      Turn.Differential.eta (⟨1 / 2, 1 / 2⟩ : Pair Rational 2) ⟨1 / 2, 0⟩ +
        RationalForm.value scaled.forms point ⟨0, 1⟩ := by
  have actual := Connection.Geodesic.frame_decomposition factor.factorization differential scaled
    geodesicFrame rfl ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ (by decide)
  dsimp only at actual
  rewrite [geodesic_frame_variation, geodesic_frame_value] at actual
  exact actual

/-- Actual retained metric and frame caches identify the intrinsic quotient with parameter-two turning. -/
example : Connection.Geodesic.value factor.factorization connection ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ =
    Turn.Differential.eta (⟨1 / 2, 1 / 2⟩ : Pair Rational 2) ⟨1 / 2, 0⟩ := by
  have same := geodesic_decomposition
  rewrite [geodesic_connection_value] at same
  exact same.trans (by decide)

/-- The same actual parameter-two geodesic reading is minus one third. -/
example : Connection.Geodesic.value factor.factorization connection ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩ = -1 / 3 :=
  geodesic_value

/-- Parameter two and parameter one give distinct turning forms on these same retained frame coordinates. -/
example : Turn.Differential.eta (⟨1 / 2, 1 / 2⟩ : Pair Rational 2) ⟨1 / 2, 0⟩ = -1 / 3 ∧
    Turn.Differential.eta (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) ⟨1 / 2, 0⟩ = -1 / 2 := by
  constructor <;> decide

end TestPurelib.Geometry.ScaledConnection
