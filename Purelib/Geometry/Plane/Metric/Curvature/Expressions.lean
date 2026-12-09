module

public import Purelib.Geometry.Plane.Metric.Curvature
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original rational curvature expressions

The retained rational connection coefficient and derivative banks supply the
coordinate connection forms and their exterior derivative. Matrix products
consume those same form caches. The Gaussian expression pairs the retained
curvature matrix with the original metric and divides by its actual determinant.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- The specification equalities retained by `Expressions`. -/
structure ExpressionsLaws {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials)
    (formsCache : Thunk (Data.Vector (Matrix (RationalFunction 2)) 2))
    (derivativesCache : Thunk (Data.Vector (Data.Vector (Matrix (RationalFunction 2)) 2) 2))
    (matrixCache : Thunk (Matrix (RationalFunction 2)))
    (gaussianCache : Thunk (RationalFunction 2)) : Prop where
  /-- The forms consume the actual retained connection coefficients. -/
  formsCache_eq : ∀ direction, formsCache.get.get direction = Connection.formMatrix
    (connection.coefficients.get 0).matrixExpressions (connection.coefficients.get 1).matrixExpressions direction
  /-- Each derivative consumes the actual original connection derivative bank. -/
  derivativesCache_eq : ∀ direction formIndex,
    (derivativesCache.get.get direction).get formIndex = Connection.formMatrix
      ((connection.derivatives.get direction).get 0).matrixExpressions
      ((connection.derivatives.get direction).get 1).matrixExpressions formIndex
  /-- Curvature consumes those same derivative and connection form caches. -/
  matrixCache_eq : matrixCache.get = Matrix.add
    (Matrix.sub ((derivativesCache.get.get 0).get 1) ((derivativesCache.get.get 1).get 0))
    (Matrix.sub (Matrix.mul (formsCache.get.get 0) (formsCache.get.get 1))
      (Matrix.mul (formsCache.get.get 1) (formsCache.get.get 0)))
  /-- Its sectional quotient uses the original metric, curvature cache and retained determinant expression. -/
  gaussianCache_eq : gaussianCache.get = RationalFunction.div
    (RationalFunction.add (RationalFunction.mul metric.xx matrixCache.get.b)
      (RationalFunction.mul metric.xy matrixCache.get.d))
    connection.determinant

set_option genInjectivity false in
/-- The original rational curvature and Gaussian expressions, indexed by the actual connection expression bank.

Every stored form uses its original ordered connection coefficients. Both
coordinate derivative forms consume the retained connection derivative bank,
and Gaussian curvature consumes the same retained curvature matrix.
-/
structure Expressions {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) where
  /-- The two retained original rational connection forms, computed on demand. -/
  formsCache : Thunk (Data.Vector (Matrix (RationalFunction 2)) 2)
  /-- The retained coordinate derivatives of both original forms, computed on demand. -/
  derivativesCache : Thunk (Data.Vector (Data.Vector (Matrix (RationalFunction 2)) 2) 2)
  /-- The retained original rational mixed-coordinate curvature matrix. -/
  matrixCache : Thunk (Matrix (RationalFunction 2))
  /-- The retained original rational Gaussian curvature expression. -/
  gaussianCache : Thunk (RationalFunction 2)
  /-- The retained specification equalities for the curvature expression caches. -/
  laws : ExpressionsLaws connection formsCache derivativesCache matrixCache gaussianCache

constructive_injectivity Expressions

namespace Expressions

variable {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials}

/-- The forms consume the actual retained connection coefficients. -/
theorem formsCache_eq (expressions : Expressions connection) (direction : Fin 2) :
    expressions.formsCache.get.get direction = Connection.formMatrix
      (connection.coefficients.get 0).matrixExpressions (connection.coefficients.get 1).matrixExpressions direction :=
  expressions.laws.formsCache_eq direction

/-- Each derivative consumes the actual original connection derivative bank. -/
theorem derivativesCache_eq (expressions : Expressions connection) (direction formIndex : Fin 2) :
    (expressions.derivativesCache.get.get direction).get formIndex = Connection.formMatrix
      ((connection.derivatives.get direction).get 0).matrixExpressions
      ((connection.derivatives.get direction).get 1).matrixExpressions formIndex :=
  expressions.laws.derivativesCache_eq direction formIndex

/-- Curvature consumes those same derivative and connection form caches. -/
theorem matrixCache_eq (expressions : Expressions connection) :
    expressions.matrixCache.get = Matrix.add
      (Matrix.sub ((expressions.derivativesCache.get.get 0).get 1) ((expressions.derivativesCache.get.get 1).get 0))
      (Matrix.sub (Matrix.mul (expressions.formsCache.get.get 0) (expressions.formsCache.get.get 1))
        (Matrix.mul (expressions.formsCache.get.get 1) (expressions.formsCache.get.get 0))) :=
  expressions.laws.matrixCache_eq

/-- Its sectional quotient uses the original metric, curvature cache and retained determinant expression. -/
theorem gaussianCache_eq (expressions : Expressions connection) :
    expressions.gaussianCache.get = RationalFunction.div
      (RationalFunction.add (RationalFunction.mul metric.xx expressions.matrixCache.get.b)
        (RationalFunction.mul metric.xy expressions.matrixCache.get.d))
      connection.determinant :=
  expressions.laws.gaussianCache_eq

/-- The original rational connection forms, computed on first demand and then retained. -/
@[expose] def forms (expressions : Expressions connection) : Data.Vector (Matrix (RationalFunction 2)) 2 :=
  expressions.formsCache.get

/-- Both form matrices consume the original retained connection coefficients. -/
theorem forms_eq (expressions : Expressions connection) (direction : Fin 2) :
    expressions.forms.get direction = Connection.formMatrix
      (connection.coefficients.get 0).matrixExpressions (connection.coefficients.get 1).matrixExpressions direction :=
  expressions.formsCache_eq direction

/-- The coordinate derivatives of the original forms, computed on first demand and then retained. -/
@[expose] def derivatives (expressions : Expressions connection) :
    Data.Vector (Data.Vector (Matrix (RationalFunction 2)) 2) 2 :=
  expressions.derivativesCache.get

/-- Each form derivative consumes the actual original connection derivative bank. -/
theorem derivatives_eq (expressions : Expressions connection) (direction formIndex : Fin 2) :
    (expressions.derivatives.get direction).get formIndex = Connection.formMatrix
      ((connection.derivatives.get direction).get 0).matrixExpressions
      ((connection.derivatives.get direction).get 1).matrixExpressions formIndex :=
  expressions.derivativesCache_eq direction formIndex

/-- The original curvature matrix, computed on first demand and then retained. -/
@[expose] def matrix (expressions : Expressions connection) : Matrix (RationalFunction 2) :=
  expressions.matrixCache.get

/-- The original Gaussian expression, computed on first demand and then retained. -/
@[expose] def gaussian (expressions : Expressions connection) : RationalFunction 2 :=
  expressions.gaussianCache.get

/-- The curvature matrix uses the retained form and derivative caches. -/
theorem matrix_eq (expressions : Expressions connection) : expressions.matrix = Matrix.add
    (Matrix.sub ((expressions.derivatives.get 0).get 1) ((expressions.derivatives.get 1).get 0))
    (Matrix.sub (Matrix.mul (expressions.forms.get 0) (expressions.forms.get 1))
      (Matrix.mul (expressions.forms.get 1) (expressions.forms.get 0))) :=
  expressions.matrixCache_eq

/-- The Gaussian expression uses the retained curvature matrix and determinant. -/
theorem gaussian_eq (expressions : Expressions connection) : expressions.gaussian = RationalFunction.div
    (RationalFunction.add (RationalFunction.mul metric.xx expressions.matrix.b)
      (RationalFunction.mul metric.xy expressions.matrix.d)) connection.determinant :=
  expressions.gaussianCache_eq

/-- Retain rational curvature computations over the original connection and derivative expression banks. -/
@[expose] def ofConnection (connection : Connection.Expressions metric partials) : Expressions connection :=
  let forms := Thunk.mk fun _ =>
    let first := (connection.coefficients.get 0).matrixExpressions
    let second := (connection.coefficients.get 1).matrixExpressions
    vectorOfFn (Connection.formMatrix first second)
  let row := fun direction =>
    let first := ((connection.derivatives.get direction).get 0).matrixExpressions
    let second := ((connection.derivatives.get direction).get 1).matrixExpressions
    vectorOfFn (Connection.formMatrix first second)
  let derivatives := Thunk.mk fun _ => vectorOfFn row
  let matrix := Thunk.mk fun _ =>
    Matrix.add (Matrix.sub ((derivatives.get.get 0).get 1) ((derivatives.get.get 1).get 0))
      (Matrix.sub (Matrix.mul (forms.get.get 0) (forms.get.get 1)) (Matrix.mul (forms.get.get 1) (forms.get.get 0)))
  let gaussian := Thunk.mk fun _ => RationalFunction.div
    (RationalFunction.add (RationalFunction.mul metric.xx matrix.get.b)
      (RationalFunction.mul metric.xy matrix.get.d)) connection.determinant
  ⟨forms, derivatives, matrix, gaussian,
    ⟨fun direction => vectorOfFn_apply _ direction, fun direction formIndex => by
      change ((vectorOfFn row).get direction).get formIndex = _
      rewrite [vectorOfFn_apply row]
      exact vectorOfFn_apply _ formIndex,
    rfl, rfl⟩⟩

private theorem form_defined (first second : Field) (point : Point Rational)
    (firstDefined : first.Defined point) (secondDefined : second.Defined point) (direction : Fin 2) :
    Matrix.RationalFunctions.Defined (Connection.formMatrix first.matrixExpressions second.matrixExpressions direction)
      (Point.environment point) := by
  dsimp only [Connection.formMatrix]
  split
  · exact ⟨firstDefined.1, firstDefined.2.1, secondDefined.1, secondDefined.2.1⟩
  · exact ⟨firstDefined.2.1, firstDefined.2.2, secondDefined.2.1, secondDefined.2.2⟩

/-- Both rational form caches are defined at the original admitted metric point. -/
theorem forms_defined (expressions : Expressions connection) (point : Point Rational)
    (admitted : metric.Admitted point) (direction : Fin 2) :
    Matrix.RationalFunctions.Defined (expressions.forms.get direction) (Point.environment point) := by
  rewrite [expressions.forms_eq]
  exact form_defined _ _ point (connection.coefficients_defined point admitted 0)
    (connection.coefficients_defined point admitted 1) direction

/-- Every actual rational form derivative cache is defined at the same admitted point. -/
theorem derivatives_defined (expressions : Expressions connection) (point : Point Rational)
    (admitted : metric.Admitted point) (direction formIndex : Fin 2) :
    Matrix.RationalFunctions.Defined ((expressions.derivatives.get direction).get formIndex)
      (Point.environment point) := by
  rewrite [expressions.derivatives_eq]
  exact form_defined _ _ point (connection.derivatives_defined point admitted direction 0)
    (connection.derivatives_defined point admitted direction 1) formIndex

/-- The rational curvature matrix is defined throughout the original admitted metric domain. -/
theorem matrix_defined (expressions : Expressions connection) (point : Point Rational)
    (admitted : metric.Admitted point) :
    Matrix.RationalFunctions.Defined expressions.matrix (Point.environment point) := by
  rewrite [expressions.matrix_eq]
  exact Matrix.RationalFunctions.defined_add _ _ _
    (Matrix.RationalFunctions.defined_sub _ _ _ (expressions.derivatives_defined point admitted 0 1)
      (expressions.derivatives_defined point admitted 1 0))
    (Matrix.RationalFunctions.defined_sub _ _ _
      (Matrix.RationalFunctions.defined_mul _ _ _ (expressions.forms_defined point admitted 0)
        (expressions.forms_defined point admitted 1))
      (Matrix.RationalFunctions.defined_mul _ _ _ (expressions.forms_defined point admitted 1)
        (expressions.forms_defined point admitted 0)))

/-- The actual rational Gaussian expression is defined at the original admitted metric point. -/
theorem gaussian_defined (expressions : Expressions connection) (point : Point Rational)
    (admitted : metric.Admitted point) : expressions.gaussian.Defined (Point.environment point) := by
  have curvature := expressions.matrix_defined point admitted
  rewrite [expressions.gaussian_eq]
  exact RationalFunction.defined_div _ _ _
    (RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ admitted.1.1 curvature.2.1)
      (RationalFunction.defined_mul _ _ _ admitted.1.2.1 curvature.2.2.2))
    (connection.determinant_ne_zero point admitted)

variable {curvature : Expressions connection}
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {pointConnection : Connection data}
variable {differential : Connection.Differential connection data retained pointConnection}

/-- The original rational form reads the same retained pointwise Levi–Civita form. -/
theorem forms_eval (expressions : Expressions connection)
    (differential : Connection.Differential connection data retained pointConnection) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.forms.get direction) =
      differential.forms.get direction := by
  rewrite [expressions.forms_eq]
  unfold Matrix.RationalFunctions.eval
  rewrite [Connection.map_formMatrix]
  change Connection.formMatrix ((connection.coefficients.get 0).coefficientMatrix point)
    ((connection.coefficients.get 1).coefficientMatrix point) direction = _
  rewrite [connection.coefficients_eval point admitted data retained pointConnection 0,
    connection.coefficients_eval point admitted data retained pointConnection 1]
  exact (differential.forms_eq direction).symm

/-- The original rational derivative form reads the same retained actual pointwise derivative. -/
theorem derivatives_eval (expressions : Expressions connection)
    (differential : Connection.Differential connection data retained pointConnection) (direction formIndex : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) ((expressions.derivatives.get direction).get formIndex) =
      differential.formDerivative direction formIndex := by
  rewrite [expressions.derivatives_eq]
  unfold Matrix.RationalFunctions.eval
  rewrite [Connection.map_formMatrix]
  change Connection.formMatrix (((connection.derivatives.get direction).get 0).coefficientMatrix point)
    (((connection.derivatives.get direction).get 1).coefficientMatrix point) formIndex = _
  rewrite [← differential.derivatives_eq direction 0, ← differential.derivatives_eq direction 1]
  rfl

/-- The actual first-column form coefficient's coordinate partial reads the same retained connection derivative. -/
theorem form_derivative_c_eval (direction formIndex : Fin 2) :
    ((curvature.forms.get formIndex).c.derivative direction).eval (Point.environment point) =
      (differential.formDerivative direction formIndex).c := by
  have value := congrArg Matrix.c (curvature.derivatives_eval differential direction formIndex)
  dsimp only [Matrix.RationalFunctions.eval, Matrix.map] at value
  rewrite [curvature.derivatives_eq, connection.derivatives_eq direction 0,
    connection.derivatives_eq direction 1] at value
  rewrite [curvature.forms_eq]
  dsimp only [Connection.formMatrix] at value ⊢
  by_cases first : formIndex.val = 0
  · simp only [ite_eq_left first, Field.matrixExpressions, Field.differentiate] at value ⊢
    exact value
  · simp only [ite_eq_right first, Field.matrixExpressions, Field.differentiate] at value ⊢
    exact value

/-- The constructed rational curvature matrix reads the actual curvature of the same original connection. -/
theorem matrix_eval (expressions : Expressions connection)
    (curvature : Curvature differential) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.matrix = curvature.matrix := by
  have dx := expressions.derivatives_defined point admitted 0 1
  have dy := expressions.derivatives_defined point admitted 1 0
  have first := expressions.forms_defined point admitted 0
  have second := expressions.forms_defined point admitted 1
  rewrite [expressions.matrix_eq, Matrix.RationalFunctions.eval_add _ _ _
    (Matrix.RationalFunctions.defined_sub _ _ _ dx dy)
    (Matrix.RationalFunctions.defined_sub _ _ _
      (Matrix.RationalFunctions.defined_mul _ _ _ first second)
      (Matrix.RationalFunctions.defined_mul _ _ _ second first)),
    Matrix.RationalFunctions.eval_sub _ _ _ dx dy,
    Matrix.RationalFunctions.eval_sub _ _ _ (Matrix.RationalFunctions.defined_mul _ _ _ first second)
      (Matrix.RationalFunctions.defined_mul _ _ _ second first),
    Matrix.RationalFunctions.eval_mul _ _ _ first second,
    Matrix.RationalFunctions.eval_mul _ _ _ second first,
    expressions.derivatives_eval differential 0 1, expressions.derivatives_eval differential 1 0,
    expressions.forms_eval differential 0, expressions.forms_eval differential 1]
  exact curvature.matrix_eq.symm

/-- The actual rational Gaussian expression reads the same cached sectional curvature at every admitted point. -/
theorem gaussian_eval (expressions : Expressions connection) (curvature : Curvature differential) :
    expressions.gaussian.eval (Point.environment point) = curvature.gaussian := by
  have domain := expressions.matrix_defined point admitted
  have value := expressions.matrix_eval curvature
  have b := congrArg Matrix.b value
  have d := congrArg Matrix.d value
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq.symm
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq.symm
  dsimp only [Matrix.RationalFunctions.eval, Matrix.map] at b d
  dsimp only [Field.formAt, Gram.ofCoefficients, Gram.ofMatrix] at xx xy
  rewrite [expressions.gaussian_eq, RationalFunction.eval_div _ _ _
    (connection.determinant_defined point admitted.1) (connection.determinant_ne_zero point admitted),
    RationalFunction.eval_add _ _ _ (RationalFunction.defined_mul _ _ _ admitted.1.1 domain.2.1)
      (RationalFunction.defined_mul _ _ _ admitted.1.2.1 domain.2.2.2),
    RationalFunction.eval_mul, RationalFunction.eval_mul, b, d,
    connection.determinant_eval point admitted.1, ← data.form_eq, xx, xy]
  exact curvature.gaussian_eq.symm

end Expressions

end Purelib.Geometry.Plane.Metric.Curvature
