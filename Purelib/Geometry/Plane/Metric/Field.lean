module

public import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Varying rational metric fields at their original points

The original three rational-function owners define a symmetric plane metric.
An admitted point retains their actual denominator conditions and positivity.
Its differential materializes the form, inverse and coordinate derivatives
once. Later connection and curvature constructions consume those exact caches.
-/

public section

namespace Purelib.Geometry.Plane.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- A varying symmetric metric with its original rational coefficient expressions. -/
structure Field where
  /-- The original first diagonal coefficient. -/
  xx : RationalFunction 2
  /-- The original shared off-diagonal coefficient. -/
  xy : RationalFunction 2
  /-- The original second diagonal coefficient. -/
  yy : RationalFunction 2

constructive_injectivity Field

namespace Field

/-- Evaluate the original coefficient owners as a symmetric Gram form at the original point. -/
@[expose] def formAt (metric : Field) (point : Point Rational) : Gram Rational :=
  Gram.ofCoefficients (metric.xx.eval (environment point))
    (metric.xy.eval (environment point)) (metric.yy.eval (environment point))

/-- Construct the original symmetric coefficient field's rational determinant expression. -/
@[expose] def determinant (metric : Field) : RationalFunction 2 :=
  RationalFunction.sub (RationalFunction.mul metric.xx metric.yy) (RationalFunction.mul metric.xy metric.xy)

/-- Construct the rational inverse coefficient field using a retained determinant expression. -/
@[expose] def inverseOfDeterminant (metric : Field) (determinant : RationalFunction 2) : Field :=
  ⟨RationalFunction.div metric.yy determinant, RationalFunction.neg (RationalFunction.div metric.xy determinant),
    RationalFunction.div metric.xx determinant⟩

/-- Combine two original symmetric coefficient fields with their retained rational scalar factors. -/
@[expose] def linearCombination (first second : RationalFunction 2) (left right : Field) : Field :=
  ⟨RationalFunction.add (RationalFunction.mul first left.xx) (RationalFunction.mul second right.xx),
    RationalFunction.add (RationalFunction.mul first left.xy) (RationalFunction.mul second right.xy),
      RationalFunction.add (RationalFunction.mul first left.yy) (RationalFunction.mul second right.yy)⟩

/-- All original coefficient denominators are nonzero at the original point. -/
@[expose] def Defined (metric : Field) (point : Point Rational) : Prop :=
  metric.xx.Defined (environment point) ∧ metric.xy.Defined (environment point) ∧
    metric.yy.Defined (environment point)

/-- The point satisfies the original coefficient domains and positive principal minors. -/
@[expose] def Admitted (metric : Field) (point : Point Rational) : Prop :=
  metric.Defined point ∧ (metric.formAt point).Positive

/-- Decide all original coefficient denominator conditions at an exact point. -/
instance definedDecidable (metric : Field) (point : Point Rational) : Decidable (metric.Defined point) :=
  inferInstanceAs (Decidable (metric.xx.Defined (environment point) ∧
    metric.xy.Defined (environment point) ∧ metric.yy.Defined (environment point)))

/-- Decide original domain and principal-minor admission by exact retained rational arithmetic. -/
instance admittedDecidable (metric : Field) (point : Point Rational) : Decidable (metric.Admitted point) :=
  inferInstanceAs (Decidable (metric.Defined point ∧
    (0 < (metric.formAt point).matrix.a ∧ 0 < (metric.formAt point).determinant)))

/-- Read the three original coefficient owners as a symmetric coordinate matrix. -/
@[expose] def matrixExpressions (metric : Field) : Matrix (RationalFunction 2) :=
  ⟨metric.xx, metric.xy, metric.xy, metric.yy⟩

/-- Read the three original coefficient owners as a symmetric coordinate matrix. -/
@[expose] def coefficientMatrix (metric : Field) (point : Point Rational) : Matrix Rational :=
  let xx := metric.xx.eval (environment point)
  let xy := metric.xy.eval (environment point)
  let yy := metric.yy.eval (environment point)
  ⟨xx, xy, xy, yy⟩

/-- Reading the original rational metric matrix expressions returns its same symmetric coefficient cache. -/
theorem matrixExpressions_eval (metric : Field) (point : Point Rational) :
    Matrix.RationalFunctions.eval (environment point) metric.matrixExpressions = metric.coefficientMatrix point := rfl

/-- The original metric matrix expression domain is precisely its three retained coefficient domains. -/
theorem matrixExpressions_defined (metric : Field) (point : Point Rational) (defined : metric.Defined point) :
    Matrix.RationalFunctions.Defined metric.matrixExpressions (environment point) :=
  ⟨defined.1, defined.2.1, defined.2.1, defined.2.2⟩

/-- A coefficient combination is defined on the four original scalar and field domains. -/
theorem defined_linearCombination (first second : RationalFunction 2) (left right : Field) (point : Point Rational)
    (firstDefined : first.Defined (environment point)) (secondDefined : second.Defined (environment point))
    (leftDefined : left.Defined point) (rightDefined : right.Defined point) :
    (linearCombination first second left right).Defined point :=
  ⟨RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ firstDefined leftDefined.1)
    (RationalFunction.defined_mul _ _ _ secondDefined rightDefined.1),
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined leftDefined.2.1)
      (RationalFunction.defined_mul _ _ _ secondDefined rightDefined.2.1),
    RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined leftDefined.2.2)
      (RationalFunction.defined_mul _ _ _ secondDefined rightDefined.2.2)⟩

/-- A retained coefficient combination reads the same scalar combination of the original two matrices. -/
theorem coefficientMatrix_linearCombination (first second : RationalFunction 2) (left right : Field)
    (point : Point Rational) (firstDefined : first.Defined (environment point))
    (secondDefined : second.Defined (environment point)) (leftDefined : left.Defined point)
    (rightDefined : right.Defined point) :
    (linearCombination first second left right).coefficientMatrix point =
      Matrix.add (Matrix.scalarScale (first.eval (environment point)) (left.coefficientMatrix point))
        (Matrix.scalarScale (second.eval (environment point)) (right.coefficientMatrix point)) := by
  have scalar (left right : RationalFunction 2) (leftDefined : left.Defined (environment point))
      (rightDefined : right.Defined (environment point)) :
      (RationalFunction.add (RationalFunction.mul first left) (RationalFunction.mul second right)).eval
        (environment point) = first.eval (environment point) * left.eval (environment point) +
          second.eval (environment point) * right.eval (environment point) := by
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined leftDefined)
      (RationalFunction.defined_mul _ _ _ secondDefined rightDefined),
        RationalFunction.eval_mul, RationalFunction.eval_mul]
    rfl
  exact Matrix.ext (scalar left.xx right.xx leftDefined.1 rightDefined.1)
    (scalar left.xy right.xy leftDefined.2.1 rightDefined.2.1)
    (scalar left.xy right.xy leftDefined.2.1 rightDefined.2.1)
    (scalar left.yy right.yy leftDefined.2.2 rightDefined.2.2)

/-- Construct each coordinate partial of the original symmetric coefficient field once. -/
@[expose] def differentiate (metric : Field) (index : Fin 2) : Field :=
  let xx := metric.xx.derivative index
  let xy := metric.xy.derivative index
  let yy := metric.yy.derivative index
  ⟨xx, xy, yy⟩

/-- Coordinate differentiation preserves the original coefficient-denominator domain. -/
theorem defined_differentiate (metric : Field) (point : Point Rational) (defined : metric.Defined point)
    (index : Fin 2) : (metric.differentiate index).Defined point :=
  ⟨RationalFunction.defined_derivative index _ metric.xx defined.1,
    RationalFunction.defined_derivative index _ metric.xy defined.2.1,
      RationalFunction.defined_derivative index _ metric.yy defined.2.2⟩

/-- The actual coordinate derivative matrix of the original coefficient owners. -/
@[expose] def derivative (metric : Field) (point : Point Rational) (index : Fin 2) : Matrix Rational :=
  (metric.differentiate index).coefficientMatrix point

/-- The actual partial of the same symmetric rational expression matrix reads its original metric partial matrix. -/
theorem matrixExpressions_derivative (metric : Field) (point : Point Rational) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative direction) metric.matrixExpressions) =
        metric.derivative point direction := rfl

/-- Both off-diagonal entries of the same original metric partial matrix are identical. -/
theorem derivative_symmetric (metric : Field) (point : Point Rational) (direction : Fin 2) :
    (metric.derivative point direction).c = (metric.derivative point direction).b := rfl

/-- The actual rational determinant partial is the coordinate determinant rule on the original coefficient readings. -/
theorem determinant_derivative_eval (metric : Field) (point : Point Rational) (defined : metric.Defined point)
    (direction : Fin 2) :
    (metric.determinant.derivative direction).eval (environment point) =
      (metric.derivative point direction).a * (metric.formAt point).matrix.d +
        (metric.formAt point).matrix.a * (metric.derivative point direction).d -
        2 * (metric.formAt point).matrix.b * (metric.derivative point direction).b := by
  unfold Field.determinant
  rewrite [RationalFunction.derivative_eval_sub _ _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1),
    RationalFunction.derivative_eval_mul _ _ _ _ defined.1 defined.2.2,
    RationalFunction.derivative_eval_mul _ _ _ _ defined.2.1 defined.2.1]
  dsimp only [derivative, differentiate, coefficientMatrix, formAt, Gram.ofCoefficients, Gram.ofMatrix]
  ring1

/-- The actual coefficient derivative of a retained scalar combination obeys the original product rule. -/
theorem derivative_linearCombination (first second : RationalFunction 2) (left right : Field)
    (point : Point Rational) (direction : Fin 2) (firstDefined : first.Defined (environment point))
    (secondDefined : second.Defined (environment point)) (leftDefined : left.Defined point)
    (rightDefined : right.Defined point) :
    (linearCombination first second left right).derivative point direction =
      Matrix.add
        (Matrix.add (Matrix.scalarScale ((first.derivative direction).eval (environment point))
          (left.coefficientMatrix point))
          (Matrix.scalarScale (first.eval (environment point)) (left.derivative point direction)))
        (Matrix.add (Matrix.scalarScale ((second.derivative direction).eval (environment point))
          (right.coefficientMatrix point))
          (Matrix.scalarScale (second.eval (environment point)) (right.derivative point direction))) := by
  have scalar (left right : RationalFunction 2) (leftDefined : left.Defined (environment point))
      (rightDefined : right.Defined (environment point)) :
      ((RationalFunction.add (RationalFunction.mul first left)
        (RationalFunction.mul second right)).derivative direction).eval (environment point) =
      (first.derivative direction).eval (environment point) * left.eval (environment point) +
        first.eval (environment point) * (left.derivative direction).eval (environment point) +
      ((second.derivative direction).eval (environment point) * right.eval (environment point) +
        second.eval (environment point) * (right.derivative direction).eval (environment point)) := by
    rewrite [RationalFunction.derivative_eval_add _ _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined leftDefined)
      (RationalFunction.defined_mul _ _ _ secondDefined rightDefined),
      RationalFunction.derivative_eval_mul _ _ _ _ firstDefined leftDefined,
      RationalFunction.derivative_eval_mul _ _ _ _ secondDefined rightDefined]
    rfl
  exact Matrix.ext (scalar left.xx right.xx leftDefined.1 rightDefined.1)
    (scalar left.xy right.xy leftDefined.2.1 rightDefined.2.1)
    (scalar left.xy right.xy leftDefined.2.1 rightDefined.2.1)
    (scalar left.yy right.yy leftDefined.2.2 rightDefined.2.2)

/-- The actual second coordinate derivative matrix of the original coefficient owners. -/
@[expose] def secondDerivative (metric : Field) (point : Point Rational) (first second : Fin 2) :
    Matrix Rational :=
  ((metric.differentiate second).differentiate first).coefficientMatrix point

/-- The actual ordered second expression partial reads the same original metric second matrix. -/
theorem matrixExpressions_secondDerivative (metric : Field) (point : Point Rational) (outer inner : Fin 2) :
    Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) metric.matrixExpressions)) =
      metric.secondDerivative point outer inner := rfl

/-- Both off-diagonal entries of the same original ordered second metric partial are identical. -/
theorem secondDerivative_symmetric (metric : Field) (point : Point Rational) (outer inner : Fin 2) :
    (metric.secondDerivative point outer inner).c = (metric.secondDerivative point outer inner).b := rfl

/-- The actual two-coordinate partial matrices of the original rational coefficient owners commute. -/
theorem secondDerivative_commute (metric : Field) (point : Point Rational) (first second : Fin 2) :
    metric.secondDerivative point first second = metric.secondDerivative point second first :=
  Matrix.ext (RationalFunction.derivative_eval_commute first second (environment point) metric.xx)
    (RationalFunction.derivative_eval_commute first second (environment point) metric.xy)
    (RationalFunction.derivative_eval_commute first second (environment point) metric.xy)
    (RationalFunction.derivative_eval_commute first second (environment point) metric.yy)

set_option genInjectivity false in
/-- Retained first and second coefficient partials of the original symmetric field.

The second bank differentiates the actual first-bank entries. Its original
input identities and denominator-domain laws remain indexed by the same field.
-/
structure Expressions (metric : Field) where
  /-- The two first coordinate partials, each computed and retained once. -/
  first : Data.Vector Field 2
  /-- The first partials come from those same original coefficient owners. -/
  first_eq : ∀ index, first.get index = metric.differentiate index
  /-- The four second partials, each computed from the retained first-partial bank. -/
  second : Data.Vector (Data.Vector Field 2) 2
  /-- Every second partial consumes its actual retained first-partial input. -/
  second_eq : ∀ firstIndex secondIndex,
    (second.get firstIndex).get secondIndex = (first.get secondIndex).differentiate firstIndex

constructive_injectivity Expressions

namespace Expressions

/-- Every retained first coefficient partial is defined on the original metric's denominator domain. -/
theorem first_defined {metric : Field} (expressions : Expressions metric) (point : Point Rational)
    (defined : metric.Defined point) (index : Fin 2) : (expressions.first.get index).Defined point := by
  rewrite [expressions.first_eq]
  exact metric.defined_differentiate point defined index

/-- Every retained second coefficient partial is defined on the same original denominator domain. -/
theorem second_defined {metric : Field} (expressions : Expressions metric) (point : Point Rational)
    (defined : metric.Defined point) (first second : Fin 2) :
    ((expressions.second.get first).get second).Defined point := by
  rewrite [expressions.second_eq]
  exact (expressions.first.get second).defined_differentiate point
    (expressions.first_defined point defined second) first

/-- Construct both derivative banks while reusing the exact retained first coefficient partials. -/
@[expose] def ofMetric (metric : Field) : Expressions metric :=
  let first := vectorOfFn metric.differentiate
  let second := vectorOfFn (fun firstIndex =>
    vectorOfFn (fun secondIndex => (first.get secondIndex).differentiate firstIndex))
  ⟨first, fun index => vectorOfFn_apply _ index,
    second, fun firstIndex secondIndex => by
      change (vectorOfFn (fun firstIndex =>
        vectorOfFn (fun secondIndex => (first.get secondIndex).differentiate firstIndex)) firstIndex).get
          secondIndex = _
      rewrite [vectorOfFn_apply (fun firstIndex =>
        vectorOfFn (fun secondIndex => (first.get secondIndex).differentiate firstIndex))]
      exact vectorOfFn_apply _ secondIndex⟩

end Expressions

set_option genInjectivity false in
/-- The specification equalities retained by `Differential`. -/
structure DifferentialLaws (metric : Field) (point : Point Rational) (expressions : Expressions metric)
    (form : Gram Rational) (inverse : Matrix Rational) (first : Data.Vector (Matrix Rational) 2)
    (second : Data.Vector (Data.Vector (Matrix Rational) 2) 2) : Prop where
  /-- The metric cache is the evaluation of those same original coefficients. -/
  form_eq : form = metric.formAt point
  /-- The inverse cache is the original form's specified adjugate quotient. -/
  inverse_eq : inverse = Gram.inverse form
  /-- Every first derivative reads the original coefficient partial at that coordinate. -/
  first_eq : ∀ index, first.get index = (expressions.first.get index).coefficientMatrix point
  /-- Every second derivative reads the original two-coordinate derivative chain. -/
  second_eq : ∀ firstIndex secondIndex,
    (second.get firstIndex).get secondIndex =
      ((expressions.second.get firstIndex).get secondIndex).coefficientMatrix point

set_option genInjectivity false in
/-- The exact first and second differential caches at an admitted original metric point.

The original metric, point and admission evidence index all retained readings.
Each derivative reading consumes the retained symbolic coefficient banks, and
the inverse consumes the same retained Gram form and determinant.
-/
structure Differential (metric : Field) (point : Point Rational) (admitted : metric.Admitted point) where
  /-- The actual retained coefficient partial banks of the original metric. -/
  expressions : Expressions metric
  /-- The retained evaluation of the original metric. -/
  form : Gram Rational
  /-- The retained adjugate divided by that cache's determinant. -/
  inverse : Matrix Rational
  /-- The two actual first coordinate derivative matrices, stored once. -/
  first : Data.Vector (Matrix Rational) 2
  /-- All four second coordinate derivative matrices, stored once in original index order. -/
  second : Data.Vector (Data.Vector (Matrix Rational) 2) 2
  /-- The retained specification equalities for the metric differential caches. -/
  laws : DifferentialLaws metric point expressions form inverse first second

constructive_injectivity Differential

namespace Differential

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}

/-- The metric cache is the evaluation of those same original coefficients. -/
theorem form_eq (data : Differential metric point admitted) : data.form = metric.formAt point :=
  data.laws.form_eq

/-- The inverse cache is the original form's specified adjugate quotient. -/
theorem inverse_eq (data : Differential metric point admitted) : data.inverse = Gram.inverse data.form :=
  data.laws.inverse_eq

/-- Every first derivative reads the original coefficient partial at that coordinate. -/
theorem first_eq (data : Differential metric point admitted) (index : Fin 2) :
    data.first.get index = (data.expressions.first.get index).coefficientMatrix point :=
  data.laws.first_eq index

/-- Every second derivative reads the original two-coordinate derivative chain. -/
theorem second_eq (data : Differential metric point admitted) (firstIndex secondIndex : Fin 2) :
    (data.second.get firstIndex).get secondIndex =
      ((data.expressions.second.get firstIndex).get secondIndex).coefficientMatrix point :=
  data.laws.second_eq firstIndex secondIndex

/-- Evaluate the retained coefficient banks and cache the original metric and inverse at an admitted point. -/
@[expose] def ofPoint (expressions : Expressions metric) (point : Point Rational)
    (admitted : metric.Admitted point) : Differential metric point admitted :=
  let form := metric.formAt point
  let inverse := Gram.inverse form
  let first := vectorOfFn (fun index => (expressions.first.get index).coefficientMatrix point)
  let second := vectorOfFn (fun firstIndex => vectorOfFn (fun secondIndex =>
    ((expressions.second.get firstIndex).get secondIndex).coefficientMatrix point))
  ⟨expressions, form, inverse, first, second,
    ⟨rfl, rfl, fun index => vectorOfFn_apply _ index, fun firstIndex secondIndex => by
      change (vectorOfFn (fun firstIndex => vectorOfFn (fun secondIndex =>
        ((expressions.second.get firstIndex).get secondIndex).coefficientMatrix point)) firstIndex).get secondIndex = _
      rewrite [vectorOfFn_apply (fun firstIndex => vectorOfFn (fun secondIndex =>
        ((expressions.second.get firstIndex).get secondIndex).coefficientMatrix point))]
      exact vectorOfFn_apply _ secondIndex⟩⟩

/-- The retained first derivative cache reads the original metric's actual coordinate partial. -/
theorem first_original (data : Differential metric point admitted) (index : Fin 2) :
    data.first.get index = metric.derivative point index :=
  (data.first_eq index).trans (congrArg (fun field => field.coefficientMatrix point)
    (data.expressions.first_eq index))

/-- The retained second derivative cache reads the original metric's actual two-coordinate partial. -/
theorem second_original (data : Differential metric point admitted) (first second : Fin 2) :
    (data.second.get first).get second = metric.secondDerivative point first second := by
  calc
    _ = ((data.expressions.second.get first).get second).coefficientMatrix point := data.second_eq first second
    _ = ((data.expressions.first.get second).differentiate first).coefficientMatrix point :=
      congrArg (fun field => field.coefficientMatrix point) (data.expressions.second_eq first second)
    _ = _ := congrArg (fun field => (field.differentiate first).coefficientMatrix point)
      (data.expressions.first_eq second)

/-- Contract the same retained original first derivative matrices with a supplied coordinate variation. -/
@[expose] def firstVariation (data : Differential metric point admitted) (coordinate : Point Rational) :
    Matrix Rational :=
  Matrix.add (Matrix.scalarScale coordinate.x (data.first.get 0))
    (Matrix.scalarScale coordinate.y (data.first.get 1))

/-- Contract the same retained ordered Hessian and first bank with supplied coordinate variations.

Both coordinate first variations multiply the four original ordered second
cache entries. The supplied coordinate mixed variation multiplies the same
original first cache. The original metric and admitted point remain indices.
-/
@[expose] def secondVariation (data : Differential metric point admitted)
    (outer inner mixed : Point Rational) : Matrix Rational :=
  Matrix.add
    (Matrix.add (Matrix.scalarScale (outer.x * inner.x) ((data.second.get 0).get 0))
      (Matrix.scalarScale (outer.y * inner.x) ((data.second.get 1).get 0)))
    (Matrix.add
      (Matrix.add (Matrix.scalarScale (outer.x * inner.y) ((data.second.get 0).get 1))
        (Matrix.scalarScale (outer.y * inner.y) ((data.second.get 1).get 1)))
      (data.firstVariation mixed))

/-- The original retained second derivative bank has the same mixed-partial commutation law. -/
theorem second_commute (data : Differential metric point admitted) (first second : Fin 2) :
    (data.second.get first).get second = (data.second.get second).get first :=
  (data.second_original first second).trans
    ((metric.secondDerivative_commute point first second).trans (data.second_original second first).symm)

/-- Read the original determinant variation from the retained metric and first-partial caches. -/
@[expose] def determinantDerivative (data : Differential metric point admitted) (direction : Fin 2) : Rational :=
  let derivative := data.first.get direction
  derivative.a * data.form.matrix.d + data.form.matrix.a * derivative.d -
    2 * data.form.matrix.b * derivative.b

/-- The actual original determinant partial reads the same retained metric and first-partial caches. -/
theorem determinant_derivative (data : Differential metric point admitted) (direction : Fin 2) :
    (metric.determinant.derivative direction).eval (environment point) = data.determinantDerivative direction := by
  dsimp only [determinantDerivative]
  rewrite [data.first_original direction, data.form_eq]
  exact metric.determinant_derivative_eval point admitted.1 direction

/-- Compute the inverse variation from the same original Gram and first coefficient partial caches. -/
@[expose] def inverseDerivative (data : Differential metric point admitted) (direction : Fin 2) : Matrix Rational :=
  let determinant := data.form.determinant
  let square := determinant * determinant
  let determinantDerivative := data.determinantDerivative direction
  let derivative := data.first.get direction
  let xy := -((derivative.b * determinant - data.form.matrix.b * determinantDerivative) / square)
  ⟨(derivative.d * determinant - data.form.matrix.d * determinantDerivative) / square, xy, xy,
    (derivative.a * determinant - data.form.matrix.a * determinantDerivative) / square⟩

/-- The retained form has the original positive principal-minor evidence. -/
theorem positive (data : Differential metric point admitted) : data.form.Positive := by
  rewrite [data.form_eq]
  exact admitted.2

/-- The retained determinant is nonzero on the admitted positive metric domain. -/
theorem determinant_ne_zero (data : Differential metric point admitted) : data.form.determinant ≠ 0 :=
  data.positive.2.ne'

/-- The retained inverse multiplies the retained original metric to the identity. -/
theorem inverse_mul (data : Differential metric point admitted) :
    Matrix.mul data.inverse data.form.matrix = Matrix.identity := by
  rewrite [data.inverse_eq]
  exact Gram.inverse_mul data.form data.determinant_ne_zero

/-- The retained adjugate quotient has the original metric's off-diagonal symmetry. -/
theorem inverse_symmetric (data : Differential metric point admitted) : data.inverse.c = data.inverse.b := by
  rewrite [data.inverse_eq, Gram.inverse, data.form.symmetric]
  rfl

/-- The retained metric also multiplies its retained inverse to the identity. -/
theorem mul_inverse (data : Differential metric point admitted) :
    Matrix.mul data.form.matrix data.inverse = Matrix.identity := by
  have first := congrArg Matrix.a data.inverse_mul
  have upper := congrArg Matrix.b data.inverse_mul
  have lower := congrArg Matrix.c data.inverse_mul
  have last := congrArg Matrix.d data.inverse_mul
  dsimp only [Matrix.mul, Matrix.identity] at first upper lower last
  simp only [data.form.symmetric, data.inverse_symmetric, -eq_self, -iff_self] at first upper lower last
  apply Matrix.ext
  · change data.form.matrix.a * data.inverse.a + data.form.matrix.b * data.inverse.c = 1
    rewrite [data.inverse_symmetric]
    exact (show _ = data.inverse.a * data.form.matrix.a +
      data.inverse.b * data.form.matrix.b by ring1).trans first
  · change data.form.matrix.a * data.inverse.b + data.form.matrix.b * data.inverse.d = 0
    exact (show _ = data.inverse.b * data.form.matrix.a +
      data.inverse.d * data.form.matrix.b by ring1).trans lower
  · change data.form.matrix.c * data.inverse.a + data.form.matrix.d * data.inverse.c = 0
    rewrite [data.form.symmetric, data.inverse_symmetric]
    exact (show _ = data.inverse.a * data.form.matrix.b +
      data.inverse.b * data.form.matrix.d by ring1).trans upper
  · change data.form.matrix.c * data.inverse.b + data.form.matrix.d * data.inverse.d = 1
    rewrite [data.form.symmetric]
    exact (show _ = data.inverse.b * data.form.matrix.b +
      data.inverse.d * data.form.matrix.d by ring1).trans last

/-- Every retained first derivative matrix has the original off-diagonal symmetry. -/
theorem first_symmetric (data : Differential metric point admitted) (index : Fin 2) :
    (data.first.get index).c = (data.first.get index).b := by
  rewrite [data.first_original]
  rfl

/-- Every retained second derivative matrix preserves the original metric's off-diagonal symmetry. -/
theorem second_symmetric (data : Differential metric point admitted) (first second : Fin 2) :
    ((data.second.get first).get second).c = ((data.second.get first).get second).b := by
  rewrite [data.second_original]
  rfl

private theorem quotientsSquared (a b c d u v x y denominator : Rational) (nonzero : denominator ≠ 0) :
    ((a * (u / (denominator * denominator)) + b * (v / (denominator * denominator))) +
      (c * (x / denominator) + d * (y / denominator))) * (denominator * denominator) =
        a * u + b * v + (c * x + d * y) * denominator := by
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  calc
    _ = a * ((u / (denominator * denominator)) * (denominator * denominator)) +
        b * ((v / (denominator * denominator)) * (denominator * denominator)) +
        (c * ((x / denominator) * denominator) + d * ((y / denominator) * denominator)) * denominator := by
      ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl

/-- The actual inverse variation cancels the variation of the original metric times its same retained inverse. -/
theorem mul_inverse_derivative (data : Differential metric point admitted) (direction : Fin 2) :
    Matrix.add (Matrix.mul data.form.matrix (data.inverseDerivative direction))
      (Matrix.mul (data.first.get direction) data.inverse) = ⟨0, 0, 0, 0⟩ := by
  have nonzero := data.determinant_ne_zero
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have determinant := data.form.determinant_coordinate
  rewrite [data.inverse_eq]
  dsimp only [inverseDerivative, determinantDerivative, Gram.inverse, Matrix.mul, Matrix.add]
  rewrite [data.form.symmetric, data.first_symmetric direction]
  apply Matrix.ext
  all_goals
    rewrite [← Fraction.Compatibility.negativeDiv]
    apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
    rewrite [quotientsSquared _ _ _ _ _ _ _ _ _ nonzero, determinant]
    ring1

end Differential

end Field

end Purelib.Geometry.Plane.Metric
