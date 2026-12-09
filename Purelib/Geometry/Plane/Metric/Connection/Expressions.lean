module

public import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original rational Levi–Civita expressions and their coordinate derivatives

The original metric coefficient partials supply the first-kind expression
bank. The inverse expressions raise that same retained bank, and coordinate
differentiation consumes the resulting retained coefficient expressions.
Their actual denominator domains remain those of the original admitted metric.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

namespace Expressions

/-- Construct the complete first-kind expression matrices from the actual retained metric partial bank. -/
@[expose] def firstKind {metric : Field} (partials : Field.Expressions metric) (index : Fin 2) : Field :=
  let dx := partials.first.get 0
  let dy := partials.first.get 1
  let two := RationalFunction.constant 2
  if index.val = 0 then
    ⟨RationalFunction.div dx.xx two, RationalFunction.div dy.xx two,
      RationalFunction.div (RationalFunction.sub (RationalFunction.mul two dy.xy) dx.yy) two⟩
  else
    ⟨RationalFunction.div (RationalFunction.sub (RationalFunction.mul two dx.xy) dy.xx) two,
      RationalFunction.div dx.yy two, RationalFunction.div dy.yy two⟩

/-- Raise one original first-kind index with the retained rational inverse coefficients. -/
@[expose] def raise (inverse : Field) (lowered : Data.Vector Field 2) (index : Fin 2) : Field :=
  let first := lowered.get 0
  let second := lowered.get 1
  if index.val = 0 then Field.linearCombination inverse.xx inverse.xy first second
  else Field.linearCombination inverse.xy inverse.yy first second

end Expressions

set_option genInjectivity false in
/-- The specification equalities retained by `Expressions`. -/
structure ExpressionsLaws (metric : Field) (partials : Field.Expressions metric)
    (determinant : RationalFunction 2) (inverse : Field) (lowered : Data.Vector Field 2)
    (coefficientsCache : Thunk (Data.Vector Field 2))
    (derivativesCache : Thunk (Data.Vector (Data.Vector Field 2) 2)) : Prop where
  /-- The determinant cache comes from the original symmetric coefficient owners. -/
  determinant_eq : determinant = metric.determinant
  /-- The inverse consumes that exact determinant cache. -/
  inverse_eq : inverse = metric.inverseOfDeterminant determinant
  /-- Their actual input is the original retained metric partial bank. -/
  lowered_eq : ∀ index, lowered.get index = Expressions.firstKind partials index
  /-- Raising consumes the same retained inverse and first-kind caches. -/
  coefficientsCache_eq : ∀ index, coefficientsCache.get.get index = Expressions.raise inverse lowered index
  /-- Differentiation consumes its actual retained raised coefficient input. -/
  derivativesCache_eq : ∀ direction component,
    (derivativesCache.get.get direction).get component = (coefficientsCache.get.get component).differentiate direction

set_option genInjectivity false in
/-- Original rational connection coefficients with their retained coordinate derivative bank.

The original metric and its actual partial bank index every expression cache.
Each derivative consumes the same retained raised coefficient owner whose
denominator and metric-agreement laws are proved on the admitted domain.
-/
structure Expressions (metric : Field) (partials : Field.Expressions metric) where
  /-- The retained determinant expression of the original coefficient field. -/
  determinant : RationalFunction 2
  /-- The retained original rational inverse coefficient field. -/
  inverse : Field
  /-- The two retained first-kind expression matrices. -/
  lowered : Data.Vector Field 2
  /-- The two retained raised Levi–Civita expression matrices, computed on demand. -/
  coefficientsCache : Thunk (Data.Vector Field 2)
  /-- Both coordinate partials of each raised coefficient expression, computed on demand. -/
  derivativesCache : Thunk (Data.Vector (Data.Vector Field 2) 2)
  /-- The retained specification equalities for the connection expression caches. -/
  laws : ExpressionsLaws metric partials determinant inverse lowered coefficientsCache derivativesCache

constructive_injectivity Expressions

namespace Expressions

variable {metric : Field} {partials : Field.Expressions metric}

/-- The determinant cache comes from the original symmetric coefficient owners. -/
theorem determinant_eq (expressions : Expressions metric partials) :
    expressions.determinant = metric.determinant :=
  expressions.laws.determinant_eq

/-- The inverse consumes that exact determinant cache. -/
theorem inverse_eq (expressions : Expressions metric partials) :
    expressions.inverse = metric.inverseOfDeterminant expressions.determinant :=
  expressions.laws.inverse_eq

/-- Their actual input is the original retained metric partial bank. -/
theorem lowered_eq (expressions : Expressions metric partials) (index : Fin 2) :
    expressions.lowered.get index = firstKind partials index :=
  expressions.laws.lowered_eq index

/-- Raising consumes the same retained inverse and first-kind caches. -/
theorem coefficientsCache_eq (expressions : Expressions metric partials) (index : Fin 2) :
    expressions.coefficientsCache.get.get index = raise expressions.inverse expressions.lowered index :=
  expressions.laws.coefficientsCache_eq index

/-- Differentiation consumes its actual retained raised coefficient input. -/
theorem derivativesCache_eq (expressions : Expressions metric partials) (direction component : Fin 2) :
    (expressions.derivativesCache.get.get direction).get component =
      (expressions.coefficientsCache.get.get component).differentiate direction :=
  expressions.laws.derivativesCache_eq direction component

/-- Read the original raised Levi–Civita coefficients, computing them on first demand. -/
@[expose] def coefficients (expressions : Expressions metric partials) : Data.Vector Field 2 :=
  expressions.coefficientsCache.get

/-- The raised coefficients consume the same original inverse and first-kind caches. -/
theorem coefficients_eq (expressions : Expressions metric partials) (index : Fin 2) :
    expressions.coefficients.get index = raise expressions.inverse expressions.lowered index :=
  expressions.coefficientsCache_eq index

/-- Read the original coordinate partials, computing them on first demand. -/
@[expose] def derivatives (expressions : Expressions metric partials) : Data.Vector (Data.Vector Field 2) 2 :=
  expressions.derivativesCache.get

/-- Differentiation consumes the same retained raised-coefficient bank. -/
theorem derivatives_eq (expressions : Expressions metric partials) (direction component : Fin 2) :
    (expressions.derivatives.get direction).get component =
      (expressions.coefficients.get component).differentiate direction :=
  expressions.derivativesCache_eq direction component

/-- Construct the inverse and first-kind expressions and retain the raised and derivative computations.

The raised and derivative banks are computed on first demand. Numeric clients
can use the same connection data without expanding these symbolic expressions.
-/
@[expose] def ofPartials (partials : Field.Expressions metric) : Expressions metric partials :=
  let determinant := metric.determinant
  let inverse := metric.inverseOfDeterminant determinant
  let lowered := vectorOfFn (firstKind partials)
  let coefficients := Thunk.mk fun _ => vectorOfFn (raise inverse lowered)
  let row := fun direction =>
    vectorOfFn (fun component => (coefficients.get.get component).differentiate direction)
  let derivatives := Thunk.mk fun _ => vectorOfFn row
  ⟨determinant, inverse, lowered, coefficients, derivatives,
    ⟨rfl, rfl, fun index => vectorOfFn_apply _ index, fun index => vectorOfFn_apply _ index,
      fun direction component => by
        change ((vectorOfFn row).get direction).get component = _
        rewrite [vectorOfFn_apply row]
        exact vectorOfFn_apply _ component⟩⟩

/-- The retained determinant expression is defined throughout the original coefficient domain. -/
theorem determinant_defined (expressions : Expressions metric partials) (point : Point Rational)
    (defined : metric.Defined point) : expressions.determinant.Defined (Point.environment point) := by
  rewrite [expressions.determinant_eq]
  exact RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1)

/-- The retained determinant expression reads the actual original Gram determinant. -/
theorem determinant_eval (expressions : Expressions metric partials) (point : Point Rational)
    (defined : metric.Defined point) :
    expressions.determinant.eval (Point.environment point) = (metric.formAt point).determinant := by
  rewrite [expressions.determinant_eq]
  unfold Field.determinant
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

/-- The retained determinant reading is nonzero at an admitted original metric point. -/
theorem determinant_ne_zero (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) : expressions.determinant.eval (Point.environment point) ≠ 0 := by
  rewrite [expressions.determinant_eval point admitted.1]
  exact admitted.2.2.ne'

/-- The retained inverse expressions are defined at the original admitted metric point. -/
theorem inverse_defined (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) : expressions.inverse.Defined point := by
  rewrite [expressions.inverse_eq]
  exact ⟨RationalFunction.defined_div _ _ _ admitted.1.2.2 (expressions.determinant_ne_zero point admitted),
    RationalFunction.defined_neg _ _
      (RationalFunction.defined_div _ _ _ admitted.1.2.1 (expressions.determinant_ne_zero point admitted)),
    RationalFunction.defined_div _ _ _ admitted.1.1 (expressions.determinant_ne_zero point admitted)⟩

/-- The retained inverse expression reads the same original adjugate quotient at every admitted point. -/
theorem inverse_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) :
    expressions.inverse.coefficientMatrix point = Gram.inverse (metric.formAt point) := by
  have defined := expressions.determinant_defined point admitted.1
  have nonzero := expressions.determinant_ne_zero point admitted
  rewrite [expressions.inverse_eq]
  apply Matrix.ext
  · change (RationalFunction.div metric.yy expressions.determinant).eval _ = _
    rewrite [RationalFunction.eval_div _ _ _ defined nonzero, expressions.determinant_eval point admitted.1]
    rfl
  · change (RationalFunction.neg (RationalFunction.div metric.xy expressions.determinant)).eval _ = _
    rewrite [RationalFunction.eval_neg, RationalFunction.eval_div _ _ _ defined nonzero,
      expressions.determinant_eval point admitted.1]
    exact (Fraction.Compatibility.negativeDiv _ _).symm
  · change (RationalFunction.neg (RationalFunction.div metric.xy expressions.determinant)).eval _ = _
    rewrite [RationalFunction.eval_neg, RationalFunction.eval_div _ _ _ defined nonzero,
      expressions.determinant_eval point admitted.1]
    exact (Fraction.Compatibility.negativeDiv _ _).symm
  · change (RationalFunction.div metric.xx expressions.determinant).eval _ = _
    rewrite [RationalFunction.eval_div _ _ _ defined nonzero, expressions.determinant_eval point admitted.1]
    rfl

/-- The actual retained inverse expression partial reads the quotient-rule variation of the same metric caches. -/
theorem inverse_derivative_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted) (direction : Fin 2) :
    expressions.inverse.derivative point direction = data.inverseDerivative direction := by
  have form := data.form_eq.symm
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) form
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) form
  have yy := congrArg (fun form : Gram Rational => form.matrix.d) form
  dsimp only [Field.formAt, Gram.ofCoefficients, Gram.ofMatrix] at xx xy yy
  have derivative := data.first_original direction
  have dx := congrArg Matrix.a derivative.symm
  have dy := congrArg Matrix.b derivative.symm
  have dz := congrArg Matrix.d derivative.symm
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix] at dx dy dz
  have determinant : expressions.determinant.eval (Point.environment point) = data.form.determinant :=
    (expressions.determinant_eval point admitted.1).trans
      (congrArg Gram.determinant data.form_eq.symm)
  have determinantDerivative : (expressions.determinant.derivative direction).eval (Point.environment point) =
      data.determinantDerivative direction := by
    rewrite [expressions.determinant_eq]
    exact data.determinant_derivative direction
  have defined := expressions.determinant_defined point admitted.1
  have nonzero := expressions.determinant_ne_zero point admitted
  rewrite [expressions.inverse_eq]
  apply Matrix.ext
  · change ((RationalFunction.div metric.yy expressions.determinant).derivative direction).eval _ = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ admitted.1.2.2 defined nonzero,
      dz, yy, determinant, determinantDerivative]
    rfl
  · change ((RationalFunction.neg (RationalFunction.div metric.xy expressions.determinant)).derivative direction).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_neg,
      RationalFunction.derivative_eval_div _ _ _ _ admitted.1.2.1 defined nonzero,
      dy, xy, determinant, determinantDerivative]
    rfl
  · change ((RationalFunction.neg (RationalFunction.div metric.xy expressions.determinant)).derivative direction).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_neg,
      RationalFunction.derivative_eval_div _ _ _ _ admitted.1.2.1 defined nonzero,
      dy, xy, determinant, determinantDerivative]
    rfl
  · change ((RationalFunction.div metric.xx expressions.determinant).derivative direction).eval _ = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ admitted.1.1 defined nonzero,
      dx, xx, determinant, determinantDerivative]
    rfl

/-- Each retained first-kind expression is defined on the original coefficient domain. -/
theorem lowered_defined (expressions : Expressions metric partials) (point : Point Rational)
    (defined : metric.Defined point) (index : Fin 2) : (expressions.lowered.get index).Defined point := by
  have dx := partials.first_defined point defined 0
  have dy := partials.first_defined point defined 1
  have twoDefined : (RationalFunction.constant 2 : RationalFunction 2).Defined (Point.environment point) :=
    RationalFunction.defined_constant _ _
  have twoNonzero : (RationalFunction.constant 2 : RationalFunction 2).eval (Point.environment point) ≠ 0 := by
    rewrite [RationalFunction.eval_constant]
    decide
  rewrite [expressions.lowered_eq]
  dsimp only [firstKind]
  split
  · exact ⟨RationalFunction.defined_div _ _ _ dx.1 twoNonzero,
      RationalFunction.defined_div _ _ _ dy.1 twoNonzero,
      RationalFunction.defined_div _ _ _
        (RationalFunction.defined_sub _ _ _
          (RationalFunction.defined_mul _ _ _ twoDefined dy.2.1) dx.2.2) twoNonzero⟩
  · exact ⟨RationalFunction.defined_div _ _ _
      (RationalFunction.defined_sub _ _ _
        (RationalFunction.defined_mul _ _ _ twoDefined dx.2.1) dy.1) twoNonzero,
      RationalFunction.defined_div _ _ _ dx.2.2 twoNonzero,
      RationalFunction.defined_div _ _ _ dy.2.2 twoNonzero⟩

/-- Every retained raised connection coefficient is defined at the original admitted metric point. -/
theorem coefficients_defined (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (index : Fin 2) : (expressions.coefficients.get index).Defined point := by
  have inverse := expressions.inverse_defined point admitted
  have first := expressions.lowered_defined point admitted.1 0
  have second := expressions.lowered_defined point admitted.1 1
  rewrite [expressions.coefficients_eq]
  dsimp only [raise]
  split
  · exact Field.defined_linearCombination _ _ _ _ point inverse.1 inverse.2.1 first second
  · exact Field.defined_linearCombination _ _ _ _ point inverse.2.1 inverse.2.2 first second

/-- Every actual retained coordinate derivative of the connection is defined on the same admitted domain. -/
theorem derivatives_defined (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (direction component : Fin 2) :
    ((expressions.derivatives.get direction).get component).Defined point := by
  rewrite [expressions.derivatives_eq]
  exact (expressions.coefficients.get component).defined_differentiate point
    (expressions.coefficients_defined point admitted component) direction

/-- The retained first-kind expression reads the actual first-kind matrix of the same retained metric differential. -/
theorem lowered_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (index : Fin 2) :
    (expressions.lowered.get index).coefficientMatrix point = Connection.firstKind data index := by
  have dx := data.first_eq 0
  have dy := data.first_eq 1
  rewrite [retained] at dx dy
  have dxA := congrArg Matrix.a dx.symm
  have dxB := congrArg Matrix.b dx.symm
  have dxD := congrArg Matrix.d dx.symm
  have dyA := congrArg Matrix.a dy.symm
  have dyB := congrArg Matrix.b dy.symm
  have dyD := congrArg Matrix.d dy.symm
  dsimp only [Field.coefficientMatrix] at dxA dxB dxD dyA dyB dyD
  have dxDefined := partials.first_defined point admitted.1 0
  have dyDefined := partials.first_defined point admitted.1 1
  let two : RationalFunction 2 := RationalFunction.constant 2
  have twoDefined : two.Defined (Point.environment point) := RationalFunction.defined_constant _ _
  have twoValue : two.eval (Point.environment point) = 2 := RationalFunction.eval_constant _ _
  have twoNonzero : two.eval (Point.environment point) ≠ 0 := by rewrite [twoValue]; decide
  have half (input : RationalFunction 2) :
      (RationalFunction.div input two).eval (Point.environment point) = input.eval (Point.environment point) / 2 := by
    rewrite [RationalFunction.eval_div _ _ _ twoDefined twoNonzero, twoValue]
    rfl
  have firstNumerator :
      (RationalFunction.sub (RationalFunction.mul two (partials.first.get 1).xy)
        (partials.first.get 0).yy).eval (Point.environment point) =
          2 * (data.first.get 1).b - (data.first.get 0).d := by
    rewrite [RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ twoDefined dyDefined.2.1) dxDefined.2.2,
        RationalFunction.eval_mul, twoValue, dyB, dxD]
    rfl
  have secondNumerator :
      (RationalFunction.sub (RationalFunction.mul two (partials.first.get 0).xy)
        (partials.first.get 1).xx).eval (Point.environment point) =
          2 * (data.first.get 0).b - (data.first.get 1).a := by
    rewrite [RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ twoDefined dxDefined.2.1) dyDefined.1,
        RationalFunction.eval_mul, twoValue, dxB, dyA]
    rfl
  rewrite [expressions.lowered_eq]
  dsimp only [Expressions.firstKind, Field.coefficientMatrix, Connection.firstKind]
  by_cases zero : index.val = 0
  · simp only [ite_eq_left zero]
    exact Matrix.ext ((half _).trans (congrArg (fun value : Rational => value / 2) dxA))
      ((half _).trans (congrArg (fun value : Rational => value / 2) dyA))
      ((half _).trans (congrArg (fun value : Rational => value / 2) dyA))
      ((half _).trans (congrArg (fun value : Rational => value / 2) firstNumerator))
  · simp only [ite_eq_right zero]
    exact Matrix.ext ((half _).trans (congrArg (fun value : Rational => value / 2) secondNumerator))
      ((half _).trans (congrArg (fun value : Rational => value / 2) dxD))
      ((half _).trans (congrArg (fun value : Rational => value / 2) dxD))
      ((half _).trans (congrArg (fun value : Rational => value / 2) dyD))

/-- The retained rational coefficient reads the actual constructed Levi–Civita matrix of the same metric and point. -/
theorem coefficients_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (connection : Connection data) (index : Fin 2) :
    (expressions.coefficients.get index).coefficientMatrix point = connection.coefficients.get index := by
  have inverse : expressions.inverse.coefficientMatrix point = data.inverse :=
    (expressions.inverse_eval point admitted).trans
      ((congrArg Gram.inverse data.form_eq.symm).trans data.inverse_eq.symm)
  have inverseA := congrArg Matrix.a inverse
  have inverseB := congrArg Matrix.b inverse
  have inverseC := congrArg Matrix.c inverse
  have inverseD := congrArg Matrix.d inverse
  dsimp only [Field.coefficientMatrix] at inverseA inverseB inverseC inverseD
  have first : (expressions.lowered.get 0).coefficientMatrix point = connection.lowered.get 0 :=
    (expressions.lowered_eval point admitted data retained 0).trans (connection.lowered_eq 0).symm
  have second : (expressions.lowered.get 1).coefficientMatrix point = connection.lowered.get 1 :=
    (expressions.lowered_eval point admitted data retained 1).trans (connection.lowered_eq 1).symm
  have inverseDefined := expressions.inverse_defined point admitted
  have firstDefined := expressions.lowered_defined point admitted.1 0
  have secondDefined := expressions.lowered_defined point admitted.1 1
  rewrite [expressions.coefficients_eq, connection.coefficients_eq]
  dsimp only [Expressions.raise, Connection.raise]
  by_cases zero : index.val = 0
  · simp only [ite_eq_left zero]
    rewrite [Field.coefficientMatrix_linearCombination _ _ _ _ point
      inverseDefined.1 inverseDefined.2.1 firstDefined secondDefined,
        inverseA, inverseB, first, second]
    rfl
  · simp only [ite_eq_right zero]
    rewrite [Field.coefficientMatrix_linearCombination _ _ _ _ point
      inverseDefined.2.1 inverseDefined.2.2 firstDefined secondDefined,
        inverseC, inverseD, first, second]
    rfl

/-- The actual first-kind expression derivative reads the Koszul half-sums of the retained second metric partials. -/
theorem lowered_derivative_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (direction index : Fin 2) :
    (expressions.lowered.get index).derivative point direction =
      Connection.firstKindDerivative data direction index := by
  have secondValue (component : Fin 2) :
      (partials.first.get component).derivative point direction = (data.second.get direction).get component := by
    have value := data.second_eq direction component
    rewrite [retained] at value
    exact (congrArg (fun field => field.coefficientMatrix point) (partials.second_eq direction component)).symm.trans
      value.symm
  have dx := secondValue 0
  have dy := secondValue 1
  have dxA := congrArg Matrix.a dx
  have dxB := congrArg Matrix.b dx
  have dxD := congrArg Matrix.d dx
  have dyA := congrArg Matrix.a dy
  have dyB := congrArg Matrix.b dy
  have dyD := congrArg Matrix.d dy
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix] at dxA dxB dxD dyA dyB dyD
  have dxDefined := partials.first_defined point admitted.1 0
  have dyDefined := partials.first_defined point admitted.1 1
  let two : RationalFunction 2 := RationalFunction.constant 2
  have twoDefined : two.Defined (Point.environment point) := RationalFunction.defined_constant _ _
  have twoValue : two.eval (Point.environment point) = 2 := RationalFunction.eval_constant _ _
  have twoNonzero : two.eval (Point.environment point) ≠ 0 := by rewrite [twoValue]; decide
  have twoDerivative : (two.derivative direction).eval (Point.environment point) = 0 :=
    RationalFunction.derivative_eval_constant _ _ _
  have half (input : RationalFunction 2) (defined : input.Defined (Point.environment point)) :
      ((RationalFunction.div input two).derivative direction).eval (Point.environment point) =
        (input.derivative direction).eval (Point.environment point) / 2 := by
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ defined twoDefined twoNonzero,
      twoValue, twoDerivative]
    apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (show (2 : Rational) ≠ 0 by decide)]
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    have inverse : ((2 : Rational) * 2)⁻¹ * 2 = (2 : Rational)⁻¹ := by decide
    calc
      _ = (input.derivative direction).eval (Point.environment point) *
          (2 * (((2 : Rational) * 2)⁻¹ * 2)) := by ring1
      _ = _ := by
        rewrite [inverse, Fraction.Field.mul_inv_cancel (2 : Rational) (by decide)]
        exact mul_one _
  have numerator (input other : RationalFunction 2) (inputDefined : input.Defined (Point.environment point))
      (otherDefined : other.Defined (Point.environment point)) :
      ((RationalFunction.sub (RationalFunction.mul two input) other).derivative direction).eval
        (Point.environment point) = 2 * (input.derivative direction).eval (Point.environment point) -
          (other.derivative direction).eval (Point.environment point) := by
    rewrite [RationalFunction.derivative_eval_sub _ _ _ _
      (RationalFunction.defined_mul _ _ _ twoDefined inputDefined) otherDefined,
      RationalFunction.derivative_eval_mul _ _ _ _ twoDefined inputDefined, twoDerivative, twoValue]
    simp only [zero_mul, zero_add, -eq_self, -iff_self]
    rfl
  rewrite [expressions.lowered_eq]
  dsimp only [firstKind, Field.derivative, Field.differentiate, Field.coefficientMatrix, Connection.firstKindDerivative]
  by_cases zero : index.val = 0
  · simp only [ite_eq_left zero]
    apply Matrix.ext
    · exact (half _ dxDefined.1).trans (congrArg (fun value : Rational => value / 2) dxA)
    · exact (half _ dyDefined.1).trans (congrArg (fun value : Rational => value / 2) dyA)
    · exact (half _ dyDefined.1).trans (congrArg (fun value : Rational => value / 2) dyA)
    · rewrite [half _ (RationalFunction.defined_sub _ _ _
        (RationalFunction.defined_mul _ _ _ twoDefined dyDefined.2.1) dxDefined.2.2),
        numerator _ _ dyDefined.2.1 dxDefined.2.2, dyB, dxD]
      rfl
  · simp only [ite_eq_right zero]
    apply Matrix.ext
    · rewrite [half _ (RationalFunction.defined_sub _ _ _
        (RationalFunction.defined_mul _ _ _ twoDefined dxDefined.2.1) dyDefined.1),
        numerator _ _ dxDefined.2.1 dyDefined.1, dxB, dyA]
      rfl
    · exact (half _ dxDefined.2.2).trans (congrArg (fun value : Rational => value / 2) dxD)
    · exact (half _ dxDefined.2.2).trans (congrArg (fun value : Rational => value / 2) dxD)
    · exact (half _ dyDefined.2.2).trans (congrArg (fun value : Rational => value / 2) dyD)

/-- The actual raised coefficient partial reads the connection variation from the same retained metric caches. -/
theorem coefficients_derivative_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (connection : Connection data) (direction index : Fin 2) :
    (expressions.coefficients.get index).derivative point direction = connection.derivativeFormula direction index := by
  have inverse : expressions.inverse.coefficientMatrix point = data.inverse :=
    (expressions.inverse_eval point admitted).trans
      ((congrArg Gram.inverse data.form_eq.symm).trans data.inverse_eq.symm)
  have inverseA := congrArg Matrix.a inverse
  have inverseB := congrArg Matrix.b inverse
  have inverseC := congrArg Matrix.c inverse
  have inverseD := congrArg Matrix.d inverse
  dsimp only [Field.coefficientMatrix] at inverseA inverseB inverseC inverseD
  have derivative := expressions.inverse_derivative_eval point admitted data direction
  have derivativeA := congrArg Matrix.a derivative
  have derivativeB := congrArg Matrix.b derivative
  have derivativeC := congrArg Matrix.c derivative
  have derivativeD := congrArg Matrix.d derivative
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix] at derivativeA derivativeB
  dsimp only [Field.derivative, Field.differentiate, Field.coefficientMatrix] at derivativeC derivativeD
  have first : (expressions.lowered.get 0).coefficientMatrix point = connection.lowered.get 0 :=
    (expressions.lowered_eval point admitted data retained 0).trans (connection.lowered_eq 0).symm
  have second : (expressions.lowered.get 1).coefficientMatrix point = connection.lowered.get 1 :=
    (expressions.lowered_eval point admitted data retained 1).trans (connection.lowered_eq 1).symm
  have inverseDefined := expressions.inverse_defined point admitted
  have firstDefined := expressions.lowered_defined point admitted.1 0
  have secondDefined := expressions.lowered_defined point admitted.1 1
  rewrite [expressions.coefficients_eq]
  dsimp only [Expressions.raise, Connection.derivativeFormula]
  by_cases zero : index.val = 0
  · simp only [ite_eq_left zero]
    rewrite [Field.derivative_linearCombination _ _ _ _ point direction inverseDefined.1 inverseDefined.2.1
      firstDefined secondDefined, first, second,
      expressions.lowered_derivative_eval point admitted data retained direction 0,
      expressions.lowered_derivative_eval point admitted data retained direction 1,
      inverseA, inverseB, derivativeA, derivativeB]
    rfl
  · simp only [ite_eq_right zero]
    rewrite [Field.derivative_linearCombination _ _ _ _ point direction inverseDefined.2.1 inverseDefined.2.2
      firstDefined secondDefined, first, second,
      expressions.lowered_derivative_eval point admitted data retained direction 0,
      expressions.lowered_derivative_eval point admitted data retained direction 1,
      inverseC, inverseD, derivativeC, derivativeD]
    rfl

/-- At vanishing first-kind coefficients, the actual raised derivative uses retained inverse and second partials.

The original product rule removes the inverse derivative terms because their
actual first-kind factors vanish at that same point.
-/
theorem coefficient_derivative_at_zero (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials)
    (firstZero : (expressions.lowered.get 0).coefficientMatrix point = ⟨0, 0, 0, 0⟩)
    (secondZero : (expressions.lowered.get 1).coefficientMatrix point = ⟨0, 0, 0, 0⟩)
    (direction index : Fin 2) :
    (expressions.coefficients.get index).derivative point direction =
      if index.val = 0 then
        Matrix.add (Matrix.scalarScale data.inverse.a (Connection.firstKindDerivative data direction 0))
          (Matrix.scalarScale data.inverse.b (Connection.firstKindDerivative data direction 1))
      else Matrix.add (Matrix.scalarScale data.inverse.c (Connection.firstKindDerivative data direction 0))
          (Matrix.scalarScale data.inverse.d (Connection.firstKindDerivative data direction 1)) := by
  have inverse : expressions.inverse.coefficientMatrix point = data.inverse :=
    (expressions.inverse_eval point admitted).trans
      ((congrArg Gram.inverse data.form_eq.symm).trans data.inverse_eq.symm)
  have inverseA := congrArg Matrix.a inverse
  have inverseB := congrArg Matrix.b inverse
  have inverseC := congrArg Matrix.c inverse
  have inverseD := congrArg Matrix.d inverse
  dsimp only [Field.coefficientMatrix] at inverseA inverseB inverseC inverseD
  have inverseDefined := expressions.inverse_defined point admitted
  have firstDefined := expressions.lowered_defined point admitted.1 0
  have secondDefined := expressions.lowered_defined point admitted.1 1
  have simplify (a b da db : Rational) (left right : Matrix Rational) :
      Matrix.add (Matrix.add (Matrix.scalarScale da ⟨0, 0, 0, 0⟩) (Matrix.scalarScale a left))
        (Matrix.add (Matrix.scalarScale db ⟨0, 0, 0, 0⟩) (Matrix.scalarScale b right)) =
        Matrix.add (Matrix.scalarScale a left) (Matrix.scalarScale b right) := by
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;>
      simp only [mul_zero, zero_add, -eq_self, -iff_self] <;> rfl
  rewrite [expressions.coefficients_eq]
  dsimp only [Expressions.raise]
  by_cases zero : index.val = 0
  · simp only [ite_eq_left zero]
    rewrite [Field.derivative_linearCombination _ _ _ _ point direction inverseDefined.1 inverseDefined.2.1
      firstDefined secondDefined, firstZero, secondZero, simplify,
      expressions.lowered_derivative_eval point admitted data retained direction 0,
      expressions.lowered_derivative_eval point admitted data retained direction 1, inverseA, inverseB]
    rfl
  · simp only [ite_eq_right zero]
    rewrite [Field.derivative_linearCombination _ _ _ _ point direction inverseDefined.2.1 inverseDefined.2.2
      firstDefined secondDefined, firstZero, secondZero, simplify,
      expressions.lowered_derivative_eval point admitted data retained direction 0,
      expressions.lowered_derivative_eval point admitted data retained direction 1, inverseC, inverseD]
    rfl

/-- Contract the same retained original rational connection coefficients at an actual supplied point and velocity.

Each of the two original coefficient matrices is evaluated once. The
original matrix contraction consumes those exact readings; no pointwise
metric differential, inverse or connection cache is constructed.
-/
@[expose] def along (expressions : Expressions metric partials) (point velocity : Point Rational) : Matrix Rational :=
  let first := (expressions.coefficients.get 0).coefficientMatrix point
  let second := (expressions.coefficients.get 1).coefficientMatrix point
  Matrix.add (Matrix.scalarScale velocity.x (Connection.formMatrix first second 0))
    (Matrix.scalarScale velocity.y (Connection.formMatrix first second 1))

/-- Read the actual rational connection action on the supplied field value and its retained coordinate derivative.

The same original expression banks and point are read once through their
velocity contraction. The supplied physical derivative is used unchanged;
admitted-domain agreement is supplied by the original coefficient laws.
-/
@[expose] def covariantDerivative (expressions : Expressions metric partials)
    (point velocity value derivative : Point Rational) : Point Rational :=
  let form := expressions.along point velocity
  ⟨derivative.x + form.a * value.x + form.b * value.y,
    derivative.y + form.c * value.x + form.d * value.y⟩

/-- Genuine original coefficient agreement identifies the retained expression contraction with the supplied connection.

The original admitted point, metric differential and connection remain
indices. Only their actual coefficient-matrix readings are transported.
-/
theorem along_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (connection : Connection data) (velocity : Point Rational) :
    expressions.along point velocity = connection.along velocity := by
  dsimp only [along, Connection.along]
  rewrite [expressions.coefficients_eval point admitted data retained connection 0,
    expressions.coefficients_eval point admitted data retained connection 1]
  rfl

/-- The same original expression reader is the genuine covariant derivative on its actual admitted metric domain.

The retained rational coefficient banks and supplied derivative are unchanged.
No replacement pointwise metric or connection is computed by the reader.
-/
theorem covariantDerivative_eval (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) (data : Field.Differential metric point admitted)
    (retained : data.expressions = partials) (connection : Connection data)
    (velocity value derivative : Point Rational) :
    expressions.covariantDerivative point velocity value derivative =
      connection.covariantDerivative velocity value derivative := by
  dsimp only [covariantDerivative, Connection.covariantDerivative]
  rewrite [expressions.along_eval point admitted data retained connection velocity]
  rfl

end Expressions

end Purelib.Geometry.Plane.Metric.Connection
