module

public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Plane.RationalForm
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.RationalFunctions.Multivariate.Identity

/-!
# Rational connection and curvature forms with an original determinant factorization

The supplied rational density and positive parameter factor the original
metric's determinant. Genuine density domains and positive physical frames
remain separate evidence; coefficient identity alone supplies neither.
Scaling the original connection first-column coefficient
uses that same density, metric coefficient and retained rational form cache.
All derivatives consume these actual retained scaled coefficients.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- The specification equalities retained by `Scaled`. -/
structure ScaledLaws {metric : Field} {partials : Field.Expressions metric}
    {connection : Expressions metric partials} (curvature : Curvature.Expressions connection)
    (density ratio : RationalFunction 2) (formsCache : Thunk (Data.Vector (RationalFunction 2) 2))
    (derivativesCache : Thunk (Data.Vector (Data.Vector (RationalFunction 2) 2) 2))
    (exteriorCache curvatureCoefficientCache : Thunk (RationalFunction 2)) : Prop where
  /-- The ratio retains its exact two original inputs. -/
  ratio_eq : ratio = RationalFunction.div density metric.xx
  /-- Each scaled entry consumes the same retained ratio and actual original first-column connection entry. -/
  formsCache_eq : ∀ direction, formsCache.get.get direction =
    RationalFunction.mul ratio (curvature.forms.get direction).c
  /-- Partial construction consumes the actual retained scaled coefficient. -/
  derivativesCache_eq : ∀ direction formIndex,
    (derivativesCache.get.get direction).get formIndex = (formsCache.get.get formIndex).derivative direction
  /-- Exterior differentiation consumes the same retained scaled partial bank. -/
  exteriorCache_eq : exteriorCache.get = RationalFunction.sub
    ((derivativesCache.get.get 0).get 1) ((derivativesCache.get.get 1).get 0)
  /-- Curvature scaling consumes those exact original expressions. -/
  curvatureCoefficientCache_eq : curvatureCoefficientCache.get = RationalFunction.mul curvature.gaussian density

set_option genInjectivity false in
/-- Rational scaled coefficients retaining their original determinant coefficient factorization.

The ratio is constructed once from the original density and first metric
coefficient. Both connection entries consume that same retained ratio and the
original rational form matrices. Actual partials differentiate those entries,
and the curvature coefficient consumes the original Gaussian expression.
-/
structure Scaled {metric : Field} {partials : Field.Expressions metric}
    {connection : Expressions metric partials} (curvature : Curvature.Expressions connection)
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density) where
  /-- The original rational density divided by the same first metric coefficient. -/
  ratio : RationalFunction 2
  /-- Both scaled original connection coefficients, computed on demand. -/
  formsCache : Thunk (Data.Vector (RationalFunction 2) 2)
  /-- Both coordinate partials of the retained scaled entries, computed on demand. -/
  derivativesCache : Thunk (Data.Vector (Data.Vector (RationalFunction 2) 2) 2)
  /-- The retained exterior derivative coefficient of the scaled connection, computed on demand. -/
  exteriorCache : Thunk (RationalFunction 2)
  /-- The original rational Gaussian expression scaled by the supplied density. -/
  curvatureCoefficientCache : Thunk (RationalFunction 2)
  /-- The retained specification equalities for the scaled connection caches. -/
  laws : ScaledLaws curvature density ratio formsCache derivativesCache exteriorCache curvatureCoefficientCache

constructive_injectivity Scaled

namespace Scaled

variable {metric : Field} {partials : Field.Expressions metric} {connection : Expressions metric partials}
variable {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
variable {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- The ratio retains its exact two original inputs. -/
theorem ratio_eq (scaled : Scaled curvature factor) :
    scaled.ratio = RationalFunction.div density metric.xx :=
  scaled.laws.ratio_eq

/-- Each scaled entry consumes the same retained ratio and actual original first-column connection entry. -/
theorem formsCache_eq (scaled : Scaled curvature factor) (direction : Fin 2) :
    scaled.formsCache.get.get direction =
      RationalFunction.mul scaled.ratio (curvature.forms.get direction).c :=
  scaled.laws.formsCache_eq direction

/-- Partial construction consumes the actual retained scaled coefficient. -/
theorem derivativesCache_eq (scaled : Scaled curvature factor) (direction formIndex : Fin 2) :
    (scaled.derivativesCache.get.get direction).get formIndex =
      (scaled.formsCache.get.get formIndex).derivative direction :=
  scaled.laws.derivativesCache_eq direction formIndex

/-- Exterior differentiation consumes the same retained scaled partial bank. -/
theorem exteriorCache_eq (scaled : Scaled curvature factor) :
    scaled.exteriorCache.get = RationalFunction.sub
      ((scaled.derivativesCache.get.get 0).get 1) ((scaled.derivativesCache.get.get 1).get 0) :=
  scaled.laws.exteriorCache_eq

/-- Curvature scaling consumes those exact original expressions. -/
theorem curvatureCoefficientCache_eq (scaled : Scaled curvature factor) :
    scaled.curvatureCoefficientCache.get = RationalFunction.mul curvature.gaussian density :=
  scaled.laws.curvatureCoefficientCache_eq

/-- Both scaled original connection coefficients, retained after their first computation. -/
@[expose] def forms (scaled : Scaled curvature factor) : Data.Vector (RationalFunction 2) 2 :=
  scaled.formsCache.get

/-- Both scaled coefficients consume the original ratio and first-column connection entries. -/
theorem forms_eq (scaled : Scaled curvature factor) (direction : Fin 2) :
    scaled.forms.get direction = RationalFunction.mul scaled.ratio (curvature.forms.get direction).c :=
  scaled.formsCache_eq direction

/-- Both coordinate partials of the retained scaled entries, computed on first demand. -/
@[expose] def derivatives (scaled : Scaled curvature factor) : Data.Vector (Data.Vector (RationalFunction 2) 2) 2 :=
  scaled.derivativesCache.get

/-- Scaled derivative expressions consume the actual original scaled coefficients. -/
theorem derivatives_eq (scaled : Scaled curvature factor) (direction formIndex : Fin 2) :
    (scaled.derivatives.get direction).get formIndex = (scaled.forms.get formIndex).derivative direction :=
  scaled.derivativesCache_eq direction formIndex

/-- The original scaled exterior coefficient, retained after its first computation. -/
@[expose] def exteriorCoefficient (scaled : Scaled curvature factor) : RationalFunction 2 :=
  scaled.exteriorCache.get

/-- The original scaled exterior coefficient consumes the retained coordinate partials. -/
theorem exteriorCoefficient_eq (scaled : Scaled curvature factor) :
    scaled.exteriorCoefficient = RationalFunction.sub
      ((scaled.derivatives.get 0).get 1) ((scaled.derivatives.get 1).get 0) :=
  scaled.exteriorCache_eq

/-- The original scaled Gaussian coefficient, retained after its first computation. -/
@[expose] def curvatureCoefficient (scaled : Scaled curvature factor) : RationalFunction 2 :=
  scaled.curvatureCoefficientCache.get

/-- The scaled Gaussian coefficient consumes the original curvature and density. -/
theorem curvatureCoefficient_eq (scaled : Scaled curvature factor) :
    scaled.curvatureCoefficient = RationalFunction.mul curvature.gaussian density :=
  scaled.curvatureCoefficientCache_eq

/-- Retain the scaled rational forms and their coordinate partials for computation on demand. -/
@[expose] def ofCurvature (curvature : Curvature.Expressions connection)
    (factor : Field.DeterminantFactor.Factorization metric parameter density) : Scaled curvature factor :=
  let ratio := RationalFunction.div density metric.xx
  let entry := fun direction => RationalFunction.mul ratio (curvature.forms.get direction).c
  let forms := Thunk.mk fun _ => vectorOfFn entry
  let row := fun direction => vectorOfFn (fun formIndex => (forms.get.get formIndex).derivative direction)
  let derivatives := Thunk.mk fun _ => vectorOfFn row
  let exterior := Thunk.mk fun _ => RationalFunction.sub
    ((derivatives.get.get 0).get 1) ((derivatives.get.get 1).get 0)
  let curvatureCoefficient := Thunk.mk fun _ => RationalFunction.mul curvature.gaussian density
  ⟨ratio, forms, derivatives, exterior, curvatureCoefficient,
    ⟨rfl, vectorOfFn_apply entry, fun direction formIndex => by
      change ((vectorOfFn row).get direction).get formIndex = _
      rewrite [vectorOfFn_apply row]
      exact vectorOfFn_apply _ formIndex,
    rfl, rfl⟩⟩

/-- The retained ratio is defined on the original admitted metric and supplied density domains. -/
theorem ratio_defined (scaled : Scaled curvature factor) (point : Point Rational) (admitted : metric.Admitted point)
    (densityDefined : density.Defined (Point.environment point)) : scaled.ratio.Defined (Point.environment point) := by
  rewrite [scaled.ratio_eq]
  exact RationalFunction.defined_div _ _ _ densityDefined admitted.2.1.ne'

/-- Every retained scaled connection entry keeps the actual ratio and original connection denominator domains. -/
theorem forms_defined (scaled : Scaled curvature factor) (point : Point Rational)
    (admitted : metric.Admitted point) (densityDefined : density.Defined (Point.environment point))
    (direction : Fin 2) :
    (scaled.forms.get direction).Defined (Point.environment point) := by
  rewrite [scaled.forms_eq]
  exact RationalFunction.defined_mul _ _ _ (scaled.ratio_defined point admitted densityDefined)
    (curvature.forms_defined point admitted direction).2.2.1

/-- Every actual retained scaled partial is defined on that same original admitted domain. -/
theorem derivatives_defined (scaled : Scaled curvature factor) (point : Point Rational)
    (admitted : metric.Admitted point) (densityDefined : density.Defined (Point.environment point))
    (direction formIndex : Fin 2) :
    ((scaled.derivatives.get direction).get formIndex).Defined (Point.environment point) := by
  rewrite [scaled.derivatives_eq]
  exact RationalFunction.defined_derivative _ _ _ (scaled.forms_defined point admitted densityDefined formIndex)

/-- The retained exterior coefficient is defined on the same actual scaled partial domains. -/
theorem exterior_defined (scaled : Scaled curvature factor) (point : Point Rational)
    (admitted : metric.Admitted point) (densityDefined : density.Defined (Point.environment point)) :
    scaled.exteriorCoefficient.Defined (Point.environment point) := by
  rewrite [scaled.exteriorCoefficient_eq]
  exact RationalFunction.defined_sub _ _ _ (scaled.derivatives_defined point admitted densityDefined 0 1)
    (scaled.derivatives_defined point admitted densityDefined 1 0)

/-- The scaled curvature coefficient retains the original Gaussian and supplied density domains. -/
theorem curvature_defined (scaled : Scaled curvature factor) (point : Point Rational)
    (admitted : metric.Admitted point) (densityDefined : density.Defined (Point.environment point)) :
    scaled.curvatureCoefficient.Defined (Point.environment point) := by
  rewrite [scaled.curvatureCoefficient_eq]
  exact RationalFunction.defined_mul _ _ _ (curvature.gaussian_defined point admitted)
    densityDefined

variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {pointConnection : Connection data} {differential : Differential connection data retained pointConnection}

private theorem firstCoefficient : metric.xx.eval (Point.environment point) = data.form.matrix.a := by
  have value := congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq.symm
  exact value

private theorem firstCoefficientDerivative (direction : Fin 2) :
    (metric.xx.derivative direction).eval (Point.environment point) = (data.first.get direction).a :=
  (congrArg Matrix.a (data.first_original direction)).symm

private theorem formCoefficient (direction : Fin 2) :
    (curvature.forms.get direction).c.eval (Point.environment point) = (differential.forms.get direction).c :=
  congrArg Matrix.c (curvature.forms_eval differential direction)

/-- The scaled ratio reads the supplied density over the same original first metric cache. -/
theorem ratio_eval (scaled : Scaled curvature factor) :
    scaled.ratio.eval (Point.environment point) = density.eval (Point.environment point) / data.form.matrix.a := by
  rewrite [scaled.ratio_eq, RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne']
  exact congrArg (fun coefficient => density.eval (Point.environment point) / coefficient) firstCoefficient

/-- The actual scaled connection entry reads its original density ratio times the same cached form entry. -/
theorem forms_eval (scaled : Scaled curvature factor) (direction : Fin 2) :
    (scaled.forms.get direction).eval (Point.environment point) =
      (density.eval (Point.environment point) / data.form.matrix.a) * (differential.forms.get direction).c := by
  rewrite [scaled.forms_eq, RationalFunction.eval_mul, scaled.ratio_eval,
    formCoefficient (differential := differential) direction]
  rfl

private theorem scaledLoweredCross (a b c lambda first second lowerFirst lowerSecond : Rational)
    (firstNonzero : a ≠ 0) (square : a * c - b * b = lambda * lambda)
    (firstLowered : a * first + b * second = lowerFirst)
    (secondLowered : b * first + c * second = lowerSecond) :
    a * lambda * ((lambda / a) * second) = a * lowerSecond - b * lowerFirst := by
  calc
    _ = ((lambda / a) * a) * lambda * second := by ring1
    _ = (lambda * lambda) * second := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ firstNonzero]
      rfl
    _ = (a * c - b * b) * second := by rewrite [square]; rfl
    _ = a * (b * first + c * second) - b * (a * first + b * second) := by ring1
    _ = a * lowerSecond - b * lowerFirst := by rewrite [firstLowered, secondLowered]; rfl

include differential in
/-- A unit-parameter scaled form is determined by the original first-kind coefficients.

The identity uses the same positive metric, retained density and connection
matrices. It clears the first metric coefficient and density without replacing
either denominator or assuming a separately supplied connection form.
-/
theorem forms_lowered_cross
    (unitFactor : Field.DeterminantFactor.Factorization metric 1 density)
    (scaled : Scaled curvature unitFactor)
    (densityDefined : density.Defined (Point.environment point)) (direction : Fin 2) :
    data.form.matrix.a * density.eval (Point.environment point) *
        (scaled.forms.get direction).eval (Point.environment point) =
      data.form.matrix.a *
          (Connection.formMatrix (pointConnection.lowered.get 0)
            (pointConnection.lowered.get 1) direction).c -
        data.form.matrix.b *
          (Connection.formMatrix (pointConnection.lowered.get 0)
            (pointConnection.lowered.get 1) direction).a := by
  have square := unitFactor.eval point admitted densityDefined
  rewrite [← data.form_eq] at square
  rewrite [data.form.determinant_eq] at square
  dsimp only [Matrix.determinant] at square
  rewrite [data.form.symmetric] at square
  change data.form.matrix.a * data.form.matrix.d - data.form.matrix.b * data.form.matrix.b =
    density.eval (Point.environment point) * density.eval (Point.environment point) * 1 at square
  have firstLowered := pointConnection.lower_first
  have secondLowered := pointConnection.lower_second
  have choices := (by decide : ∀ direction : Fin 2, direction = 0 ∨ direction = 1) direction
  rcases choices with rfl | rfl
  · have first := congrArg Matrix.a firstLowered
    have second := congrArg Matrix.a secondLowered
    dsimp only [Matrix.add, Matrix.scalarScale] at first second
    rewrite [data.form.symmetric] at second
    rewrite [scaled.forms_eval (differential := differential), differential.forms_eq]
    change data.form.matrix.a * density.eval (Point.environment point) *
        ((density.eval (Point.environment point) / data.form.matrix.a) *
          (pointConnection.coefficients.get 1).a) =
      data.form.matrix.a * (pointConnection.lowered.get 1).a -
        data.form.matrix.b * (pointConnection.lowered.get 0).a
    exact scaledLoweredCross _ _ _ _ _ _ _ _ data.positive.1.ne'
      (by simpa only [mul_one] using square) first second
  · have first := congrArg Matrix.c firstLowered
    have second := congrArg Matrix.c secondLowered
    dsimp only [Matrix.add, Matrix.scalarScale] at first second
    rewrite [data.form.symmetric] at second
    rewrite [scaled.forms_eval (differential := differential), differential.forms_eq]
    change data.form.matrix.a * density.eval (Point.environment point) *
        ((density.eval (Point.environment point) / data.form.matrix.a) *
          (pointConnection.coefficients.get 1).c) =
      data.form.matrix.a * (pointConnection.lowered.get 1).c -
        data.form.matrix.b * (pointConnection.lowered.get 0).c
    exact scaledLoweredCross _ _ _ _ _ _ _ _ data.positive.1.ne'
      (by simpa only [mul_one] using square) first second

include differential in
/-- The first scaled connection coefficient clears to the actual first metric partials.

The unit-parameter density and original first coefficient clear the same
retained scaled form. The right side reads only the original metric and its
first derivative matrices, without constructing an inverse expression bank.
-/
theorem first_form_metric_cross
    (unitFactor : Field.DeterminantFactor.Factorization metric 1 density)
    (scaled : Scaled curvature unitFactor)
    (densityDefined : density.Defined (Point.environment point)) :
    (data.form.matrix.a * density.eval (Point.environment point) *
        (scaled.forms.get 0).eval (Point.environment point)) * 2 =
      data.form.matrix.a * (2 * (data.first.get 0).b - (data.first.get 1).a) -
        data.form.matrix.b * (data.first.get 0).a := by
  have cross := scaled.forms_lowered_cross (differential := differential) unitFactor densityDefined 0
  change data.form.matrix.a * density.eval (Point.environment point) *
      (scaled.forms.get 0).eval (Point.environment point) =
    data.form.matrix.a * (pointConnection.lowered.get 1).a -
      data.form.matrix.b * (pointConnection.lowered.get 0).a at cross
  calc
    _ = (data.form.matrix.a * (pointConnection.lowered.get 1).a -
      data.form.matrix.b * (pointConnection.lowered.get 0).a) * 2 := congrArg (fun value => value * 2) cross
    _ = data.form.matrix.a * ((pointConnection.lowered.get 1).a * 2) -
        data.form.matrix.b * ((pointConnection.lowered.get 0).a * 2) := by ring1
    _ = _ := by
      rewrite [pointConnection.lowered_eq 1, pointConnection.lowered_eq 0]
      change data.form.matrix.a * (((2 * (data.first.get 0).b - (data.first.get 1).a) / 2) * 2) -
        data.form.matrix.b * (((data.first.get 0).a / 2) * 2) = _
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0),
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
      rfl

include differential in
/-- The second scaled connection coefficient clears to its original first metric partials. -/
theorem second_form_metric_cross
    (unitFactor : Field.DeterminantFactor.Factorization metric 1 density)
    (scaled : Scaled curvature unitFactor)
    (densityDefined : density.Defined (Point.environment point)) :
    (data.form.matrix.a * density.eval (Point.environment point) *
        (scaled.forms.get 1).eval (Point.environment point)) * 2 =
      data.form.matrix.a * (data.first.get 0).d - data.form.matrix.b * (data.first.get 1).a := by
  have cross := scaled.forms_lowered_cross (differential := differential) unitFactor densityDefined 1
  change data.form.matrix.a * density.eval (Point.environment point) *
      (scaled.forms.get 1).eval (Point.environment point) =
    data.form.matrix.a * (pointConnection.lowered.get 1).c -
      data.form.matrix.b * (pointConnection.lowered.get 0).c at cross
  calc
    _ = (data.form.matrix.a * (pointConnection.lowered.get 1).c -
      data.form.matrix.b * (pointConnection.lowered.get 0).c) * 2 := congrArg (fun value => value * 2) cross
    _ = data.form.matrix.a * ((pointConnection.lowered.get 1).c * 2) -
        data.form.matrix.b * ((pointConnection.lowered.get 0).c * 2) := by ring1
    _ = _ := by
      rewrite [pointConnection.lowered_eq 1, pointConnection.lowered_eq 0]
      change data.form.matrix.a * (((data.first.get 0).d / 2) * 2) -
        data.form.matrix.b * (((data.first.get 1).a / 2) * 2) = _
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0),
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)]
      rfl

include differential in
/-- The actual retained scaled coefficient vanishes when its original numeric metric has zero first variation.

The same differentiated connection supplies its original form cache. Its
metric-compatibility uniqueness law gives the zero form; the supplied
density and original scaled coefficient are retained throughout.
-/
theorem forms_zero_of_first (scaled : Scaled curvature factor)
    (first : ∀ index, data.first.get index = ⟨0, 0, 0, 0⟩) (direction : Fin 2) :
    (scaled.forms.get direction).eval (Point.environment point) = 0 := by
  rewrite [scaled.forms_eval (differential := differential)]
  have zero : differential.forms.get direction = ⟨0, 0, 0, 0⟩ :=
    (differential.forms_eq direction).trans (pointConnection.forms_zero_of_first first direction)
  rewrite [zero]
  change _ * (0 : Rational) = 0
  ring1

/-- Each actual retained scaled partial reads its quotient and product variations of the same original caches. -/
theorem derivatives_eval (scaled : Scaled curvature factor)
    (densityDefined : density.Defined (Point.environment point)) (direction formIndex : Fin 2) :
    ((scaled.derivatives.get direction).get formIndex).eval (Point.environment point) =
      (((density.derivative direction).eval (Point.environment point) * data.form.matrix.a -
        density.eval (Point.environment point) * (data.first.get direction).a) /
          (data.form.matrix.a * data.form.matrix.a)) * (differential.forms.get formIndex).c +
      (density.eval (Point.environment point) / data.form.matrix.a) *
        (differential.formDerivative direction formIndex).c := by
  rewrite [scaled.derivatives_eq, scaled.forms_eq,
    RationalFunction.derivative_eval_mul _ _ _ _ (scaled.ratio_defined point admitted densityDefined)
      (curvature.forms_defined point admitted formIndex).2.2.1,
    scaled.ratio_eval, formCoefficient (differential := differential) formIndex,
    Curvature.Expressions.form_derivative_c_eval (curvature := curvature)
      (differential := differential) direction formIndex,
    scaled.ratio_eq, RationalFunction.derivative_eval_div _ _ _ _ densityDefined
      admitted.1.1 admitted.2.1.ne', firstCoefficient (data := data),
    firstCoefficientDerivative (data := data) direction]
  rfl

/-- The actual scaled curvature expression reads the retained Gaussian scalar times its same supplied density. -/
theorem curvature_eval (scaled : Scaled curvature factor) (pointCurvature : Curvature differential) :
    scaled.curvatureCoefficient.eval (Point.environment point) =
      pointCurvature.gaussian * density.eval (Point.environment point) := by
  rewrite [scaled.curvatureCoefficient_eq, RationalFunction.eval_mul, curvature.gaussian_eval pointCurvature]
  rfl

/-- The original supplied density derivative reads its retained density times the actual connection trace.

The original determinant-factor certificate differentiates its same density
square. The genuine connection determinant law then gives the trace formula,
with cancellation using genuine density definedness, the admitted positive
determinant and the same positive parameter witness.
-/
theorem density_derivative (factor : Field.DeterminantFactor.Factorization metric parameter density)
    {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) (pointConnection : Connection data)
    (densityDefined : density.Defined (Point.environment point))
    (direction : Fin 2) :
    (density.derivative direction).eval (Point.environment point) = density.eval (Point.environment point) *
      (Connection.formMatrix (pointConnection.coefficients.get 0)
        (pointConnection.coefficients.get 1) direction).trace := by
  have densityNonzero := factor.density_ne_zero point admitted densityDefined
  have parameterNonzero := factor.parameter_positive.ne'
  have nonzero : 2 * density.eval (Point.environment point) * parameter ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct
      (Fraction.Field.mul_ne_zero_direct (show (2 : Rational) ≠ 0 by decide) densityNonzero) parameterNonzero
  have determinant := factor.eval point admitted densityDefined
  rewrite [← data.form_eq] at determinant
  have derivative := (factor.derivative_eval point admitted densityDefined direction).symm.trans
    ((data.determinant_derivative direction).trans (pointConnection.determinant_derivative direction))
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = 2 * density.eval (Point.environment point) *
        (density.derivative direction).eval (Point.environment point) * parameter := by ring1
    _ = _ := derivative
    _ = _ := by rewrite [determinant]; ring1

private theorem quotientVariation (a b lambda lambdaDerivative aDerivative first lower last : Rational)
    (nonzero : a ≠ 0) (densityVariation : lambdaDerivative = lambda * (first + last))
    (metricVariation : aDerivative = 2 * (a * first + b * lower)) :
    (lambdaDerivative * a - lambda * aDerivative) / (a * a) =
      (lambda / a) * (last - first - 2 * (b / a) * lower) := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  calc
    _ = lambdaDerivative * a - lambda * aDerivative :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
    _ = ((lambda / a) * a) * ((last - first) * a - 2 * ((b / a) * a) * lower) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, densityVariation, metricVariation]
      ring1
    _ = _ := by ring1

/-- Each actual scaled connection partial reads its density ratio and constructed metric-compatible trace. -/
theorem derivatives_formula (scaled : Scaled curvature factor)
    (densityDefined : density.Defined (Point.environment point)) (direction formIndex : Fin 2) :
    ((scaled.derivatives.get direction).get formIndex).eval (Point.environment point) =
      (density.eval (Point.environment point) / data.form.matrix.a) *
        ((differential.forms.get direction).d - (differential.forms.get direction).a -
          2 * (data.form.matrix.b / data.form.matrix.a) * (differential.forms.get direction).c) *
            (differential.forms.get formIndex).c +
      (density.eval (Point.environment point) / data.form.matrix.a) *
        (differential.formDerivative direction formIndex).c := by
  have densityVariation := density_derivative factor data pointConnection densityDefined direction
  rewrite [← differential.forms_eq direction] at densityVariation
  dsimp only [Matrix.trace] at densityVariation
  have metricVariation := congrArg Matrix.a (differential.metric_compatibility direction)
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at metricVariation
  rewrite [data.form.symmetric] at metricVariation
  have metricVariation' : (data.first.get direction).a = 2 *
      (data.form.matrix.a * (differential.forms.get direction).a +
        data.form.matrix.b * (differential.forms.get direction).c) := metricVariation.trans (by ring1)
  rewrite [scaled.derivatives_eval (differential := differential) densityDefined direction formIndex,
    quotientVariation _ _ _ _ _ _ _ _ data.positive.1.ne' densityVariation metricVariation']
  rfl

/-- The exterior derivative of the actual scaled connection equals minus the same retained rational curvature density.

The supplied determinant coefficient certificate derives the density partials.
Constructed metric compatibility cancels the scaled ratio's extra product terms
against the original connection commutator. The actual curvature matrix's
sectional law then gives the same original Gaussian expression times density.
-/
theorem exterior_identity (scaled : Scaled curvature factor)
    (densityDefined : density.Defined (Point.environment point))
    (pointCurvature : Curvature differential) :
    ((scaled.derivatives.get 0).get 1).eval (Point.environment point) -
      ((scaled.derivatives.get 1).get 0).eval (Point.environment point) =
        -scaled.curvatureCoefficient.eval (Point.environment point) := by
  have matrix := congrArg Matrix.c pointCurvature.matrix_eq
  have sectional := congrArg Matrix.c pointCurvature.matrix_sectional
  dsimp only [Matrix.scalarScale] at sectional
  rewrite [scaled.derivatives_formula (differential := differential) densityDefined 0 1,
    scaled.derivatives_formula (differential := differential) densityDefined 1 0]
  calc
    _ = (density.eval (Point.environment point) / data.form.matrix.a) * pointCurvature.matrix.c := by
      rewrite [matrix]
      dsimp only [Curvature.matrixFormula, Matrix.add, Matrix.sub, Matrix.mul]
      ring1
    _ = -pointCurvature.gaussian * density.eval (Point.environment point) := by
      rewrite [sectional]
      calc
        _ = -pointCurvature.gaussian *
          ((density.eval (Point.environment point) / data.form.matrix.a) * data.form.matrix.a) := by ring1
        _ = _ := congrArg (fun scalar => -pointCurvature.gaussian * scalar)
          (Fraction.Field.div_mul_cancel_of_ne _ _ data.positive.1.ne')
    _ = _ := by rewrite [scaled.curvature_eval pointCurvature]; ring1

/-- The retained exterior coefficient reads minus the original Gaussian expression times its supplied density. -/
theorem exterior_eval (scaled : Scaled curvature factor)
    (densityDefined : density.Defined (Point.environment point))
    (pointCurvature : Curvature differential) :
    scaled.exteriorCoefficient.eval (Point.environment point) =
      -scaled.curvatureCoefficient.eval (Point.environment point) := by
  rewrite [scaled.exteriorCoefficient_eq, RationalFunction.eval_sub _ _ _
    (scaled.derivatives_defined point admitted densityDefined 0 1)
    (scaled.derivatives_defined point admitted densityDefined 1 0)]
  exact scaled.exterior_identity densityDefined pointCurvature

section Identity

/-- Two same-point scaled forms retain their coefficients when their actual first metric banks agree. -/
theorem value_eq_of_first
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    {firstExpressions : Expressions firstMetric firstPartials}
    {lastExpressions : Expressions lastMetric lastPartials}
    {firstRetained : firstData.expressions = firstPartials}
    {lastRetained : lastData.expressions = lastPartials}
    {firstConnection : Connection firstData} {lastConnection : Connection lastData}
    (firstDifferential : Differential firstExpressions firstData firstRetained firstConnection)
    (lastDifferential : Differential lastExpressions lastData lastRetained lastConnection)
    {firstCurvature : Curvature.Expressions firstExpressions}
    {lastCurvature : Curvature.Expressions lastExpressions}
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    {firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity}
    {lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity}
    (firstScaled : Scaled firstCurvature firstFactor) (lastScaled : Scaled lastCurvature lastFactor)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (density : firstDensity.eval (Point.environment point) = lastDensity.eval (Point.environment point))
    (velocity : Point Rational) :
    RationalForm.value firstScaled.forms point velocity = RationalForm.value lastScaled.forms point velocity := by
  let dx := Connection.formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 0
  let dy := Connection.formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 1
  have compatibility (direction : Fin 2) : lastData.first.get direction = Matrix.add
      (Matrix.mul (Connection.formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction).transpose lastData.form.matrix)
      (Matrix.mul lastData.form.matrix (Connection.formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction)) := by
    have actual := firstConnection.form_metric_compatibility direction
    rewrite [first direction, form] at actual
    exact actual
  have compatible := lastConnection.forms_eq_of_compatible dx dy
    (firstConnection.torsion_free 0).symm (firstConnection.torsion_free 1).symm
    (compatibility 0) (compatibility 1)
  have coefficients (direction : Fin 2) : firstDifferential.forms.get direction =
      lastDifferential.forms.get direction := by
    have cases : direction = 0 ∨ direction = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction
    rcases cases with rfl | rfl
    · exact (firstDifferential.forms_eq 0).trans (compatible.1.symm.trans (lastDifferential.forms_eq 0).symm)
    · exact (firstDifferential.forms_eq 1).trans (compatible.2.symm.trans (lastDifferential.forms_eq 1).symm)
  have scaled (direction : Fin 2) : (firstScaled.forms.get direction).eval (Point.environment point) =
      (lastScaled.forms.get direction).eval (Point.environment point) := by
    rewrite [firstScaled.forms_eval (differential := firstDifferential),
      lastScaled.forms_eval (differential := lastDifferential), density, form, coefficients direction]
    rfl
  dsimp only [RationalForm.value]
  rewrite [scaled 0, scaled 1]
  rfl

/-- Finite coefficient identities identify independent retained scaled connection readings.

The original metric expressions may have different numerator and denominator
owners. Their three cross-product certificates determine the actual first
jets on both genuine domains. Equal positive-parameter factorizations and
positive local densities then determine the same scale without a supplied
connection-form or source-output equality.
-/
theorem value_eq_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    {firstExpressions : Expressions firstMetric firstPartials}
    {lastExpressions : Expressions lastMetric lastPartials}
    {firstRetained : firstData.expressions = firstPartials}
    {lastRetained : lastData.expressions = lastPartials}
    {firstConnection : Connection firstData} {lastConnection : Connection lastData}
    (firstDifferential : Differential firstExpressions firstData firstRetained firstConnection)
    (lastDifferential : Differential lastExpressions lastData lastRetained lastConnection)
    {firstCurvature : Curvature.Expressions firstExpressions}
    {lastCurvature : Curvature.Expressions lastExpressions}
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    {firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity}
    {lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity}
    (firstScaled : Scaled firstCurvature firstFactor) (lastScaled : Scaled lastCurvature lastFactor)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point)) (velocity : Point Rational) :
    RationalForm.value firstScaled.forms point velocity = RationalForm.value lastScaled.forms point velocity := by
  have metric : firstMetric.formAt point = lastMetric.formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.eval _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have form : firstData.form = lastData.form := firstData.form_eq.trans (metric.trans lastData.form_eq.symm)
  have first (direction : Fin 2) : firstData.first.get direction = lastData.first.get direction := by
    apply (firstData.first_original direction).trans
    apply Eq.trans _ (lastData.first_original direction).symm
    exact Matrix.ext (xx.derivative_eval direction _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.derivative_eval direction _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have determinant := (firstFactor.eval point firstAdmission firstDefined).symm.trans
    ((congrArg Gram.determinant metric).trans (lastFactor.eval point lastAdmission lastDefined))
  have squares : firstDensity.eval (Point.environment point) * firstDensity.eval (Point.environment point) =
      lastDensity.eval (Point.environment point) * lastDensity.eval (Point.environment point) :=
    Fraction.Field.mul_right_cancel_of_ne firstFactor.parameter_positive.ne' determinant
  have positive := Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive lastPositive.le
  have density : firstDensity.eval (Point.environment point) = lastDensity.eval (Point.environment point) := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = firstDensity.eval (Point.environment point) * firstDensity.eval (Point.environment point) +
          firstDensity.eval (Point.environment point) * lastDensity.eval (Point.environment point) := by ring1
      _ = _ := by rewrite [squares]; ring1
  exact value_eq_of_first firstDifferential lastDifferential firstScaled lastScaled form first density velocity

/-- Original metric identities identify retained Gaussian-density coefficients at the same admitted point.

Both complete metric, connection and curvature chains remain original
inputs. Their actual ordered second jets determine Gaussian curvature,
while the same positive parameter and two positive defined determinant
densities determine the scale. No source, integral or output relation is
supplied, and no metric or curvature cache is reconstructed.
-/
theorem curvature_eq_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    {firstExpressions : Expressions firstMetric firstPartials}
    {lastExpressions : Expressions lastMetric lastPartials}
    {firstRetained : firstData.expressions = firstPartials}
    {lastRetained : lastData.expressions = lastPartials}
    {firstConnection : Connection firstData} {lastConnection : Connection lastData}
    {firstDifferential : Differential firstExpressions firstData firstRetained firstConnection}
    {lastDifferential : Differential lastExpressions lastData lastRetained lastConnection}
    {firstCurvature : Curvature.Expressions firstExpressions}
    {lastCurvature : Curvature.Expressions lastExpressions}
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    {firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity}
    {lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity}
    (firstScaled : Scaled firstCurvature firstFactor) (lastScaled : Scaled lastCurvature lastFactor)
    (firstPointCurvature : Curvature firstDifferential) (lastPointCurvature : Curvature lastDifferential)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point)) :
    firstScaled.curvatureCoefficient.eval (Point.environment point) =
      lastScaled.curvatureCoefficient.eval (Point.environment point) := by
  have gaussian := Curvature.gaussian_eq_of_identities firstPointCurvature lastPointCurvature xx xy yy
  have metric : firstMetric.formAt point = lastMetric.formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.eval _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have determinant := (firstFactor.eval point firstAdmission firstDefined).symm.trans
    ((congrArg Gram.determinant metric).trans (lastFactor.eval point lastAdmission lastDefined))
  have squares : firstDensity.eval (Point.environment point) * firstDensity.eval (Point.environment point) =
      lastDensity.eval (Point.environment point) * lastDensity.eval (Point.environment point) :=
    Fraction.Field.mul_right_cancel_of_ne firstFactor.parameter_positive.ne' determinant
  have positive := Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive lastPositive.le
  have density : firstDensity.eval (Point.environment point) = lastDensity.eval (Point.environment point) := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = firstDensity.eval (Point.environment point) * firstDensity.eval (Point.environment point) +
          firstDensity.eval (Point.environment point) * lastDensity.eval (Point.environment point) := by ring1
      _ = _ := by rewrite [squares]; ring1
  rewrite [firstScaled.curvature_eval firstPointCurvature, lastScaled.curvature_eval lastPointCurvature,
    gaussian, density]
  rfl

end Identity

end Scaled

end Purelib.Geometry.Plane.Metric.Connection

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {partials : Field.Expressions metric}
  {connection : Expressions metric partials} {curvature : Curvature.Expressions connection}
  {parameter : Rational} {density : RationalFunction 2}
  {factor : Field.DeterminantFactor.Factorization metric parameter density}
  {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
  {pointConnection : Connection data} {differential : Differential connection data retained pointConnection}

include differential in
/-- The actual scaled connection form contracts the same retained numeric connection along every supplied velocity.

The density ratio, original metric point and differentiated connection
remain the exact operands. Both original coordinate-form readbacks derive
the scalar contraction without constructing another metric, frame or jet.
-/
theorem forms_value (scaled : Scaled curvature factor) (velocity : Point Rational) :
    RationalForm.value scaled.forms point velocity =
      (density.eval (Point.environment point) / data.form.matrix.a) * (pointConnection.along velocity).c := by
  dsimp only [RationalForm.value]
  rewrite [scaled.forms_eval (differential := differential) 0,
    scaled.forms_eval (differential := differential) 1,
    differential.forms_eq 0, differential.forms_eq 1]
  dsimp only [Connection.along, Matrix.add, Matrix.scalarScale]
  ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {metric : Field} {partials : Field.Expressions metric} {connection : Expressions metric partials}
  {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
  {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- Transport only a genuine equal parameter index of the same original complete scaled coefficient cache.

The original factorization proof changes by equality transport. Every
retained ratio, form, derivative and curvature expression stays the same
value; no coefficient table or metric construction is repeated.
-/
def castParameter (scaled : Scaled curvature factor) {target : Rational} (same : parameter = target) :
    Scaled curvature (Eq.mp (congrArg (fun value => Field.DeterminantFactor.Factorization metric value density) same)
      factor) := by
  cases same
  exact scaled

/-- Equal-parameter transport retains the complete original scaled cache. -/
theorem castParameter_original (scaled : Scaled curvature factor) {target : Rational} (same : parameter = target) :
    HEq (scaled.castParameter same) scaled := by
  cases same
  rfl

/-- Equal-parameter transport reads the same original connection-form cache. -/
theorem castParameter_forms (scaled : Scaled curvature factor) {target : Rational}
    (same : parameter = target) : (scaled.castParameter same).forms = scaled.forms := by
  cases same
  rfl

/-- Equal-parameter transport reads the same original curvature coefficient expression. -/
theorem castParameter_curvatureCoefficient (scaled : Scaled curvature factor) {target : Rational}
    (same : parameter = target) : (scaled.castParameter same).curvatureCoefficient = scaled.curvatureCoefficient := by
  cases same
  rfl

end Purelib.Geometry.Plane.Metric.Connection.Scaled

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- A genuine parameter conversion rescales original Gaussian-density readings of the same metric.

Actual coefficient identities compare the two retained curvature chains.
Their positive determinant densities and displayed parameter conversion
supply the scalar factor; no programme, output or integral equality is a
premise, and both original expression and value caches remain unchanged.
-/
theorem curvature_scale_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    {firstExpressions : Expressions firstMetric firstPartials}
    {lastExpressions : Expressions lastMetric lastPartials}
    {firstRetained : firstData.expressions = firstPartials}
    {lastRetained : lastData.expressions = lastPartials}
    {firstConnection : Connection firstData} {lastConnection : Connection lastData}
    {firstDifferential : Differential firstExpressions firstData firstRetained firstConnection}
    {lastDifferential : Differential lastExpressions lastData lastRetained lastConnection}
    {firstCurvature : Curvature.Expressions firstExpressions}
    {lastCurvature : Curvature.Expressions lastExpressions}
    {firstParameter lastParameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    {firstFactor : Field.DeterminantFactor.Factorization firstMetric firstParameter firstDensity}
    {lastFactor : Field.DeterminantFactor.Factorization lastMetric lastParameter lastDensity}
    (firstScaled : Scaled firstCurvature firstFactor) (lastScaled : Scaled lastCurvature lastFactor)
    (multiplier : Rational) (multiplierPositive : 0 < multiplier)
    (parameterEquation : firstParameter = multiplier * multiplier * lastParameter)
    (firstPointCurvature : Curvature firstDifferential) (lastPointCurvature : Curvature lastDifferential)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point)) :
    lastScaled.curvatureCoefficient.eval (Point.environment point) =
      multiplier * firstScaled.curvatureCoefficient.eval (Point.environment point) := by
  have gaussian := Curvature.gaussian_eq_of_identities firstPointCurvature lastPointCurvature xx xy yy
  have metric : firstMetric.formAt point = lastMetric.formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.eval _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have density := Field.DeterminantFactor.Factorization.density_scale_of_determinant firstFactor lastFactor
    multiplier multiplierPositive parameterEquation point firstAdmission lastAdmission firstDefined lastDefined
    firstPositive lastPositive (congrArg Gram.determinant metric)
  rewrite [firstScaled.curvature_eval firstPointCurvature, lastScaled.curvature_eval lastPointCurvature,
    gaussian, density]
  ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {metric : Field} {partials : Field.Expressions metric} {connection : Expressions metric partials}
  {curvature : Curvature.Expressions connection} {firstParameter lastParameter : Rational}
  {firstDensity lastDensity : RationalFunction 2}
  {firstFactor : Field.DeterminantFactor.Factorization metric firstParameter firstDensity}
  {lastFactor : Field.DeterminantFactor.Factorization metric lastParameter lastDensity}

/-- The same original Gaussian expression reads the genuine cached density product in the new units. -/
theorem curvature_scale_of_density (first : Scaled curvature firstFactor) (last : Scaled curvature lastFactor)
    (multiplier : Rational)
    (density : lastDensity = RationalFunction.mul (RationalFunction.constant multiplier) firstDensity)
    (environment : Fin 2 → Rational) :
    last.curvatureCoefficient.eval environment = multiplier * first.curvatureCoefficient.eval environment := by
  rewrite [first.curvatureCoefficient_eq, last.curvatureCoefficient_eq, density,
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_constant]
  ring1

/-- The same original formal connection bank gives actual scaled one-form values on its genuine metric domain.

Both retained Scaled caches use the same metric, connection and curvature
parents. Their literal density product and original ratio/form equations
derive the scalar coefficient at every signed or zero velocity. No numeric
connection cache, desired form identity or source output is reconstructed
or assumed.
-/
theorem value_scale_of_density (first : Scaled curvature firstFactor) (last : Scaled curvature lastFactor)
    (multiplier : Rational)
    (density : lastDensity = RationalFunction.mul (RationalFunction.constant multiplier) firstDensity)
    (point : Point Rational) (admitted : metric.Admitted point) (velocity : Point Rational) :
    RationalForm.value last.forms point velocity = multiplier * RationalForm.value first.forms point velocity := by
  have coefficients (direction : Fin 2) : (last.forms.get direction).eval (Point.environment point) =
      multiplier * (first.forms.get direction).eval (Point.environment point) := by
    rewrite [first.forms_eq direction, last.forms_eq direction, RationalFunction.eval_mul,
      RationalFunction.eval_mul, first.ratio_eq, last.ratio_eq,
      RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne',
      RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne',
      density, RationalFunction.eval_mul, RationalFunction.eval_constant]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  dsimp only [RationalForm.value]
  rewrite [coefficients 0, coefficients 1]
  ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled

end
