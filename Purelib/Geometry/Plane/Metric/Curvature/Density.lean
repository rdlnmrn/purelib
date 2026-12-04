module

public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational density forms and their genuine exterior defect

The same original connection forms may be multiplied by an arbitrary
retained rational density over the first metric coefficient. Supplied
ratio, coefficient and partial caches retain their actual constructor
equations. Metric compatibility and the original curvature identify their
exterior error through the true coordinate density-derivative defects;
no determinant factor or exterior equality is assumed.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data renaming Vector → VectorData

variable {metric : Field} {partials : Field.Expressions metric}
variable {connection : Connection.Expressions metric partials} (original : Expressions connection)
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {pointConnection : Connection data}
variable (differential : Connection.Differential connection data retained pointConnection)

/-- The formal determinant derivative reads the same original Levi–Civita trace on its genuine positive domain. -/
theorem trace_eq_determinant (direction : Fin 2) :
    (differential.forms.get direction).trace =
      (metric.determinant.derivative direction).eval (Point.environment point) /
        (2 * data.form.determinant) := by
  have derivative := (data.determinant_derivative direction).trans
    (pointConnection.determinant_derivative direction)
  rewrite [← differential.forms_eq direction] at derivative
  rewrite [derivative]
  symm
  have denominator : 2 * data.form.determinant ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct (by decide) data.positive.2.ne'
  calc
    _ = ((differential.forms.get direction).trace * (2 * data.form.determinant)) /
        (2 * data.form.determinant) := congrArg (fun value : Rational => value / (2 * data.form.determinant))
          (by ring1)
    _ = _ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      rewrite [Fraction.Field.mul_assoc, Fraction.Field.mul_inv_cancel _ denominator]
      ring1

/-- A retained density coefficient reads its original ratio times the same actual pointwise connection entry. -/
theorem coefficient_eval (density ratio form : RationalFunction 2)
    (ratio_eq : ratio = RationalFunction.div density metric.xx) (formIndex : Fin 2)
    (form_eq : form = RationalFunction.mul ratio (original.forms.get formIndex).c) :
    form.eval (Point.environment point) =
      (density.eval (Point.environment point) / data.form.matrix.a) * (differential.forms.get formIndex).c := by
  have coefficient := congrArg Matrix.c (original.forms_eval differential formIndex)
  change (original.forms.get formIndex).c.eval (Point.environment point) =
    (differential.forms.get formIndex).c at coefficient
  have first := congrArg (fun gram : Gram Rational => gram.matrix.a) data.form_eq.symm
  change metric.xx.eval (Point.environment point) = data.form.matrix.a at first
  rewrite [form_eq, RationalFunction.eval_mul, ratio_eq,
    RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne', coefficient, first]
  rfl

/-- The same retained coefficient and derivative tables give the genuine product and quotient derivative. -/
theorem coefficient_derivative_eval (density ratio form formPartial : RationalFunction 2)
    (ratio_eq : ratio = RationalFunction.div density metric.xx) (direction formIndex : Fin 2)
    (form_eq : form = RationalFunction.mul ratio (original.forms.get formIndex).c)
    (partial_eq : formPartial = form.derivative direction)
    (densityDefined : density.Defined (Point.environment point)) :
    formPartial.eval (Point.environment point) =
      (((density.derivative direction).eval (Point.environment point) * data.form.matrix.a -
        density.eval (Point.environment point) * (data.first.get direction).a) /
          (data.form.matrix.a * data.form.matrix.a)) * (differential.forms.get formIndex).c +
      (density.eval (Point.environment point) / data.form.matrix.a) *
        (differential.formDerivative direction formIndex).c := by
  have ratioDefined : ratio.Defined (Point.environment point) := by
    rewrite [ratio_eq]
    exact RationalFunction.defined_div _ _ _ densityDefined admitted.2.1.ne'
  have coefficient := congrArg Matrix.c (original.forms_eval differential formIndex)
  change (original.forms.get formIndex).c.eval (Point.environment point) =
    (differential.forms.get formIndex).c at coefficient
  have first := congrArg (fun gram : Gram Rational => gram.matrix.a) data.form_eq.symm
  change metric.xx.eval (Point.environment point) = data.form.matrix.a at first
  have firstDerivative := (congrArg Matrix.a (data.first_original direction)).symm
  change (metric.xx.derivative direction).eval (Point.environment point) =
    (data.first.get direction).a at firstDerivative
  rewrite [partial_eq, form_eq, RationalFunction.derivative_eval_mul _ _ _ _ ratioDefined
    (original.forms_defined point admitted formIndex).2.2.1,
    ratio_eq, RationalFunction.derivative_eval_div _ _ _ _ densityDefined admitted.1.1 admitted.2.1.ne',
    RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne', first, firstDerivative,
    coefficient, form_derivative_c_eval (curvature := original) (differential := differential) direction formIndex]
  rfl

/-- The genuine one-form contraction reads the same supplied density and original connection coefficients. -/
theorem value (density ratio : RationalFunction 2) (forms : VectorData (RationalFunction 2) 2)
    (ratio_eq : ratio = RationalFunction.div density metric.xx)
    (forms_eq : ∀ direction, forms.get direction = RationalFunction.mul ratio (original.forms.get direction).c)
    (velocity : Point Rational) :
    RationalForm.value forms point velocity =
      (density.eval (Point.environment point) / data.form.matrix.a) *
        (velocity.x * (differential.forms.get 0).c + velocity.y * (differential.forms.get 1).c) := by
  dsimp only [RationalForm.value]
  rewrite [coefficient_eval original differential density ratio _ ratio_eq 0 (forms_eq 0),
    coefficient_eval original differential density ratio _ ratio_eq 1 (forms_eq 1)]
  ring1

/-- Product and quotient derivatives separate a retained density from an arbitrary connection trace. -/
private theorem densityJet_identity (density densityPartial coefficient coefficientPartial a aPartial trace : Rational)
    (nonzero : a ≠ 0) :
    ((densityPartial * a - density * aPartial) / (a * a)) * coefficient +
      (density / a) * coefficientPartial =
        density * ((coefficientPartial * a - coefficient * aPartial) / (a * a) +
          trace * (coefficient / a)) + (densityPartial - density * trace) * (coefficient / a) := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  calc
    _ = (((densityPartial * a - density * aPartial) / (a * a)) * (a * a)) * coefficient +
        ((density / a) * a) * coefficientPartial * a := by ring1
    _ = (densityPartial * a - density * aPartial) * coefficient + density * coefficientPartial * a := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero),
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl
    _ = density * (((coefficientPartial * a - coefficient * aPartial) / (a * a)) * (a * a)) +
        (density * trace + (densityPartial - density * trace)) * ((coefficient / a) * a) * a := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero),
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1
    _ = _ := by ring1

/-- An actual density-form partial splits into the compatible normalized connection jet and its trace defect.

The normalized coefficient and its partial remain supplied original rational
caches with their defining equations. The identity uses the actual metric,
connection and derivative values, without differentiating a numerical bracket
or assuming that the supplied density is an exact determinant square root.
-/
theorem coefficient_derivative_jet (density ratio form formPartial normalized normalizedPartial : RationalFunction 2)
    (ratio_eq : ratio = RationalFunction.div density metric.xx) (direction formIndex : Fin 2)
    (form_eq : form = RationalFunction.mul ratio (original.forms.get formIndex).c)
    (partial_eq : formPartial = form.derivative direction)
    (normalized_eq : normalized = RationalFunction.div (original.forms.get formIndex).c metric.xx)
    (normalizedPartial_eq : normalizedPartial = normalized.derivative direction)
    (densityDefined : density.Defined (Point.environment point)) :
    formPartial.eval (Point.environment point) =
      density.eval (Point.environment point) *
        (normalizedPartial.eval (Point.environment point) +
          (differential.forms.get direction).trace * normalized.eval (Point.environment point)) +
      ((density.derivative direction).eval (Point.environment point) -
        density.eval (Point.environment point) * (differential.forms.get direction).trace) *
          normalized.eval (Point.environment point) := by
  have coefficient := congrArg Matrix.c (original.forms_eval differential formIndex)
  change (original.forms.get formIndex).c.eval (Point.environment point) =
    (differential.forms.get formIndex).c at coefficient
  have first := congrArg (fun gram : Gram Rational => gram.matrix.a) data.form_eq.symm
  change metric.xx.eval (Point.environment point) = data.form.matrix.a at first
  have firstDerivative := (congrArg Matrix.a (data.first_original direction)).symm
  change (metric.xx.derivative direction).eval (Point.environment point) =
    (data.first.get direction).a at firstDerivative
  rewrite [coefficient_derivative_eval original differential density ratio form formPartial ratio_eq
    direction formIndex form_eq partial_eq densityDefined, normalizedPartial_eq, normalized_eq,
    RationalFunction.derivative_eval_div _ _ _ _
      (original.forms_defined point admitted formIndex).2.2.1 admitted.1.1 admitted.2.1.ne',
    RationalFunction.eval_div _ _ _ admitted.1.1 admitted.2.1.ne', coefficient, first, firstDerivative,
    form_derivative_c_eval (curvature := original) (differential := differential) direction formIndex]
  exact densityJet_identity _ _ _ _ _ _ _ data.positive.1.ne'

/-- Arbitrary density variation separates into its actual connection-trace part and derivative defect. -/
private theorem quotientDefect (a b density densityPartial aPartial first lower last : Rational)
    (nonzero : a ≠ 0) (metricVariation : aPartial = 2 * (a * first + b * lower)) :
    (densityPartial * a - density * aPartial) / (a * a) =
      (density / a) * (last - first - 2 * (b / a) * lower) +
        (densityPartial - density * (first + last)) / a := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
  calc
    _ = densityPartial * a - density * aPartial :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
    _ = ((density / a) * a) * ((last - first) * a - 2 * ((b / a) * a) * lower) +
        (((densityPartial - density * (first + last)) / a) * a) * a := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, metricVariation]
      ring1
    _ = _ := by ring1

/-- An actual density-form partial equals its compatible connection term plus the genuine density defect. -/
theorem coefficient_derivative_formula (density ratio form formPartial : RationalFunction 2)
    (ratio_eq : ratio = RationalFunction.div density metric.xx) (direction formIndex : Fin 2)
    (form_eq : form = RationalFunction.mul ratio (original.forms.get formIndex).c)
    (partial_eq : formPartial = form.derivative direction)
    (densityDefined : density.Defined (Point.environment point)) :
    formPartial.eval (Point.environment point) =
      (density.eval (Point.environment point) / data.form.matrix.a) *
        ((differential.forms.get direction).d - (differential.forms.get direction).a -
          2 * (data.form.matrix.b / data.form.matrix.a) * (differential.forms.get direction).c) *
            (differential.forms.get formIndex).c +
      (density.eval (Point.environment point) / data.form.matrix.a) *
        (differential.formDerivative direction formIndex).c +
      (((density.derivative direction).eval (Point.environment point) -
        density.eval (Point.environment point) * (differential.forms.get direction).trace) /
          data.form.matrix.a) * (differential.forms.get formIndex).c := by
  have compatibility := congrArg Matrix.a (differential.metric_compatibility direction)
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at compatibility
  rewrite [data.form.symmetric] at compatibility
  have firstVariation : (data.first.get direction).a = 2 *
      (data.form.matrix.a * (differential.forms.get direction).a +
        data.form.matrix.b * (differential.forms.get direction).c) := compatibility.trans (by ring1)
  rewrite [coefficient_derivative_eval original differential density ratio form formPartial ratio_eq
    direction formIndex form_eq partial_eq densityDefined,
    quotientDefect data.form.matrix.a data.form.matrix.b (density.eval (Point.environment point))
      ((density.derivative direction).eval (Point.environment point)) (data.first.get direction).a
      (differential.forms.get direction).a (differential.forms.get direction).c
      (differential.forms.get direction).d data.positive.1.ne' firstVariation]
  dsimp only [Matrix.trace]
  ring1

/-- The actual density-form exterior error is determined by its genuine two coordinate derivative defects.

All coefficient and partial caches consume their retained original inputs.
The identity follows from metric compatibility and the original curvature
matrix; it does not require a determinant square factor or a stipulated
Stokes, source or integral equality.
-/
theorem exterior_defect (density ratio : RationalFunction 2)
    (forms : VectorData (RationalFunction 2) 2)
    (derivatives : VectorData (VectorData (RationalFunction 2) 2) 2)
    (exterior : RationalFunction 2) (ratio_eq : ratio = RationalFunction.div density metric.xx)
    (forms_eq : ∀ index, forms.get index = RationalFunction.mul ratio (original.forms.get index).c)
    (derivatives_eq : ∀ direction index,
      (derivatives.get direction).get index = (forms.get index).derivative direction)
    (exterior_eq : exterior = RationalFunction.sub ((derivatives.get 0).get 1) ((derivatives.get 1).get 0))
    (densityDefined : density.Defined (Point.environment point)) (curvature : Curvature differential) :
    exterior.eval (Point.environment point) + curvature.gaussian * density.eval (Point.environment point) =
      (((density.derivative 0).eval (Point.environment point) -
        density.eval (Point.environment point) * (differential.forms.get 0).trace) / data.form.matrix.a) *
          (differential.forms.get 1).c -
      (((density.derivative 1).eval (Point.environment point) -
        density.eval (Point.environment point) * (differential.forms.get 1).trace) / data.form.matrix.a) *
          (differential.forms.get 0).c := by
  have ratioDefined : ratio.Defined (Point.environment point) := by
    rewrite [ratio_eq]
    exact RationalFunction.defined_div _ _ _ densityDefined admitted.2.1.ne'
  have formDefined (index : Fin 2) : (forms.get index).Defined (Point.environment point) := by
    rewrite [forms_eq index]
    exact RationalFunction.defined_mul _ _ _ ratioDefined
      (original.forms_defined point admitted index).2.2.1
  have partialDefined (direction index : Fin 2) :
      ((derivatives.get direction).get index).Defined (Point.environment point) := by
    rewrite [derivatives_eq direction index]
    exact RationalFunction.defined_derivative _ _ _ (formDefined index)
  rewrite [exterior_eq, RationalFunction.eval_sub _ _ _ (partialDefined 0 1) (partialDefined 1 0),
    coefficient_derivative_formula original differential density ratio _ _ ratio_eq 0 1
      (forms_eq 1) (derivatives_eq 0 1) densityDefined,
    coefficient_derivative_formula original differential density ratio _ _ ratio_eq 1 0
      (forms_eq 0) (derivatives_eq 1 0) densityDefined]
  have matrix := congrArg Matrix.c curvature.matrix_eq
  have sectional := congrArg Matrix.c curvature.matrix_sectional
  dsimp only [Matrix.scalarScale] at sectional
  have cancel : (density.eval (Point.environment point) / data.form.matrix.a) * data.form.matrix.a =
      density.eval (Point.environment point) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ data.positive.1.ne'
  calc
    _ = (density.eval (Point.environment point) / data.form.matrix.a) * curvature.matrix.c +
        curvature.gaussian * density.eval (Point.environment point) +
        (((density.derivative 0).eval (Point.environment point) -
          density.eval (Point.environment point) * (differential.forms.get 0).trace) / data.form.matrix.a) *
            (differential.forms.get 1).c -
        (((density.derivative 1).eval (Point.environment point) -
          density.eval (Point.environment point) * (differential.forms.get 1).trace) / data.form.matrix.a) *
            (differential.forms.get 0).c := by
      rewrite [matrix]
      dsimp only [Curvature.matrixFormula, Matrix.add, Matrix.sub, Matrix.mul]
      ring1
    _ = _ := by
      rewrite [sectional]
      have leading : (density.eval (Point.environment point) / data.form.matrix.a) *
          (curvature.gaussian * -data.form.matrix.a) +
            curvature.gaussian * density.eval (Point.environment point) = 0 := by
        calc
          _ = -curvature.gaussian *
              ((density.eval (Point.environment point) / data.form.matrix.a) * data.form.matrix.a) +
                curvature.gaussian * density.eval (Point.environment point) := by ring1
          _ = 0 := by rewrite [cancel]; ring1
      rewrite [leading]
      ring1

/-- Genuine coordinate-defect and connection-ratio bounds pay the actual rational exterior error.

The four squared bounds concern the same actual density derivative and
connection entries. Their finite product payment bounds the already
derived exterior defect; no exterior-error or integral equality is an input.
-/
theorem exterior_defect_sq_le (density ratio : RationalFunction 2)
    (forms : VectorData (RationalFunction 2) 2)
    (derivatives : VectorData (VectorData (RationalFunction 2) 2) 2)
    (exterior : RationalFunction 2) (ratio_eq : ratio = RationalFunction.div density metric.xx)
    (forms_eq : ∀ index, forms.get index = RationalFunction.mul ratio (original.forms.get index).c)
    (derivatives_eq : ∀ direction index,
      (derivatives.get direction).get index = (forms.get index).derivative direction)
    (exterior_eq : exterior = RationalFunction.sub ((derivatives.get 0).get 1) ((derivatives.get 1).get 0))
    (densityDefined : density.Defined (Point.environment point)) (curvature : Curvature differential)
    (firstDefectBound lastDefectBound firstCoefficientBound lastCoefficientBound : Rational)
    (firstDefect : ((density.derivative 0).eval (Point.environment point) -
      density.eval (Point.environment point) * (differential.forms.get 0).trace) ^ 2 ≤ firstDefectBound)
    (lastDefect : ((density.derivative 1).eval (Point.environment point) -
      density.eval (Point.environment point) * (differential.forms.get 1).trace) ^ 2 ≤ lastDefectBound)
    (firstCoefficient : ((differential.forms.get 0).c / data.form.matrix.a) ^ 2 ≤ firstCoefficientBound)
    (lastCoefficient : ((differential.forms.get 1).c / data.form.matrix.a) ^ 2 ≤ lastCoefficientBound) :
    (exterior.eval (Point.environment point) + curvature.gaussian * density.eval (Point.environment point)) ^ 2 ≤
      2 * (firstDefectBound * lastCoefficientBound + lastDefectBound * firstCoefficientBound) := by
  let first := (density.derivative 0).eval (Point.environment point) -
    density.eval (Point.environment point) * (differential.forms.get 0).trace
  let last := (density.derivative 1).eval (Point.environment point) -
    density.eval (Point.environment point) * (differential.forms.get 1).trace
  let firstRatio := (differential.forms.get 0).c / data.form.matrix.a
  let lastRatio := (differential.forms.get 1).c / data.form.matrix.a
  have firstProduct := Arithmetic.mul_le_mul_direct firstDefect lastCoefficient
    (Arithmetic.sq_nonneg_direct lastRatio) ((Arithmetic.sq_nonneg_direct first).trans firstDefect)
  have lastProduct := Arithmetic.mul_le_mul_direct lastDefect firstCoefficient
    (Arithmetic.sq_nonneg_direct firstRatio) ((Arithmetic.sq_nonneg_direct last).trans lastDefect)
  have sumBound := Arithmetic.add_le_add_direct firstProduct lastProduct
  have paid := Bounds.Square.twice_le_twice sumBound
  have sumSquare := Bounds.Square.add_sq_le_two (first * lastRatio) (-last * firstRatio)
  rewrite [exterior_defect original differential density ratio forms derivatives exterior ratio_eq forms_eq
    derivatives_eq exterior_eq densityDefined curvature]
  calc
    _ = (first * lastRatio + -last * firstRatio) ^ 2 := by
      dsimp only [first, last, firstRatio, lastRatio]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ 2 * ((first * lastRatio) ^ 2 + (-last * firstRatio) ^ 2) := sumSquare
    _ = 2 * (first ^ 2 * lastRatio ^ 2 + last ^ 2 * firstRatio ^ 2) := by ring1
    _ ≤ _ := paid

end Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
