module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Scaled connection forms from first metric partials

These expressions use the original metric and determinant density. Their
pointwise comparison with the retained connection uses the unit-parameter
factorization and the original admitted metric domain.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The cleared numerator of a scaled connection coefficient.

The two coordinate cases use the original metric expressions and their
actual first partials, without constructing the inverse or curvature banks.
-/
@[expose] def metricFormNumerator (metric : Field) (direction : Fin 2) : RationalFunction 2 :=
  let dx := metric.differentiate 0
  let dy := metric.differentiate 1
  if direction.val = 0 then
    RationalFunction.sub
      (RationalFunction.mul metric.xx
        (RationalFunction.sub (RationalFunction.mul (RationalFunction.constant 2) dx.xy) dy.xx))
      (RationalFunction.mul metric.xy dx.xx)
  else
    RationalFunction.sub (RationalFunction.mul metric.xx dx.yy) (RationalFunction.mul metric.xy dy.xx)

/-- The common clearing factor for the two first-partial form expressions. -/
@[expose] def metricFormDenominator (metric : Field) (density : RationalFunction 2) : RationalFunction 2 :=
  RationalFunction.mul (RationalFunction.mul (RationalFunction.constant 2) metric.xx) density

/-- Construct the unit-parameter form coefficients from the metric and density.

Both entries use the same original first metric coefficient and density.
Their denominator is nonzero on an admitted metric and defined factor domain.
-/
@[expose] def metricFirstForms (metric : Field) (density : RationalFunction 2) :
    Data.Vector (RationalFunction 2) 2 :=
  vectorOfFn fun direction => RationalFunction.div (metricFormNumerator metric direction)
    (metricFormDenominator metric density)

variable {metric : Field} {density : RationalFunction 2}

/-- The cleared numerator is defined wherever the original metric is defined. -/
theorem metricFormNumerator_defined (point : Point Rational) (defined : metric.Defined point)
    (direction : Fin 2) : (metricFormNumerator metric direction).Defined (Point.environment point) := by
  have dx := metric.defined_differentiate point defined 0
  have dy := metric.defined_differentiate point defined 1
  dsimp only [metricFormNumerator]
  split
  · exact RationalFunction.defined_sub _ _ _
      (RationalFunction.defined_mul _ _ _ defined.1
        (RationalFunction.defined_sub _ _ _
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) dx.2.1) dy.1))
      (RationalFunction.defined_mul _ _ _ defined.2.1 dx.1)
  · exact RationalFunction.defined_sub _ _ _
      (RationalFunction.defined_mul _ _ _ defined.1 dx.2.2)
      (RationalFunction.defined_mul _ _ _ defined.2.1 dy.1)

/-- The common factor is defined on the original metric and density domains. -/
theorem metricFormDenominator_defined (point : Point Rational) (defined : metric.Defined point)
    (densityDefined : density.Defined (Point.environment point)) :
    (metricFormDenominator metric density).Defined (Point.environment point) :=
  RationalFunction.defined_mul _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.1) densityDefined

/-- The common factor reads twice the original first metric coefficient times the same density. -/
theorem metricFormDenominator_eval (point : Point Rational) :
    (metricFormDenominator metric density).eval (Point.environment point) =
      2 * metric.xx.eval (Point.environment point) * density.eval (Point.environment point) := by
  rewrite [metricFormDenominator, RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant]
  rfl

/-- The common factor is nonzero on the original admitted unit-factor domain. -/
theorem metricFormDenominator_ne_zero (factor : Field.DeterminantFactor.Factorization metric 1 density)
    (point : Point Rational) (admitted : metric.Admitted point)
    (densityDefined : density.Defined (Point.environment point)) :
    (metricFormDenominator metric density).eval (Point.environment point) ≠ 0 := by
  rewrite [metricFormDenominator_eval]
  exact Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) admitted.2.1.ne')
    (factor.density_ne_zero point admitted densityDefined)

/-- Each first-partial form coefficient has its genuine displayed denominator domain. -/
theorem metricFirstForms_defined (factor : Field.DeterminantFactor.Factorization metric 1 density)
    (point : Point Rational) (admitted : metric.Admitted point)
    (densityDefined : density.Defined (Point.environment point)) (direction : Fin 2) :
    ((metricFirstForms metric density).get direction).Defined (Point.environment point) := by
  dsimp only [metricFirstForms]
  rewrite [vectorOfFn_apply]
  exact RationalFunction.defined_div _ _ _ (metricFormNumerator_defined point admitted.1 direction)
    (metricFormDenominator_ne_zero factor point admitted densityDefined)

/-- The cleared numerator reads the actual metric and first partials. -/
theorem metricFormNumerator_eval (point : Point Rational) (defined : metric.Defined point)
    (direction : Fin 2) :
    (metricFormNumerator metric direction).eval (Point.environment point) =
      if direction.val = 0 then
        metric.xx.eval (Point.environment point) *
          (2 * ((metric.differentiate 0).xy).eval (Point.environment point) -
            ((metric.differentiate 1).xx).eval (Point.environment point)) -
          metric.xy.eval (Point.environment point) * ((metric.differentiate 0).xx).eval (Point.environment point)
      else
        metric.xx.eval (Point.environment point) * ((metric.differentiate 0).yy).eval (Point.environment point) -
          metric.xy.eval (Point.environment point) * ((metric.differentiate 1).xx).eval (Point.environment point) := by
  have dx := metric.defined_differentiate point defined 0
  have dy := metric.defined_differentiate point defined 1
  dsimp only [metricFormNumerator]
  split
  · rewrite [RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ defined.1
        (RationalFunction.defined_sub _ _ _
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) dx.2.1) dy.1))
      (RationalFunction.defined_mul _ _ _ defined.2.1 dx.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_sub _ _ _
        (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) dx.2.1) dy.1,
      RationalFunction.eval_mul, RationalFunction.eval_constant]
    rfl
  · rewrite [RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ defined.1 dx.2.2)
      (RationalFunction.defined_mul _ _ _ defined.2.1 dy.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul]
    rfl

variable {partials : Field.Expressions metric} {connection : Expressions metric partials}
variable {curvature : Curvature.Expressions connection} {point : Point Rational}
variable {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
variable {retained : data.expressions = partials} {pointConnection : Connection data}
variable {differential : Differential connection data retained pointConnection}

include differential in
/-- The first-partial forms agree with the original scaled connection on its genuine domain.

The original metric and density remain the owners of both readings. The
unit-factor certificate supplies the nonzero clearing factor, and the retained
connection supplies its actual first-partial cross identities.
-/
theorem metricFirstForms_eval (factor : Field.DeterminantFactor.Factorization metric 1 density)
    (scaled : Scaled curvature factor) (densityDefined : density.Defined (Point.environment point))
    (direction : Fin 2) :
    ((metricFirstForms metric density).get direction).eval (Point.environment point) =
      (scaled.forms.get direction).eval (Point.environment point) := by
  have denDefined := metricFormDenominator_defined point admitted.1 densityDefined
  have denNonzero := metricFormDenominator_ne_zero factor point admitted densityDefined
  have a := congrArg (fun form => form.matrix.a) data.form_eq
  have b := congrArg (fun form => form.matrix.b) data.form_eq
  have dxA := congrArg Matrix.a (data.first_original 0)
  have dxB := congrArg Matrix.b (data.first_original 0)
  have dxD := congrArg Matrix.d (data.first_original 0)
  have dyA := congrArg Matrix.a (data.first_original 1)
  change data.form.matrix.a = metric.xx.eval (Point.environment point) at a
  change data.form.matrix.b = metric.xy.eval (Point.environment point) at b
  change (data.first.get 0).a = ((metric.differentiate 0).xx).eval (Point.environment point) at dxA
  change (data.first.get 0).b = ((metric.differentiate 0).xy).eval (Point.environment point) at dxB
  change (data.first.get 0).d = ((metric.differentiate 0).yy).eval (Point.environment point) at dxD
  change (data.first.get 1).a = ((metric.differentiate 1).xx).eval (Point.environment point) at dyA
  dsimp only [metricFirstForms]
  rewrite [vectorOfFn_apply, RationalFunction.eval_div _ _ _ denDefined denNonzero]
  apply Fraction.Field.mul_right_cancel_of_ne denNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denNonzero, metricFormDenominator_eval,
    metricFormNumerator_eval point admitted.1 direction]
  have choices := (by decide : ∀ direction : Fin 2, direction = 0 ∨ direction = 1) direction
  rcases choices with rfl | rfl
  · have cross := scaled.first_form_metric_cross (differential := differential) factor densityDefined
    rewrite [a, b, dxA, dxB, dyA] at cross
    change _ = (scaled.forms.get 0).eval (Point.environment point) *
      (2 * metric.xx.eval (Point.environment point) * density.eval (Point.environment point))
    calc
      _ = (metric.xx.eval (Point.environment point) * density.eval (Point.environment point) *
        (scaled.forms.get 0).eval (Point.environment point)) * 2 := cross.symm
      _ = _ := by ring1
  · have cross := scaled.second_form_metric_cross (differential := differential) factor densityDefined
    rewrite [a, b, dxD, dyA] at cross
    change _ = (scaled.forms.get 1).eval (Point.environment point) *
      (2 * metric.xx.eval (Point.environment point) * density.eval (Point.environment point))
    calc
      _ = (metric.xx.eval (Point.environment point) * density.eval (Point.environment point) *
        (scaled.forms.get 1).eval (Point.environment point)) * 2 := cross.symm
      _ = _ := by ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled

end
