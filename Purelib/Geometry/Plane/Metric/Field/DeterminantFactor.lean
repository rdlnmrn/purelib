module

import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Metric.Field.Conformal
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Supplied exact determinant factors of the original rational metric

The original positive parameter and rational density are indices of the
certificate. Its factorization compares actual canonical cross-product
coefficient tables. Evaluation and differentiation follow from that certificate
and the original rational arithmetic; no square-root procedure or assumed
differential factorization identity is introduced.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)

/-- A positive supplied rational density factoring the original determinant with its original positive parameter.

The exact factorization is a finite coefficient certificate. The domain and
positivity fields concern the same original density at every admitted point
of the retained metric; they assert no connection or curvature identity.
-/
structure DeterminantFactor (metric : Field) (parameter : Rational) (density : RationalFunction 2) : Prop where
  /-- The original parameter is strictly positive. -/
  parameter_positive : 0 < parameter
  /-- The original density denominators are nonzero at each admitted metric point. -/
  density_defined : ∀ point, metric.Admitted point → density.Defined (environment point)
  /-- The actual original density reading is positive at each admitted metric point. -/
  density_positive : ∀ point, metric.Admitted point → 0 < density.eval (environment point)
  /-- The actual original determinant and square-factor expression have equal canonical cross-products. -/
  identity : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))

namespace DeterminantFactor

variable {metric : Field} {parameter : Rational} {density : RationalFunction 2}

/-- Retain an actual coefficient identity with the original parameter, density domain and positive-density witnesses. -/
theorem ofIdentity (parameterPositive : 0 < parameter)
    (densityDefined : ∀ point, metric.Admitted point → density.Defined (environment point))
    (densityPositive : ∀ point, metric.Admitted point → 0 < density.eval (environment point))
    (identity : metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))) :
    DeterminantFactor metric parameter density :=
  ⟨parameterPositive, densityDefined, densityPositive, identity⟩

/-- Construct a supplied constant-density factor from its original finite coefficient identity.

The same rational density value supplies its everywhere-defined constant
expression and positive reading. Only the actual coefficient factorization
and positive parameter/density values remain required certificates.
-/
theorem ofConstant (metric : Field) (parameter value : Rational)
    (parameterPositive : 0 < parameter) (valuePositive : 0 < value)
    (identity : metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul (RationalFunction.constant value) (RationalFunction.constant value))
        (RationalFunction.constant parameter))) :
    DeterminantFactor metric parameter (RationalFunction.constant value) := by
  apply ofIdentity parameterPositive
  · intro point _
    exact RationalFunction.defined_constant _ _
  · intro point _
    rewrite [RationalFunction.eval_constant]
    exact valuePositive
  · exact identity

private theorem determinant_defined (metric : Field) (point : Point Rational) (defined : metric.Defined point) :
    metric.determinant.Defined (environment point) :=
  RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1)

private theorem determinant_eval (metric : Field) (point : Point Rational) (defined : metric.Defined point) :
    metric.determinant.eval (environment point) = (metric.formAt point).determinant := by
  unfold Field.determinant
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

/-- A nonnegative supplied square factor is positive wherever the original metric determinant is positive.

The original coefficient identity and density domain are retained. Positivity
follows from the admitted metric determinant, so zeros at unadmitted points
do not require a different density expression or a restricted metric owner.
-/
theorem ofNonnegativeIdentity (parameterPositive : 0 < parameter)
    (densityDefined : ∀ point, metric.Admitted point → density.Defined (environment point))
    (densityNonnegative : ∀ point, metric.Admitted point → 0 ≤ density.eval (environment point))
    (identity : metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))) :
    DeterminantFactor metric parameter density := by
  apply ofIdentity parameterPositive densityDefined _ identity
  intro point admitted
  have defined := densityDefined point admitted
  have value := identity.eval (environment point) (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_mul _ _ _ defined defined)
      (RationalFunction.defined_constant _ _))
  rewrite [determinant_eval metric point admitted.1, RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant] at value
  have nonnegative := densityNonnegative point admitted
  refine ⟨nonnegative, ?_⟩
  intro below
  have zero := Purelib.Data.Rat.Fraction.Order.Basic.le_antisymm
    (density.eval (environment point)) 0 below nonnegative
  rewrite [zero, Purelib.Data.Rat.Fraction.Field.zero_mul_direct,
    Purelib.Data.Rat.Fraction.Field.zero_mul_direct] at value
  exact admitted.2.2.ne' value

/-- A positive rational parameter and the original finite determinant coefficient factorization.

This proof index records only coefficient algebra. It asserts neither a
density domain nor a choice of positive density component; pointwise
reading laws require the actual retained density's denominator witness.
-/
@[expose] def Factorization (metric : Field) (parameter : Rational) (density : RationalFunction 2) : Prop :=
  0 < parameter ∧ metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))

namespace Factorization

/-- Retain the positive parameter and the same finite determinant coefficient identity. -/
theorem ofIdentity (positive : 0 < parameter)
    (identity : metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))) :
    Factorization metric parameter density := ⟨positive, identity⟩

/-- The coefficient factorization retains its original positive quadratic parameter. -/
theorem parameter_positive (factor : Factorization metric parameter density) : 0 < parameter := factor.1

/-- Read the same original finite coefficient factorization. -/
theorem identity (factor : Factorization metric parameter density) : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter)) := factor.2

/-- The finite identity reads the actual determinant where the original density is genuinely defined. -/
theorem eval (factor : Factorization metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) (defined : density.Defined (environment point)) :
    (metric.formAt point).determinant = density.eval (environment point) * density.eval (environment point) *
      parameter := by
  have value := factor.identity.eval (environment point) (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_mul _ _ _ defined defined)
      (RationalFunction.defined_constant _ _))
  rewrite [determinant_eval metric point admitted.1, RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant] at value
  exact value

/-- Two positive densities in the same parameter agree wherever their actual metric determinants agree.

Both original fields and coefficient factorizations remain operands. Their
own metric admissions and density domains read the same positive square;
positivity selects the common sign without computing a square root or
identifying either field record.
-/
theorem density_eq_of_determinant
    {firstMetric lastMetric : Field} {firstDensity lastDensity : RationalFunction 2}
    (firstFactor : Factorization firstMetric parameter firstDensity)
    (lastFactor : Factorization lastMetric parameter lastDensity)
    (point : Point Rational) (firstAdmission : firstMetric.Admitted point)
    (lastAdmission : lastMetric.Admitted point)
    (firstDefined : firstDensity.Defined (environment point))
    (lastDefined : lastDensity.Defined (environment point))
    (firstPositive : 0 < firstDensity.eval (environment point))
    (lastPositive : 0 < lastDensity.eval (environment point))
    (determinant : (firstMetric.formAt point).determinant = (lastMetric.formAt point).determinant) :
    firstDensity.eval (environment point) = lastDensity.eval (environment point) := by
  have products := (firstFactor.eval point firstAdmission firstDefined).symm.trans
    (determinant.trans (lastFactor.eval point lastAdmission lastDefined))
  have squares : firstDensity.eval (environment point) * firstDensity.eval (environment point) =
      lastDensity.eval (environment point) * lastDensity.eval (environment point) :=
    Fraction.Field.mul_right_cancel_of_ne firstFactor.parameter_positive.ne' products
  have positive := Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct firstPositive lastPositive.le
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = firstDensity.eval (environment point) * firstDensity.eval (environment point) +
        firstDensity.eval (environment point) * lastDensity.eval (environment point) := by ring1
    _ = _ := by rewrite [squares]; ring1

/-- Positive metric determinant excludes a zero defined density without selecting its sign. -/
theorem density_ne_zero (factor : Factorization metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) (defined : density.Defined (environment point)) :
    density.eval (environment point) ≠ 0 := by
  intro zero
  have value := factor.eval point admitted defined
  rewrite [zero, Purelib.Data.Rat.Fraction.Field.zero_mul_direct,
    Purelib.Data.Rat.Fraction.Field.zero_mul_direct] at value
  exact admitted.2.2.ne' value

/-- Genuine density definedness lets the same finite identity determine its determinant derivative. -/
theorem derivative_eval (factor : Factorization metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) (defined : density.Defined (environment point)) (direction : Fin 2) :
    (metric.determinant.derivative direction).eval (environment point) =
      2 * density.eval (environment point) * (density.derivative direction).eval (environment point) * parameter := by
  have constantDefined : (RationalFunction.constant parameter : RationalFunction 2).Defined (environment point) :=
    RationalFunction.defined_constant _ _
  have squareDefined := RationalFunction.defined_mul (environment point) density density defined defined
  have value := factor.identity.derivative_eval direction (environment point)
    (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ squareDefined constantDefined)
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ squareDefined constantDefined,
    RationalFunction.derivative_eval_mul _ _ _ _ defined defined,
    RationalFunction.eval_constant, RationalFunction.derivative_eval_constant] at value
  exact value.trans (by ring1)

end Factorization

/-- The original globally positive factor retains this same coefficient-only proof index. -/
theorem factorization (factor : DeterminantFactor metric parameter density) : Factorization metric parameter density :=
  ⟨factor.parameter_positive, factor.identity⟩

/-- The supplied density has an actual nonzero reading at the original admitted point. -/
theorem density_ne_zero (factor : DeterminantFactor metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) : density.eval (environment point) ≠ 0 :=
  (factor.density_positive point admitted).ne'

/-- The finite factorization certificate reads the same squared area density at the original admitted point. -/
theorem eval (factor : DeterminantFactor metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) :
    (metric.formAt point).determinant = density.eval (environment point) * density.eval (environment point) *
      parameter := by
  have defined := factor.density_defined point admitted
  have value := factor.identity.eval (environment point) (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_mul _ _ _ defined defined)
      (RationalFunction.defined_constant _ _))
  rewrite [determinant_eval metric point admitted.1, RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant] at value
  exact value

/-- The actual determinant derivative follows from the supplied coefficient certificate and original partials. -/
theorem derivative_eval (factor : DeterminantFactor metric parameter density) (point : Point Rational)
    (admitted : metric.Admitted point) (direction : Fin 2) :
    (metric.determinant.derivative direction).eval (environment point) =
      2 * density.eval (environment point) * (density.derivative direction).eval (environment point) * parameter := by
  have defined := factor.density_defined point admitted
  have constantDefined : (RationalFunction.constant parameter : RationalFunction 2).Defined (environment point) :=
    RationalFunction.defined_constant _ _
  have squareDefined := RationalFunction.defined_mul (environment point) density density defined defined
  have value := factor.identity.derivative_eval direction (environment point)
    (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ squareDefined constantDefined)
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ squareDefined constantDefined,
    RationalFunction.derivative_eval_mul _ _ _ _ defined defined,
    RationalFunction.eval_constant, RationalFunction.derivative_eval_constant] at value
  exact value.trans (by ring1)

/-- A determinant factor whose genuine density domain and positivity are restricted to an original point predicate.

The metric, rational density and finite coefficient identity remain the
original objects. The predicate supplies no metric admission, inverse or
coverage claim; both its membership and the original metric admission are
required for each local positive-density reading.
-/
@[expose] def On (metric : Field) (parameter : Rational) (density : RationalFunction 2)
    (domain : Point Rational → Prop) : Prop :=
  0 < parameter ∧
    (∀ point, domain point → metric.Admitted point → density.Defined (environment point)) ∧
    (∀ point, domain point → metric.Admitted point → 0 < density.eval (environment point)) ∧
    metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))

namespace On

variable {domain smaller : Point Rational → Prop}

/-- Retain a finite determinant identity with genuine density evidence on the same original domain. -/
theorem ofIdentity (parameterPositive : 0 < parameter)
    (densityDefined : ∀ point, domain point → metric.Admitted point → density.Defined (environment point))
    (densityPositive : ∀ point, domain point → metric.Admitted point → 0 < density.eval (environment point))
    (identity : metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))) :
    On metric parameter density domain :=
  ⟨parameterPositive, densityDefined, densityPositive, identity⟩

/-- A global original determinant factor restricts to any supplied point domain. -/
theorem ofFactor (factor : DeterminantFactor metric parameter density) (domain : Point Rational → Prop) :
    On metric parameter density domain :=
  ⟨factor.parameter_positive, fun point _ admitted => factor.density_defined point admitted,
    fun point _ admitted => factor.density_positive point admitted, factor.identity⟩

/-- Restrict the same factorization and density witnesses along a genuine domain inclusion. -/
theorem restrict (factor : On metric parameter density domain)
    (included : ∀ point, smaller point → domain point) : On metric parameter density smaller :=
  ⟨factor.1, fun point inside admitted => factor.2.1 point (included point inside) admitted,
    fun point inside admitted => factor.2.2.1 point (included point inside) admitted, factor.2.2.2⟩

/-- The local certificate retains its original positive quadratic parameter. -/
theorem parameter_positive (factor : On metric parameter density domain) : 0 < parameter := factor.1

/-- The same density is defined at a genuinely admitted point in the retained domain. -/
theorem density_defined (factor : On metric parameter density domain) (point : Point Rational)
    (admitted : metric.Admitted point) (inside : domain point) : density.Defined (environment point) :=
  factor.2.1 point inside admitted

/-- The same density reading is positive at a genuinely admitted point in the retained domain. -/
theorem density_positive (factor : On metric parameter density domain) (point : Point Rational)
    (admitted : metric.Admitted point) (inside : domain point) : 0 < density.eval (environment point) :=
  factor.2.2.1 point inside admitted

/-- Local positivity excludes a zero reading of the original retained density. -/
theorem density_ne_zero (factor : On metric parameter density domain) (point : Point Rational)
    (admitted : metric.Admitted point) (inside : domain point) : density.eval (environment point) ≠ 0 :=
  (factor.density_positive point admitted inside).ne'

/-- The local density retains the same original finite determinant coefficient identity. -/
theorem identity (factor : On metric parameter density domain) : metric.determinant.Identity
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter)) :=
  factor.2.2.2

/-- The local positive factor retains the same coefficient-only proof index on its original owners. -/
theorem factorization (factor : On metric parameter density domain) : Factorization metric parameter density :=
  ⟨factor.parameter_positive, factor.identity⟩

/-- The local finite identity reads the original determinant at the same admitted domain point. -/
theorem eval (factor : On metric parameter density domain) (point : Point Rational)
    (admitted : metric.Admitted point) (inside : domain point) :
    (metric.formAt point).determinant = density.eval (environment point) * density.eval (environment point) *
      parameter := by
  have defined := factor.density_defined point admitted inside
  have value := factor.identity.eval (environment point) (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_mul _ _ _ defined defined)
      (RationalFunction.defined_constant _ _))
  rewrite [determinant_eval metric point admitted.1, RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant] at value
  exact value

/-- Differentiation of the same finite identity gives the local density-square derivative law. -/
theorem derivative_eval (factor : On metric parameter density domain) (point : Point Rational)
    (admitted : metric.Admitted point) (inside : domain point) (direction : Fin 2) :
    (metric.determinant.derivative direction).eval (environment point) =
      2 * density.eval (environment point) * (density.derivative direction).eval (environment point) * parameter := by
  have defined := factor.density_defined point admitted inside
  have constantDefined : (RationalFunction.constant parameter : RationalFunction 2).Defined (environment point) :=
    RationalFunction.defined_constant _ _
  have squareDefined := RationalFunction.defined_mul (environment point) density density defined defined
  have value := factor.identity.derivative_eval direction (environment point)
    (determinant_defined metric point admitted.1)
    (RationalFunction.defined_mul _ _ _ squareDefined constantDefined)
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ squareDefined constantDefined,
    RationalFunction.derivative_eval_mul _ _ _ _ defined defined,
    RationalFunction.eval_constant, RationalFunction.derivative_eval_constant] at value
  exact value.trans (by ring1)

end On

/-- Sparse constant tables preserve the scalar difference without an evaluation principle. -/
private theorem constant_sub (left right : Rational) :
    (Sparse.constant (left - right) : Sparse Rational 2) =
      Sparse.sub (Sparse.constant left) (Sparse.constant right) := by
  apply Sparse.ext_weightedSum
  intro weight
  rewrite [Sparse.weightedSum_constant, Sparse.weightedSum_sub,
    Sparse.weightedSum_constant, Sparse.weightedSum_constant]
  ring1

/-- The actual scalar-Gram field has its original finite determinant coefficient factorization.

The retained Gram determinant remains the quadratic parameter. Finite sparse
coefficient algebra compares the same original cross-product tables, without
an evaluated-function equality or any square-root representation.
-/
theorem Factorization.conformalGram (form : Gram Rational) (positive : form.Positive)
    (coefficient : RationalFunction 2) :
    Factorization (Field.conformalGram form coefficient) form.determinant coefficient := by
  apply Factorization.ofIdentity positive.2
  dsimp only [Field.conformalGram, Field.determinant, RationalFunction.Identity, RationalFunction.sub,
    RationalFunction.add, RationalFunction.neg, RationalFunction.mul, RationalFunction.constant,
    RationalFunction.ofPolynomial]
  apply congrArg Sparse.terms
  rewrite [form.determinant_coordinate, constant_sub, Sparse.constant_mul, Sparse.constant_mul,
    Sparse.constant_one]
  have mul_spec (left right : Sparse Rational 2) : left.mul right = left * right := rfl
  have add_spec (left right : Sparse Rational 2) : left.add right = left + right := rfl
  have neg_spec (value : Sparse Rational 2) : value.neg = -value := rfl
  dsimp only [Sparse.sub]
  simp only [mul_spec, add_spec, neg_spec]
  ring1

/-- Positive original Gram data give the same scalar-Gram field's genuine positive density certificate.

The original admitted first metric coefficient derives scalar positivity.
Its actual denominator expression derives the same scalar's domain, and the
finite factorization retains the original determinant parameter unchanged.
-/
theorem conformalGram (form : Gram Rational) (positive : form.Positive) (coefficient : RationalFunction 2) :
    DeterminantFactor (Field.conformalGram form coefficient) form.determinant coefficient := by
  apply ofIdentity positive.2
  · intro point admitted
    have original := admitted.1.1
    change (Sparse.mul coefficient.denominator (Sparse.constant (1 : Rational))).eval (environment point) ≠ 0
      at original
    rewrite [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.mul_one_direct] at original
    exact original
  · intro point admitted
    have original := admitted.2.1
    rewrite [Field.ConformalGram.formAt] at original
    change 0 < coefficient.eval (environment point) * form.matrix.a at original
    have commuted := original.trans_eq
      (Fraction.Field.mul_comm (coefficient.eval (environment point)) form.matrix.a)
    exact Fraction.Order.Arithmetic.pos_of_mul_pos_right_direct commuted positive.1.le
  · exact (Factorization.conformalGram form positive coefficient).identity

end DeterminantFactor

end Purelib.Geometry.Plane.Metric.Field

public section

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- A positive parameter conversion rescales the same admitted determinant density.

Both original fields and their density expressions remain operands. The
actual determinant readings and the displayed constant parameter equation
identify their positive densities without constructing a square root or
replacing either factorization.
-/
theorem density_scale_of_determinant
    {firstMetric lastMetric : Field} {firstDensity lastDensity : RationalFunction 2}
    {firstParameter lastParameter : Rational}
    (firstFactor : Factorization firstMetric firstParameter firstDensity)
    (lastFactor : Factorization lastMetric lastParameter lastDensity)
    (multiplier : Rational) (multiplierPositive : 0 < multiplier)
    (parameterEquation : firstParameter = multiplier * multiplier * lastParameter)
    (point : Point Rational) (firstAdmission : firstMetric.Admitted point)
    (lastAdmission : lastMetric.Admitted point)
    (firstDefined : firstDensity.Defined (environment point))
    (lastDefined : lastDensity.Defined (environment point))
    (firstPositive : 0 < firstDensity.eval (environment point))
    (lastPositive : 0 < lastDensity.eval (environment point))
    (determinant : (firstMetric.formAt point).determinant = (lastMetric.formAt point).determinant) :
    lastDensity.eval (environment point) = multiplier * firstDensity.eval (environment point) := by
  let first := firstDensity.eval (environment point)
  let last := lastDensity.eval (environment point)
  have products : first * first * firstParameter = last * last * lastParameter :=
    (firstFactor.eval point firstAdmission firstDefined).symm.trans
      (determinant.trans (lastFactor.eval point lastAdmission lastDefined))
  have squares : (multiplier * first) * (multiplier * first) = last * last := by
    apply Fraction.Field.mul_right_cancel_of_ne lastFactor.parameter_positive.ne'
    calc
      _ = first * first * (multiplier * multiplier * lastParameter) := by ring1
      _ = first * first * firstParameter := congrArg (fun value => first * first * value) parameterEquation.symm
      _ = _ := products
  have scaledPositive := Fraction.Order.Arithmetic.mul_pos_direct multiplierPositive firstPositive
  have sumPositive := Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct scaledPositive lastPositive.le
  have density : multiplier * first = last := by
    apply Fraction.Field.mul_right_cancel_of_ne sumPositive.ne'
    calc
      _ = (multiplier * first) * (multiplier * first) + (multiplier * first) * last := by ring1
      _ = _ := by rewrite [squares]; ring1
  exact density.symm

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization

end

public section

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate

/-- A scalar parameter equation transports the finite determinant identity to its cached density product.

Only the retained density factory equation and actual quadratic parameters
are used. The original metric and polynomial coefficient owners remain
unchanged; no square-root search, pointwise-only identity or domain extension
is inferred. Positive density domains are retained separately.
-/
theorem scaleParameter {metric : Field} {parameter : Rational} {density : RationalFunction 2}
    (original : Factorization metric parameter density) (target : Rational) (positive : 0 < target)
    (multiplier : Rational) (parameters : parameter = multiplier * multiplier * target)
    (retained : RationalFunction 2)
    (factory : retained = RationalFunction.mul (RationalFunction.constant multiplier) density) :
    Factorization metric target retained := by
  have literal : Factorization metric target
      (RationalFunction.mul (RationalFunction.constant multiplier) density) := by
    refine ⟨positive, ?_⟩
    let square := RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter)
    have cross : Sparse.mul metric.determinant.numerator square.denominator =
        Sparse.mul square.numerator metric.determinant.denominator :=
      Sparse.ext (fun index => congrArg (Terms.coefficient index) original.identity)
    have constants : (Sparse.constant parameter : Sparse Rational 2) =
        Sparse.constant multiplier * Sparse.constant multiplier * Sparse.constant target := by
      rewrite [parameters, Sparse.constant_mul, Sparse.constant_mul]
      rfl
    apply congrArg Sparse.terms
    change metric.determinant.numerator *
        (((Sparse.constant 1 * density.denominator) * (Sparse.constant 1 * density.denominator)) *
          Sparse.constant 1) =
      (((Sparse.constant multiplier * density.numerator) * (Sparse.constant multiplier * density.numerator)) *
        Sparse.constant target) * metric.determinant.denominator
    change metric.determinant.numerator * ((density.denominator * density.denominator) * 1) =
      ((density.numerator * density.numerator) * Sparse.constant parameter) * metric.determinant.denominator at cross
    calc
      _ = metric.determinant.numerator * ((density.denominator * density.denominator) * 1) := by
        rewrite [Sparse.constant_one]
        ring1
      _ = _ := cross
      _ = _ := by rewrite [constants]; ring1
  exact Eq.mpr (congrArg (fun value => Factorization metric target value) factory) literal

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization

end
