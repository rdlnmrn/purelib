module

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Polynomial.Multivariate.Rational.Geometric
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Finite polynomial models of original rational coefficients

A supplied original expression remains the nominal owner of its numerator,
denominator and derivative readings. The squared denominator supplies a
sign-independent geometric parameter. Cache adopters consume the actual
retained parameter and scaled numerator; no quotient or derivative owner is
replaced by its model.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)

/-- Construct the geometric complement of the same original squared denominator. -/
@[expose] def parameter (input : RationalFunction 2) (upper : Rational) : Sparse Rational 2 :=
  Sparse.sub (Sparse.constant 1)
    (Sparse.mul (Sparse.constant upper⁻¹) (Sparse.mul input.denominator input.denominator))

/-- Scale the same original numerator times denominator by the retained upper square bound. -/
@[expose] def scaledNumerator (input : RationalFunction 2) (upper : Rational) : Sparse Rational 2 :=
  Sparse.mul (Sparse.constant upper⁻¹) (Sparse.mul input.numerator input.denominator)

/-- Adopt actual original coefficient caches to construct one finite polynomial model.

The original expression and upper bound remain indices. Their defining
cache equations are erased; execution multiplies the supplied numerator
cache by the finite model of the supplied parameter cache.
-/
@[expose] def model (input : RationalFunction 2) (upper : Rational)
    (retainedParameter : Sparse Rational 2) (_parameter_eq : retainedParameter = parameter input upper)
    (retainedNumerator : Sparse Rational 2) (_numerator_eq : retainedNumerator = scaledNumerator input upper)
    (depth : Nat) : Sparse Rational 2 :=
  Sparse.mul retainedNumerator (Sparse.Geometric.sum retainedParameter depth)

/-- The retained parameter reads the actual same squared denominator complement. -/
theorem parameter_eval (input : RationalFunction 2) (upper : Rational) (environment : Fin 2 → Rational) :
    (parameter input upper).eval environment = 1 - input.denominator.eval environment ^ 2 * upper⁻¹ := by
  dsimp only [parameter]
  rewrite [Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul]
  ring1

/-- The retained numerator factor reads the actual same numerator and denominator product. -/
theorem scaledNumerator_eval (input : RationalFunction 2) (upper : Rational) (environment : Fin 2 → Rational) :
    (scaledNumerator input upper).eval environment =
      input.numerator.eval environment * input.denominator.eval environment * upper⁻¹ := by
  dsimp only [scaledNumerator]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul]
  ring1

/-- The true coordinate partial of the original parameter uses the original denominator partial. -/
theorem parameter_partial (input : RationalFunction 2) (upper : Rational) (environment : Fin 2 → Rational)
    (direction : Fin 2) :
    ((parameter input upper).derivative direction).eval environment =
      -(2 * input.denominator.eval environment *
        (input.denominator.derivative direction).eval environment * upper⁻¹) := by
  dsimp only [parameter]
  rewrite [Sparse.eval_partial_sub, Sparse.eval_partial_constant, Sparse.eval_partial_mul,
    Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_partial_mul]
  ring1

/-- The true coordinate partial of the retained numerator factor consumes both original partials. -/
theorem scaledNumerator_partial (input : RationalFunction 2) (upper : Rational)
    (environment : Fin 2 → Rational) (direction : Fin 2) :
    ((scaledNumerator input upper).derivative direction).eval environment =
      ((input.numerator.derivative direction).eval environment * input.denominator.eval environment +
        input.numerator.eval environment * (input.denominator.derivative direction).eval environment) * upper⁻¹ := by
  dsimp only [scaledNumerator]
  rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_constant, Sparse.eval_constant, Sparse.eval_partial_mul]
  ring1

/-- The original quotient times the geometric complement is its retained numerator factor. -/
private theorem scaled_value (input : RationalFunction 2) (upper : Rational) (environment : Fin 2 → Rational)
    (defined : input.Defined environment) :
    (scaledNumerator input upper).eval environment =
      (1 - (parameter input upper).eval environment) * input.eval environment := by
  have quotient := Fraction.Field.div_mul_cancel_of_ne (input.numerator.eval environment)
    (input.denominator.eval environment) defined
  change input.eval environment * input.denominator.eval environment = input.numerator.eval environment at quotient
  rewrite [scaledNumerator_eval, parameter_eval]
  calc
    _ = (input.eval environment * input.denominator.eval environment) *
        input.denominator.eval environment * upper⁻¹ := by rewrite [quotient]; rfl
    _ = _ := by ring1

/-- The actual retained quotient partial gives the differentiated numerator-factor identity. -/
private theorem scaled_partial (input : RationalFunction 2) (upper : Rational) (environment : Fin 2 → Rational)
    (defined : input.Defined environment) (direction : Fin 2) (retainedPartial : RationalFunction 2)
    (same : retainedPartial = input.derivative direction) :
    ((scaledNumerator input upper).derivative direction).eval environment =
      (1 - (parameter input upper).eval environment) * retainedPartial.eval environment -
        ((parameter input upper).derivative direction).eval environment * input.eval environment := by
  have quotient := Fraction.Field.div_mul_cancel_of_ne (input.numerator.eval environment)
    (input.denominator.eval environment) defined
  change input.eval environment * input.denominator.eval environment = input.numerator.eval environment at quotient
  have quotientPartial : retainedPartial.eval environment *
      (input.denominator.eval environment * input.denominator.eval environment) =
      (input.numerator.derivative direction).eval environment * input.denominator.eval environment -
        input.numerator.eval environment * (input.denominator.derivative direction).eval environment := by
    rewrite [same, eval_derivative]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct defined defined)
  rewrite [scaledNumerator_partial, parameter_partial, parameter_eval]
  calc
    _ = upper⁻¹ * (retainedPartial.eval environment *
          (input.denominator.eval environment * input.denominator.eval environment)) +
        2 * (input.denominator.derivative direction).eval environment * upper⁻¹ *
          (input.eval environment * input.denominator.eval environment) := by
      rewrite [quotientPartial, quotient]
      ring1
    _ = _ := by ring1

variable {input : RationalFunction 2} {upper : Rational}
variable {retainedParameter retainedNumerator : Sparse Rational 2}

/-- The finite value residual belongs to the same original expression and actual retained model caches. -/
theorem value_remainder (parameter_eq : retainedParameter = parameter input upper)
    (numerator_eq : retainedNumerator = scaledNumerator input upper) (depth : Nat)
    (environment : Fin 2 → Rational) (defined : input.Defined environment) :
    input.eval environment -
      (model input upper retainedParameter parameter_eq retainedNumerator numerator_eq depth).eval environment =
      input.eval environment * retainedParameter.eval environment ^ (depth + 1) := by
  have factor := scaled_value input upper environment defined
  rewrite [← parameter_eq, ← numerator_eq] at factor
  have remainder := Sparse.Geometric.remainder retainedParameter environment depth
  dsimp only [model]
  rewrite [Sparse.eval_mul, factor]
  calc
    _ = input.eval environment *
        (1 - (1 - retainedParameter.eval environment) *
          (Sparse.Geometric.sum retainedParameter depth).eval environment) := by ring1
    _ = _ := by rewrite [remainder]; ring1

/-- Genuine partials of the actual model satisfy the exact finite differentiated residual.

The original quotient partial and sparse product rules combine with the
actual differentiated geometric recurrence. No model derivative error or
pointwise differentiation rule is supplied as a premise.
-/
theorem partial_remainder (parameter_eq : retainedParameter = parameter input upper)
    (numerator_eq : retainedNumerator = scaledNumerator input upper) (depth : Nat)
    (environment : Fin 2 → Rational) (defined : input.Defined environment) (direction : Fin 2)
    (retainedPartial : RationalFunction 2) (same : retainedPartial = input.derivative direction) :
    retainedPartial.eval environment -
      ((model input upper retainedParameter parameter_eq retainedNumerator numerator_eq
        depth).derivative direction).eval
        environment =
      retainedPartial.eval environment * retainedParameter.eval environment ^ (depth + 1) +
        input.eval environment * ((depth + 1 : Nat) : Rational) * retainedParameter.eval environment ^ depth *
          (retainedParameter.derivative direction).eval environment := by
  have factor := scaled_value input upper environment defined
  have factorPartial := scaled_partial input upper environment defined direction retainedPartial same
  rewrite [← parameter_eq, ← numerator_eq] at factor factorPartial
  have remainder := Sparse.Geometric.remainder retainedParameter environment depth
  have derivativeRemainder := Sparse.Geometric.partial_remainder retainedParameter environment direction depth
  dsimp only [model]
  rewrite [Sparse.eval_partial_mul, factorPartial, factor]
  calc
    _ = retainedPartial.eval environment *
        (1 - (1 - retainedParameter.eval environment) *
          (Sparse.Geometric.sum retainedParameter depth).eval environment) -
      input.eval environment *
        ((1 - retainedParameter.eval environment) *
          ((Sparse.Geometric.sum retainedParameter depth).derivative direction).eval environment -
          (retainedParameter.derivative direction).eval environment *
            (Sparse.Geometric.sum retainedParameter depth).eval environment) := by ring1
    _ = _ := by rewrite [remainder, derivativeRemainder]; ring1

end Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal
