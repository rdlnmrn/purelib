module

public import Purelib.RationalFunctions.Multivariate.Reciprocal
public import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Squared bounds for original rational polynomial models

A genuine lower and upper bound on the same squared denominator gives a
finite schedule for actual value and coordinate-partial residuals. Original
numerator and denominator partial bounds derive the quotient-partial budget;
no model derivative-error premise, integral value or Stokes relation is used.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- A genuine positive floor on the original squared denominator excludes its actual zero. -/
theorem defined_of_square_lower (input : RationalFunction 2) (environment : Fin 2 → Rational)
    (lower : Rational) (positive : 0 < lower)
    (bounded : lower ≤ input.denominator.eval environment ^ 2) : input.Defined environment := by
  intro zero
  have squareZero : input.denominator.eval environment ^ 2 = 0 := by rewrite [zero]; decide
  exact (positive.trans_le bounded).ne' squareZero

/-- The same positive squared-denominator floor bounds the actual original quotient square. -/
theorem value_square_le (input : RationalFunction 2) (environment : Fin 2 → Rational)
    (lower numeratorBound : Rational) (positive : 0 < lower)
    (denominatorLower : lower ≤ input.denominator.eval environment ^ 2)
    (numeratorUpper : input.numerator.eval environment ^ 2 ≤ numeratorBound) :
    input.eval environment ^ 2 ≤ numeratorBound / lower := by
  have defined := defined_of_square_lower input environment lower positive denominatorLower
  have quotient := Fraction.Field.div_mul_cancel_of_ne (input.numerator.eval environment)
    (input.denominator.eval environment) defined
  change input.eval environment * input.denominator.eval environment = input.numerator.eval environment at quotient
  apply (Field.le_div_iff_pos positive).mpr
  calc
    _ ≤ input.eval environment ^ 2 * input.denominator.eval environment ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower (Arithmetic.sq_nonneg_direct _)
    _ = (input.eval environment * input.denominator.eval environment) ^ 2 := by ring1
    _ ≤ _ := (congrArg (fun value : Rational => value ^ 2) quotient).trans_le numeratorUpper

/-- Original numerator and denominator partial bounds derive the actual retained quotient-partial square.

The supplied retained partial is tied to the original expression's genuine
quotient construction. Every numerator bound concerns its actual original
sparse coordinate partial, rather than the model derivative residual.
-/
theorem partial_square_le (input : RationalFunction 2) (environment : Fin 2 → Rational)
    (direction : Fin 2) (retainedPartial : RationalFunction 2)
    (same : retainedPartial = input.derivative direction)
    (lower upper numeratorBound numeratorPartialBound denominatorPartialBound : Rational)
    (positive : 0 < lower) (denominatorLower : lower ≤ input.denominator.eval environment ^ 2)
    (denominatorUpper : input.denominator.eval environment ^ 2 ≤ upper)
    (numeratorUpper : input.numerator.eval environment ^ 2 ≤ numeratorBound)
    (numeratorPartialUpper : (input.numerator.derivative direction).eval environment ^ 2 ≤ numeratorPartialBound)
    (denominatorPartialUpper :
      (input.denominator.derivative direction).eval environment ^ 2 ≤ denominatorPartialBound) :
    retainedPartial.eval environment ^ 2 ≤
      2 * (numeratorPartialBound * upper + numeratorBound * denominatorPartialBound) / lower ^ 2 := by
  have defined := defined_of_square_lower input environment lower positive denominatorLower
  have quotient : retainedPartial.eval environment * (input.denominator.eval environment ^ 2) =
      (input.numerator.derivative direction).eval environment * input.denominator.eval environment -
        input.numerator.eval environment * (input.denominator.derivative direction).eval environment := by
    rewrite [same, eval_derivative, pow_two]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct defined defined)
  have first := Arithmetic.mul_le_mul_direct numeratorPartialUpper denominatorUpper
    (Arithmetic.sq_nonneg_direct _) ((Arithmetic.sq_nonneg_direct _).trans numeratorPartialUpper)
  have second := Arithmetic.mul_le_mul_direct numeratorUpper denominatorPartialUpper
    (Arithmetic.sq_nonneg_direct _) ((Arithmetic.sq_nonneg_direct _).trans numeratorUpper)
  have residual : ((input.numerator.derivative direction).eval environment * input.denominator.eval environment -
      input.numerator.eval environment * (input.denominator.derivative direction).eval environment) ^ 2 ≤
      2 * (numeratorPartialBound * upper + numeratorBound * denominatorPartialBound) := by
    calc
      _ ≤ 2 * (((input.numerator.derivative direction).eval environment * input.denominator.eval environment) ^ 2 +
          (-(input.numerator.eval environment * (input.denominator.derivative direction).eval environment)) ^ 2) :=
        Bounds.Square.add_sq_le_two _ _
      _ = 2 * ((input.numerator.derivative direction).eval environment ^ 2 * input.denominator.eval environment ^ 2 +
          input.numerator.eval environment ^ 2 *
            (input.denominator.derivative direction).eval environment ^ 2) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct first second) (by decide)
  apply (Field.le_div_iff_pos (Arithmetic.pow_pos_direct positive 2)).mpr
  calc
    _ ≤ retainedPartial.eval environment ^ 2 * (input.denominator.eval environment ^ 2) ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct positive.le denominatorLower 2) (Arithmetic.sq_nonneg_direct _)
    _ = (retainedPartial.eval environment * input.denominator.eval environment ^ 2) ^ 2 := by ring1
    _ ≤ _ := (congrArg (fun value : Rational => value ^ 2) quotient).trans_le residual

namespace Reciprocal

/-- The true partial of the retained geometric parameter is bounded by the same original denominator data. -/
theorem parameter_partial_square_le (input : RationalFunction 2) (environment : Fin 2 → Rational)
    (direction : Fin 2) (upper denominatorPartialBound : Rational) (positive : 0 < upper)
    (denominatorUpper : input.denominator.eval environment ^ 2 ≤ upper)
    (denominatorPartialUpper :
      (input.denominator.derivative direction).eval environment ^ 2 ≤ denominatorPartialBound) :
    ((parameter input upper).derivative direction).eval environment ^ 2 ≤ 4 * denominatorPartialBound / upper := by
  have exactProduct : ((parameter input upper).derivative direction).eval environment * upper =
      -(2 * input.denominator.eval environment * (input.denominator.derivative direction).eval environment) := by
    rewrite [parameter_partial]
    calc
      _ = -(2 * input.denominator.eval environment * (input.denominator.derivative direction).eval environment) *
          (upper⁻¹ * upper) := by ring1
      _ = _ := by rewrite [Fraction.Field.inv_mul_cancel _ positive.ne', Fraction.Field.mul_one_direct]; rfl
  have multiplied := Arithmetic.mul_le_mul_direct denominatorUpper denominatorPartialUpper
    (Arithmetic.sq_nonneg_direct _) ((Arithmetic.sq_nonneg_direct _).trans denominatorUpper)
  have cleared : (((parameter input upper).derivative direction).eval environment ^ 2) * upper ^ 2 ≤
      4 * upper * denominatorPartialBound := by
    calc
      _ = (((parameter input upper).derivative direction).eval environment * upper) ^ 2 := by ring1
      _ = 4 * (input.denominator.eval environment ^ 2 *
          (input.denominator.derivative direction).eval environment ^ 2) := by rewrite [exactProduct]; ring1
      _ ≤ _ := (Arithmetic.mul_le_mul_of_nonneg_left_direct multiplied (by decide : (0 : Rational) ≤ 4)).trans_eq
        (by ring1)
  have result := (Field.le_div_iff_pos (Arithmetic.pow_pos_direct positive 2)).mpr cleared
  apply result.trans_eq
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne')
  rewrite [pow_two]
  change ((4 * upper * denominatorPartialBound) / (upper * upper)) * (upper * upper) =
    (4 * denominatorPartialBound / upper) * (upper * upper)
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne')]
  calc
    _ = ((4 * denominatorPartialBound / upper) * upper) * upper := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
      ring1
    _ = _ := by ring1

variable {input : RationalFunction 2} {upper : Rational}
variable {retainedParameter retainedNumerator : Sparse Rational 2}

/-- Actual original value residuals at the derived doubled-block depth have a squared geometric payment. -/
theorem value_error_le (parameter_eq : retainedParameter = parameter input upper)
    (numerator_eq : retainedNumerator = scaledNumerator input upper)
    (environment : Fin 2 → Rational) (lower numeratorBound : Rational) (positive : 0 < lower)
    (denominatorLower : lower ≤ input.denominator.eval environment ^ 2)
    (denominatorUpper : input.denominator.eval environment ^ 2 ≤ upper)
    (numeratorUpper : input.numerator.eval environment ^ 2 ≤ numeratorBound) (stage : Nat) :
    (input.eval environment -
      (model input upper retainedParameter parameter_eq retainedNumerator numerator_eq
        (Contraction.block lower upper * (2 * stage + 2))).eval environment) ^ 2 ≤
      quarterRadius (numeratorBound / lower) stage := by
  have defined := defined_of_square_lower input environment lower positive denominatorLower
  have source := value_square_le input environment lower numeratorBound positive denominatorLower numeratorUpper
  have reading : retainedParameter.eval environment = 1 - input.denominator.eval environment ^ 2 / upper := by
    rewrite [parameter_eq, parameter_eval, Fraction.Field.div_eq_mul_inv_direct]
    rfl
  have power := Contraction.successor_residual_square_le lower upper
    (input.denominator.eval environment ^ 2) positive denominatorLower denominatorUpper stage
  rewrite [← reading] at power
  have paid := Arithmetic.mul_le_mul_direct source power (Arithmetic.sq_nonneg_direct _)
    ((Arithmetic.sq_nonneg_direct _).trans source)
  rewrite [value_remainder parameter_eq numerator_eq _ environment defined, quarterRadius_eq_mul_pow]
  exact (show (input.eval environment * retainedParameter.eval environment ^
    (Contraction.block lower upper * (2 * stage + 2) + 1)) ^ 2 =
      input.eval environment ^ 2 * (retainedParameter.eval environment ^
        (Contraction.block lower upper * (2 * stage + 2) + 1)) ^ 2 by ring1).trans_le paid

/-- Actual model partials at the derived finite depth have a paid squared residual.

The source-partial square and parameter-partial square are derived from the
original numerator/denominator partials. The actual finite successor factor
is paid by the original weighted contraction schedule, not an error premise.
-/
theorem partial_error_le (parameter_eq : retainedParameter = parameter input upper)
    (numerator_eq : retainedNumerator = scaledNumerator input upper)
    (environment : Fin 2 → Rational) (direction : Fin 2)
    (retainedPartial : RationalFunction 2) (same : retainedPartial = input.derivative direction)
    (lower numeratorBound numeratorPartialBound denominatorPartialBound : Rational)
    (positive : 0 < lower) (denominatorLower : lower ≤ input.denominator.eval environment ^ 2)
    (denominatorUpper : input.denominator.eval environment ^ 2 ≤ upper)
    (numeratorUpper : input.numerator.eval environment ^ 2 ≤ numeratorBound)
    (numeratorPartialUpper : (input.numerator.derivative direction).eval environment ^ 2 ≤ numeratorPartialBound)
    (denominatorPartialUpper :
      (input.denominator.derivative direction).eval environment ^ 2 ≤ denominatorPartialBound) (stage : Nat) :
    (retainedPartial.eval environment -
      ((model input upper retainedParameter parameter_eq retainedNumerator numerator_eq
        (Contraction.block lower upper * (2 * stage + 2))).derivative direction).eval environment) ^ 2 ≤
      quarterRadius (2 * (2 * (numeratorPartialBound * upper + numeratorBound * denominatorPartialBound) / lower ^ 2 +
        (numeratorBound / lower) * (9 * (Contraction.block lower upper : Rational) ^ 2) *
          (4 * denominatorPartialBound / upper))) stage := by
  have defined := defined_of_square_lower input environment lower positive denominatorLower
  have upperPositive := (positive.trans_le denominatorLower).trans_le denominatorUpper
  have source := value_square_le input environment lower numeratorBound positive denominatorLower numeratorUpper
  have sourcePartial := partial_square_le input environment direction retainedPartial same lower upper
    numeratorBound numeratorPartialBound denominatorPartialBound positive denominatorLower denominatorUpper
    numeratorUpper numeratorPartialUpper denominatorPartialUpper
  have parameterPartial := parameter_partial_square_le input environment direction upper denominatorPartialBound
    upperPositive denominatorUpper denominatorPartialUpper
  rewrite [← parameter_eq] at parameterPartial
  have reading : retainedParameter.eval environment = 1 - input.denominator.eval environment ^ 2 / upper := by
    rewrite [parameter_eq, parameter_eval, Fraction.Field.div_eq_mul_inv_direct]
    rfl
  have power := Contraction.successor_residual_square_le lower upper
    (input.denominator.eval environment ^ 2) positive denominatorLower denominatorUpper stage
  have weighted := Contraction.weighted_residual_square_le lower upper
    (input.denominator.eval environment ^ 2) positive denominatorLower denominatorUpper stage
  rewrite [← reading] at power weighted
  have sourceNonnegative := (Arithmetic.sq_nonneg_direct _).trans source
  have partialNonnegative := (Arithmetic.sq_nonneg_direct _).trans sourcePartial
  have weightedNonnegative : (0 : Rational) ≤
      (9 * (Contraction.block lower upper : Rational) ^ 2) * (1 / 4 : Rational) ^ stage :=
    Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 9) (Arithmetic.sq_nonneg_direct _))
    (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) stage)
  have first := Arithmetic.mul_le_mul_direct sourcePartial power (Arithmetic.sq_nonneg_direct _) partialNonnegative
  have intermediate := Arithmetic.mul_le_mul_direct source weighted (Arithmetic.sq_nonneg_direct _) sourceNonnegative
  have second := Arithmetic.mul_le_mul_direct intermediate parameterPartial (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.mul_nonneg_direct sourceNonnegative weightedNonnegative)
  rewrite [partial_remainder parameter_eq numerator_eq _ environment defined direction retainedPartial same,
    quarterRadius_eq_mul_pow]
  calc
    _ ≤ 2 * ((retainedPartial.eval environment * retainedParameter.eval environment ^
        (Contraction.block lower upper * (2 * stage + 2) + 1)) ^ 2 +
      (input.eval environment * ((Contraction.block lower upper * (2 * stage + 2) + 1 : Nat) : Rational) *
        retainedParameter.eval environment ^ (Contraction.block lower upper * (2 * stage + 2)) *
          (retainedParameter.derivative direction).eval environment) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ = 2 * (retainedPartial.eval environment ^ 2 * (retainedParameter.eval environment ^
        (Contraction.block lower upper * (2 * stage + 2) + 1)) ^ 2 +
      ((input.eval environment ^ 2 *
        (((Contraction.block lower upper * (2 * stage + 2) + 1 : Nat) : Rational) *
          retainedParameter.eval environment ^ (Contraction.block lower upper * (2 * stage + 2))) ^ 2) *
        (retainedParameter.derivative direction).eval environment ^ 2)) := by ring1
    _ ≤ 2 * ((2 * (numeratorPartialBound * upper + numeratorBound * denominatorPartialBound) / lower ^ 2) *
        (1 / 4 : Rational) ^ stage +
      ((numeratorBound / lower) * ((9 * (Contraction.block lower upper : Rational) ^ 2) *
        (1 / 4 : Rational) ^ stage) * (4 * denominatorPartialBound / upper))) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first second) (by decide)
    _ = _ := by ring1

end Reciprocal

end Purelib.RationalFunctions.Multivariate.RationalFunction
