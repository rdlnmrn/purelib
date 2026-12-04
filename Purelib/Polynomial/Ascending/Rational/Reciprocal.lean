module

public import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Finite reciprocal polynomials from original retained tables

A structural power/prefix pair shares its preceding power and sum. The
same supplied denominator and rational scale construct the residual once;
the resulting coefficient table has an exact finite reciprocal residual.
No completed geometric series or semantic identity premise is required.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Reciprocal

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- Compute and retain the actual polynomial power and the sum of its preceding powers in one structural pass. -/
@[expose] def powerAndSum (polynomial : CoefficientPolynomial) : Nat → CoefficientPolynomial × CoefficientPolynomial
  | 0 => ⟨Basic.one, Basic.zero⟩
  | count + 1 =>
      let retained := powerAndSum polynomial count
      let power := Basic.mul retained.1 polynomial
      let sum := Basic.add retained.2 retained.1
      ⟨power, sum⟩

/-- The retained power is the literal original polynomial-power procedure on the same original table. -/
theorem powerAndSum_power (polynomial : CoefficientPolynomial) : ∀ count,
    (powerAndSum polynomial count).1 = Basic.pow polynomial count
  | 0 => rfl
  | count + 1 => by
      dsimp only [powerAndSum, Basic.pow]
      rewrite [powerAndSum_power polynomial count]
      rfl

/-- The actual retained prefix satisfies its exact finite geometric residual at every scalar parameter. -/
theorem powerAndSum_residual (polynomial : CoefficientPolynomial) (time : Rational) : ∀ count,
    (1 - Evaluation.scalarEval time polynomial) * Evaluation.scalarEval time (powerAndSum polynomial count).2 =
      1 - Evaluation.scalarEval time polynomial ^ count
  | 0 => by change (1 - _) * 0 = 1 - _ ^ 0; ring1
  | count + 1 => by
      dsimp only [powerAndSum]
      rewrite [Evaluation.scalarEval_add, powerAndSum_power, Evaluation.scalarEval_pow, pow_succ]
      calc
        _ = (1 - Evaluation.scalarEval time polynomial) *
            Evaluation.scalarEval time (powerAndSum polynomial count).2 +
          (1 - Evaluation.scalarEval time polynomial) * Evaluation.scalarEval time polynomial ^ count := by ring1
        _ = _ := by rewrite [powerAndSum_residual polynomial time count]; ring1

/-- A nonnegative original polynomial reading makes every retained geometric prefix reading nonnegative. -/
theorem powerAndSum_nonneg (polynomial : CoefficientPolynomial) (time : Rational)
    (nonnegative : 0 ≤ Evaluation.scalarEval time polynomial) : ∀ count,
    0 ≤ Evaluation.scalarEval time (powerAndSum polynomial count).2
  | 0 => by change (0 : Rational) ≤ 0; exact Fraction.Order.Basic.le_refl _
  | count + 1 => by
      dsimp only [powerAndSum]
      rewrite [Evaluation.scalarEval_add, powerAndSum_power, Evaluation.scalarEval_pow]
      exact (show (0 : Rational) = 0 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (powerAndSum_nonneg polynomial time nonnegative count)
          (Arithmetic.pow_nonneg_direct nonnegative count))

/-- Every nonempty original geometric prefix retains its constant-one term and nonnegative remaining powers. -/
theorem one_le_powerAndSum (polynomial : CoefficientPolynomial) (time : Rational)
    (nonnegative : 0 ≤ Evaluation.scalarEval time polynomial) {count : Nat} (positive : 0 < count) :
    1 ≤ Evaluation.scalarEval time (powerAndSum polynomial count).2 := by
  cases count with
  | zero => exact False.elim ((Nat.lt_irrefl 0) positive)
  | succ count =>
      induction count with
      | zero =>
          change (1 : Rational) ≤ Evaluation.scalarEval time (Basic.add Basic.zero Basic.one)
          rewrite [Evaluation.scalarEval_add]
          change (1 : Rational) ≤ 0 + (1 + time * 0)
          exact (show (1 : Rational) = 0 + (1 + time * 0) by ring1).le
      | succ count ih =>
          change 1 ≤ Evaluation.scalarEval time
            (Basic.add (powerAndSum polynomial (count + 1)).2 (powerAndSum polynomial (count + 1)).1)
          rewrite [Evaluation.scalarEval_add, powerAndSum_power, Evaluation.scalarEval_pow]
          exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
            (Arithmetic.add_le_add_direct (ih (Nat.zero_lt_succ count))
              (Arithmetic.pow_nonneg_direct nonnegative (count + 1)))

/-- Construct the scaled denominator residual from its original polynomial and supplied reciprocal scale. -/
@[expose] def residual (denominator : CoefficientPolynomial) (reciprocal : Rational) : CoefficientPolynomial :=
  Basic.add Basic.one (Basic.scale (-reciprocal) denominator)

/-- The computed residual table reads one minus the same original denominator divided by its supplied scale. -/
theorem residual_eval (denominator : CoefficientPolynomial) (upper reciprocal time : Rational)
    (reciprocal_eq : reciprocal = upper⁻¹) :
    Evaluation.scalarEval time (residual denominator reciprocal) =
      1 - Evaluation.scalarEval time denominator / upper := by
  rewrite [residual, Evaluation.scalarEval_add, Evaluation.scalarEval_scale, reciprocal_eq]
  change (1 + time * 0) + -upper⁻¹ * Evaluation.scalarEval time denominator = _
  rewrite [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Construct the finite inverse table from its retained prefix and same cached reciprocal scale. -/
@[expose] def inversePrefix (retained : CoefficientPolynomial × CoefficientPolynomial)
    (reciprocal : Rational) : CoefficientPolynomial := Basic.scale reciprocal retained.2

/-- The finite inverse prefix has the exact original denominator residual, on its genuine scalar domain. -/
theorem inversePrefix_error (denominator : CoefficientPolynomial) (upper reciprocal time : Rational)
    (reciprocal_eq : reciprocal = upper⁻¹)
    (defined : Evaluation.scalarEval time denominator ≠ 0) (count : Nat)
    (retained : CoefficientPolynomial × CoefficientPolynomial)
    (retained_eq : retained = powerAndSum (residual denominator reciprocal) count) :
    Evaluation.scalarEval time (inversePrefix retained reciprocal) -
      (Evaluation.scalarEval time denominator)⁻¹ =
        -(Evaluation.scalarEval time denominator)⁻¹ *
          (1 - Evaluation.scalarEval time denominator / upper) ^ count := by
  cases reciprocal_eq
  cases retained_eq
  have actual := powerAndSum_residual (residual denominator upper⁻¹) time count
  rewrite [residual_eval denominator upper upper⁻¹ time rfl] at actual
  have cancelDenominator := Fraction.Field.inv_mul_cancel _ defined
  have cleared : Evaluation.scalarEval time denominator *
      (upper⁻¹ * Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2) =
        1 - (1 - Evaluation.scalarEval time denominator / upper) ^ count := by
    apply (show Evaluation.scalarEval time denominator *
      (upper⁻¹ * Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2) =
        (1 - (1 - Evaluation.scalarEval time denominator / upper)) *
          Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2 by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans actual
  rewrite [inversePrefix, Evaluation.scalarEval_scale]
  generalize (1 - Evaluation.scalarEval time denominator / upper) ^ count = retainedPower at cleared ⊢
  calc
    _ = (Evaluation.scalarEval time denominator)⁻¹ *
        (Evaluation.scalarEval time denominator *
          (upper⁻¹ * Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2) - 1) := by
      rewrite [show (Evaluation.scalarEval time denominator)⁻¹ *
          (Evaluation.scalarEval time denominator *
            (upper⁻¹ * Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2) - 1) =
          (Evaluation.scalarEval time denominator)⁻¹ * Evaluation.scalarEval time denominator *
            (upper⁻¹ * Evaluation.scalarEval time (powerAndSum (residual denominator upper⁻¹) count).2) -
              (Evaluation.scalarEval time denominator)⁻¹ by ring1, cancelDenominator]
      ring1
    _ = _ := by rewrite [cleared]; ring1

/-- Multiply the same retained prefix by the supplied cached scaled numerator. -/
@[expose] def quotientPrefix (scaledNumerator : CoefficientPolynomial)
    (retained : CoefficientPolynomial × CoefficientPolynomial) : CoefficientPolynomial :=
  Basic.mul scaledNumerator retained.2

/-- A nonempty nonnegative residual prefix bounds its actual retained quotient table below by the scaled numerator. -/
theorem scaledNumerator_le_quotientPrefix (scaledNumerator residual : CoefficientPolynomial)
    (time : Rational) (nonnegative : 0 ≤ Evaluation.scalarEval time scaledNumerator)
    (residualNonnegative : 0 ≤ Evaluation.scalarEval time residual) (count : Nat) (positive : 0 < count)
    (retained : CoefficientPolynomial × CoefficientPolynomial) (original : retained = powerAndSum residual count) :
    Evaluation.scalarEval time scaledNumerator ≤
      Evaluation.scalarEval time (quotientPrefix scaledNumerator retained) := by
  rewrite [quotientPrefix, Evaluation.scalarEval_mul, original]
  exact (Fraction.Field.mul_one_direct _).symm.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (one_le_powerAndSum residual time residualNonnegative positive)
      nonnegative)

/-- The actual finite quotient polynomial has its exact numerator-weighted reciprocal residual. -/
theorem quotientPrefix_error (numerator denominator : CoefficientPolynomial) (upper reciprocal time : Rational)
    (reciprocal_eq : reciprocal = upper⁻¹) (scaledNumerator : CoefficientPolynomial)
    (scaled_eq : scaledNumerator = Basic.scale reciprocal numerator)
    (defined : Evaluation.scalarEval time denominator ≠ 0) (count : Nat)
    (retained : CoefficientPolynomial × CoefficientPolynomial)
    (retained_eq : retained = powerAndSum (residual denominator reciprocal) count) :
    Evaluation.scalarEval time (quotientPrefix scaledNumerator retained) -
        Evaluation.scalarEval time numerator / Evaluation.scalarEval time denominator =
      Evaluation.scalarEval time numerator * (-(Evaluation.scalarEval time denominator)⁻¹ *
        (1 - Evaluation.scalarEval time denominator / upper) ^ count) := by
  have actual := inversePrefix_error denominator upper reciprocal time reciprocal_eq defined count retained retained_eq
  calc
    _ = Evaluation.scalarEval time numerator *
        (Evaluation.scalarEval time (inversePrefix retained reciprocal) -
          (Evaluation.scalarEval time denominator)⁻¹) := by
      rewrite [quotientPrefix, Evaluation.scalarEval_mul, scaled_eq, Evaluation.scalarEval_scale,
        inversePrefix, Evaluation.scalarEval_scale, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := congrArg (fun value => Evaluation.scalarEval time numerator * value) actual

end Purelib.Polynomial.Ascending.Rational.Reciprocal
