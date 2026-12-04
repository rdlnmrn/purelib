module

public import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Finite geometric models of an original plane polynomial

The same original sparse parameter polynomial is retained outside the
finite recurrence. Each preceding model is consumed once by the next
canonical multiplication and addition. The exact finite remainder concerns
these original coefficient tables, without an infinite series object.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse.Geometric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Construct a finite geometric polynomial through the depth, retaining its original parameter polynomial. -/
@[expose] def sum (parameter : Sparse Rational 2) : Nat → Sparse Rational 2
  | 0 => constant 1
  | depth + 1 => add (constant 1) (mul parameter (sum parameter depth))

/-- At zero depth the original finite geometric model is constant one. -/
theorem sum_zero (parameter : Sparse Rational 2) : sum parameter 0 = constant 1 := rfl

/-- The next original model consumes the actual preceding original coefficient table. -/
theorem sum_succ (parameter : Sparse Rational 2) (depth : Nat) :
    sum parameter (depth + 1) = add (constant 1) (mul parameter (sum parameter depth)) := rfl

/-- Equal original parameter readings give equal actual finite model readings at every retained depth. -/
theorem sum_eval_congr (left right : Sparse Rational 2) (leftEnvironment rightEnvironment : Fin 2 → Rational)
    (same : eval leftEnvironment left = eval rightEnvironment right) (depth : Nat) :
    eval leftEnvironment (sum left depth) = eval rightEnvironment (sum right depth) := by
  induction depth with
  | zero => rewrite [sum_zero, sum_zero, eval_constant, eval_constant]; rfl
  | succ depth induction =>
      rewrite [sum_succ, sum_succ, eval_add, eval_add, eval_constant, eval_constant,
        eval_mul, eval_mul, same, induction]
      rfl

/-- The exact finite geometric remainder belongs to the same original parameter and cached model tables. -/
theorem remainder (parameter : Sparse Rational 2) (environment : Fin 2 → Rational) (depth : Nat) :
    (1 - eval environment parameter) * eval environment (sum parameter depth) =
      1 - (eval environment parameter) ^ (depth + 1) := by
  induction depth with
  | zero =>
      rewrite [sum_zero, eval_constant, pow_one, Fraction.Field.mul_one_direct]
      rfl
  | succ depth induction =>
      rewrite [sum_succ, eval_add, eval_constant, eval_mul]
      calc
        _ = 1 - eval environment parameter + eval environment parameter *
            ((1 - eval environment parameter) * eval environment (sum parameter depth)) := by ring1
        _ = _ := by rewrite [induction, pow_succ]; ring1

/-- The actual next model differs from its preceding original model by the next original parameter power. -/
theorem increment (parameter : Sparse Rational 2) (environment : Fin 2 → Rational) (depth : Nat) :
    eval environment (sum parameter (depth + 1)) - eval environment (sum parameter depth) =
      (eval environment parameter) ^ (depth + 1) := by
  rewrite [sum_succ, eval_add, eval_constant, eval_mul]
  have actual := remainder parameter environment depth
  calc
    _ = 1 - (1 - eval environment parameter) * eval environment (sum parameter depth) := by ring1
    _ = _ := by rewrite [actual]; ring1

/-- A nonnegative original parameter reading makes every actual finite geometric model reading nonnegative. -/
theorem nonnegative (parameter : Sparse Rational 2) (environment : Fin 2 → Rational)
    (positive : 0 ≤ eval environment parameter) (depth : Nat) : 0 ≤ eval environment (sum parameter depth) := by
  induction depth with
  | zero => rewrite [sum_zero, eval_constant]; decide
  | succ depth induction =>
      rewrite [sum_succ, eval_add, eval_constant, eval_mul]
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
        (Arithmetic.mul_nonneg_direct positive induction)).le

/-- Nonnegative original parameter readings make the actual cached models increase with each finite step. -/
theorem increasing (parameter : Sparse Rational 2) (environment : Fin 2 → Rational)
    (positive : 0 ≤ eval environment parameter) (depth : Nat) :
    eval environment (sum parameter depth) ≤ eval environment (sum parameter (depth + 1)) := by
  apply Arithmetic.le_of_sub_nonneg_direct
  rewrite [increment]
  exact Arithmetic.pow_nonneg_direct positive _

/-- The original finite model's difference from the actual rational reciprocal has its exact same finite remainder. -/
theorem reciprocal_difference (parameter : Sparse Rational 2) (environment : Fin 2 → Rational) (depth : Nat)
    (defined : 1 - eval environment parameter ≠ 0) :
    1 / (1 - eval environment parameter) - eval environment (sum parameter depth) =
      (eval environment parameter) ^ (depth + 1) / (1 - eval environment parameter) := by
  have actual := remainder parameter environment depth
  apply Fraction.Field.mul_right_cancel_of_ne defined
  calc
    _ = (1 / (1 - eval environment parameter)) * (1 - eval environment parameter) -
        (1 - eval environment parameter) * eval environment (sum parameter depth) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined, actual,
        Fraction.Field.div_mul_cancel_of_ne _ _ defined]
      ring1

/-- The actual coordinate partial of the next model obeys the original finite multiplication recurrence. -/
theorem partial_succ (parameter : Sparse Rational 2) (environment : Fin 2 → Rational)
    (direction : Fin 2) (depth : Nat) :
    eval environment (derivative direction (sum parameter (depth + 1))) =
      eval environment (derivative direction parameter) * eval environment (sum parameter depth) +
        eval environment parameter * eval environment (derivative direction (sum parameter depth)) := by
  rewrite [sum_succ, eval_partial_add, eval_partial_constant, eval_partial_mul]
  ring1

/-- The actual coordinate derivative of the retained finite model has its exact differentiated geometric remainder.

The original sparse product rule differentiates each actual recurrence
step. Finite induction and the undifferentiated remainder give this law;
no differentiation of a pointwise assumed equality is used.
-/
theorem partial_remainder (parameter : Sparse Rational 2) (environment : Fin 2 → Rational)
    (direction : Fin 2) (depth : Nat) :
    (1 - eval environment parameter) * eval environment (derivative direction (sum parameter depth)) -
        eval environment (derivative direction parameter) * eval environment (sum parameter depth) =
      -((depth + 1 : Nat) : Rational) * (eval environment parameter) ^ depth *
        eval environment (derivative direction parameter) := by
  induction depth with
  | zero =>
      rewrite [sum_zero, eval_partial_constant, eval_constant, pow_zero]
      have one : ((0 + 1 : Nat) : Rational) = 1 := by decide
      rewrite [one]
      ring1
  | succ depth induction =>
      rewrite [partial_succ, sum_succ, eval_add, eval_constant, eval_mul]
      calc
        _ = eval environment parameter *
            ((1 - eval environment parameter) * eval environment (derivative direction (sum parameter depth)) -
              eval environment (derivative direction parameter) * eval environment (sum parameter depth)) +
          eval environment (derivative direction parameter) *
            ((1 - eval environment parameter) * eval environment (sum parameter depth) - 1) := by ring1
        _ = _ := by
          rewrite [induction, remainder, Fraction.Cast.natCast_add_direct (depth + 1) 1, Nat.cast_one, pow_succ]
          ring1

end Purelib.Polynomial.Multivariate.Sparse.Geometric
