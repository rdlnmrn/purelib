module

public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Differential algebra of original rational-function expressions

The constructed coordinate partials obey arithmetic laws on the actual
retained denominator domains. Each law follows from the original sparse
coefficient partials and exact denominator cancellation. These laws permit
scalar readback without unfolding an entire normalized expression builder.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)

private theorem quotientProduct (x y q r dx dy dq dr : Rational) (qNonzero : q ≠ 0) (rNonzero : r ≠ 0) :
    ((dx * y + x * dy) * (q * r) - (x * y) * (dq * r + q * dr)) / ((q * r) * (q * r)) =
      ((dx * q - x * dq) / (q * q)) * (y / r) + (x / q) * ((dy * r - y * dr) / (r * r)) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have rSquare := Fraction.Field.mul_ne_zero_direct rNonzero rNonzero
  have product := Fraction.Field.mul_ne_zero_direct qNonzero rNonzero
  have productSquare := Fraction.Field.mul_ne_zero_direct product product
  apply Fraction.Field.mul_right_cancel_of_ne productSquare
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ productSquare]
  calc
    _ = (dx * q - x * dq) * y * r + x * q * (dy * r - y * dr) := by ring1
    _ = (((dx * q - x * dq) / (q * q)) * (q * q)) * ((y / r) * r) * r +
        ((x / q) * q) * q * (((dy * r - y * dr) / (r * r)) * (r * r)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ qSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ rNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ qNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ rSquare]
      rfl
    _ = _ := by ring1

/-- The actual constructed coordinate partial of a retained rational product obeys the product rule. -/
theorem derivative_eval_mul (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (derivative index (mul left right)).eval environment =
      (derivative index left).eval environment * right.eval environment +
        left.eval environment * (derivative index right).eval environment := by
  rewrite [eval_derivative, eval_derivative, eval_derivative]
  dsimp only [mul]
  rewrite [Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_mul, Sparse.eval_mul]
  exact quotientProduct _ _ _ _ _ _ _ _ leftDefined rightDefined

private theorem quotientSum (x y q r dx dy dq dr : Rational) (qNonzero : q ≠ 0) (rNonzero : r ≠ 0) :
    (((dx * r + x * dr) + (dy * q + y * dq)) * (q * r) -
      (x * r + y * q) * (dq * r + q * dr)) / ((q * r) * (q * r)) =
        (dx * q - x * dq) / (q * q) + (dy * r - y * dr) / (r * r) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have rSquare := Fraction.Field.mul_ne_zero_direct rNonzero rNonzero
  have product := Fraction.Field.mul_ne_zero_direct qNonzero rNonzero
  have productSquare := Fraction.Field.mul_ne_zero_direct product product
  apply Fraction.Field.mul_right_cancel_of_ne productSquare
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ productSquare]
  calc
    _ = (dx * q - x * dq) * (r * r) + (dy * r - y * dr) * (q * q) := by ring1
    _ = (((dx * q - x * dq) / (q * q)) * (q * q)) * (r * r) +
        (((dy * r - y * dr) / (r * r)) * (r * r)) * (q * q) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ qSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ rSquare]
      rfl
    _ = _ := by ring1

/-- The actual constructed coordinate partial of a retained rational sum obeys the sum rule. -/
theorem derivative_eval_add (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (derivative index (add left right)).eval environment =
      (derivative index left).eval environment + (derivative index right).eval environment := by
  rewrite [eval_derivative, eval_derivative, eval_derivative]
  dsimp only [add]
  rewrite [Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_partial_mul, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  exact quotientSum _ _ _ _ _ _ _ _ leftDefined rightDefined

/-- The actual constructed coordinate partial of a retained numerator negation negates its original derivative. -/
theorem derivative_eval_neg (index : Fin 2) (environment : Fin 2 → Rational) (input : RationalFunction 2) :
    (derivative index (neg input)).eval environment = -(derivative index input).eval environment := by
  rewrite [eval_derivative, eval_derivative]
  dsimp only [neg]
  rewrite [Sparse.eval_partial_neg, Sparse.eval_neg]
  calc
    _ = (-((Sparse.derivative index input.numerator).eval environment * input.denominator.eval environment -
        input.numerator.eval environment * (Sparse.derivative index input.denominator).eval environment)) /
          (input.denominator.eval environment * input.denominator.eval environment) := by
      apply congrArg (fun value : Rational => value /
        (input.denominator.eval environment * input.denominator.eval environment))
      ring1
    _ = _ := Fraction.Compatibility.negativeDiv _ _

/-- The actual constructed coordinate partial of a retained difference subtracts its original two derivatives. -/
theorem derivative_eval_sub (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (derivative index (sub left right)).eval environment =
      (derivative index left).eval environment - (derivative index right).eval environment := by
  rewrite [sub, derivative_eval_add _ _ _ _ leftDefined (defined_neg _ _ rightDefined), derivative_eval_neg]
  rfl

/-- A retained polynomial quotient's actual coordinate derivative reads the original polynomial partial. -/
theorem derivative_eval_ofPolynomial (index : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) :
    (derivative index (ofPolynomial input)).eval environment = (Sparse.derivative index input).eval environment := by
  rewrite [eval_derivative]
  dsimp only [ofPolynomial]
  rewrite [Sparse.eval_partial_constant, Sparse.eval_constant]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational) * 1 = 1 by decide,
    show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- The actual polynomial quotient derivative retains a literal unit denominator table. -/
theorem derivative_denominator_ofPolynomial (index : Fin 2) (input : Sparse Rational 2) :
    (derivative index (ofPolynomial input)).denominator = Sparse.constant 1 := by
  change Sparse.mul (Sparse.constant (arity := 2) (1 : Rational)) (Sparse.constant 1) = Sparse.constant 1
  rfl

/-- The actual coordinate derivative of a displayed constant is zero. -/
theorem derivative_eval_constant (index : Fin 2) (environment : Fin 2 → Rational) (value : Rational) :
    (derivative index (constant value : RationalFunction 2)).eval environment = 0 :=
  (derivative_eval_ofPolynomial index environment _).trans (Sparse.eval_partial_constant index environment value)

/-- An original coordinate's actual retained partial is one in that coordinate and zero in the other. -/
theorem derivative_eval_coordinate (environment : Fin 2 → Rational) :
    ∀ (index direction : Fin 2), (derivative direction (coordinate index)).eval environment =
      if index = direction then 1 else 0 := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  intro index direction
  rcases positions index with rfl | rfl <;> rcases positions direction with rfl | rfl
  · dsimp only [coordinate]
    rewrite [derivative_eval_ofPolynomial, Sparse.atom, Sparse.eval_partial_ofTerms]
    change (1 : Rational) * (1 : Nat) * (1 * (1 * 1)) + 0 = 1
    rewrite [Nat.cast_one]
    decide
  · dsimp only [coordinate]
    rewrite [derivative_eval_ofPolynomial]
    change (0 : Rational) = 0
    rfl
  · dsimp only [coordinate]
    rewrite [derivative_eval_ofPolynomial]
    change (0 : Rational) = 0
    rfl
  · dsimp only [coordinate]
    rewrite [derivative_eval_ofPolynomial, Sparse.atom, Sparse.eval_partial_ofTerms]
    change (1 : Rational) * (1 : Nat) * (1 * (1 * 1)) + 0 = 1
    rewrite [Nat.cast_one]
    decide

private theorem quotientInverse (x q dx dq : Rational) (xNonzero : x ≠ 0) (qNonzero : q ≠ 0) :
    (dq * x - q * dx) / (x * x) = -((dx * q - x * dq) / (q * q)) / ((x / q) * (x / q)) := by
  have xSquare := Fraction.Field.mul_ne_zero_direct xNonzero xNonzero
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have quotientNonzero := Purelib.Algebra.Field.ExplicitField.div_ne_zero xNonzero qNonzero
  have quotientSquare := Fraction.Field.mul_ne_zero_direct quotientNonzero quotientNonzero
  apply Fraction.Field.mul_right_cancel_of_ne quotientSquare
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ quotientSquare]
  calc
    _ = ((dq * x - q * dx) / (x * x)) * ((x * x) / (q * q)) :=
      congrArg (fun value : Rational => ((dq * x - q * dx) / (x * x)) * value)
        (Fraction.Field.div_mul_div_direct _ _ _ _)
    _ = (dq * x - q * dx) / (q * q) :=
      Fraction.Compatibility.div_mul_div_telescope _ _ _ xSquare qSquare
    _ = (- (dx * q - x * dq)) / (q * q) := by
      apply congrArg (fun value : Rational => value / (q * q))
      ring1
    _ = _ := Fraction.Compatibility.negativeDiv _ _

/-- The actual derivative of a retained reciprocal is the inverse rule on its original nonzero domain. -/
theorem derivative_eval_inv (index : Fin 2) (environment : Fin 2 → Rational) (input : RationalFunction 2)
    (defined : input.Defined environment) (nonzero : input.eval environment ≠ 0) :
    (derivative index (inv input)).eval environment =
      -(derivative index input).eval environment / (input.eval environment * input.eval environment) := by
  rewrite [eval_derivative, eval_derivative]
  dsimp only [inv, eval]
  exact quotientInverse _ _ _ _ (defined_inv environment input nonzero) defined

private theorem quotientRule (x q dx dq : Rational) (qNonzero : q ≠ 0) :
    dx * q⁻¹ + x * (-dq / (q * q)) = (dx * q - x * dq) / (q * q) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  apply Fraction.Field.mul_right_cancel_of_ne qSquare
  calc
    _ = dx * (q⁻¹ * q) * q - x * ((dq / (q * q)) * (q * q)) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = dx * q - x * dq := by
      rewrite [Fraction.Field.inv_mul_cancel q qNonzero, Fraction.Field.div_mul_cancel_of_ne _ _ qSquare]
      ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ qSquare).symm

/-- The actual derivative of a displayed quotient is the quotient rule for its two original rational-function owners. -/
theorem derivative_eval_div (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) (rightNonzero : right.eval environment ≠ 0) :
    (derivative index (div left right)).eval environment =
      ((derivative index left).eval environment * right.eval environment -
        left.eval environment * (derivative index right).eval environment) /
          (right.eval environment * right.eval environment) := by
  rewrite [div, derivative_eval_mul _ _ _ _ leftDefined (defined_inv _ _ rightNonzero),
    eval_inv _ _ rightDefined rightNonzero, derivative_eval_inv _ _ _ rightDefined rightNonzero]
  exact quotientRule _ _ _ _ rightNonzero

private theorem secondPartial (first second : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    ((input.derivative second).derivative first).eval environment =
      (((Sparse.derivative first (Sparse.derivative second input.numerator)).eval environment *
          input.denominator.eval environment +
        (Sparse.derivative second input.numerator).eval environment *
          (Sparse.derivative first input.denominator).eval environment -
        ((Sparse.derivative first input.numerator).eval environment *
            (Sparse.derivative second input.denominator).eval environment +
          input.numerator.eval environment *
            (Sparse.derivative first (Sparse.derivative second input.denominator)).eval environment)) *
          (input.denominator.eval environment * input.denominator.eval environment) -
        ((Sparse.derivative second input.numerator).eval environment * input.denominator.eval environment -
          input.numerator.eval environment * (Sparse.derivative second input.denominator).eval environment) *
          ((Sparse.derivative first input.denominator).eval environment * input.denominator.eval environment +
            input.denominator.eval environment * (Sparse.derivative first input.denominator).eval environment)) /
        ((input.denominator.eval environment * input.denominator.eval environment) *
          (input.denominator.eval environment * input.denominator.eval environment)) := by
  rewrite [eval_derivative]
  dsimp only [derivative]
  simp only [Sparse.eval_partial_sub, Sparse.eval_partial_mul, Sparse.eval_sub, Sparse.eval_mul,
    -eq_self, -iff_self]
  rfl

/-- The actual second quotient numerator in its original ordered scalar readings. -/
private def secondNumerator (n q nx qx ny qy nxy qxy : Rational) : Rational :=
  (nxy * q + ny * qx - (nx * qy + n * qxy)) * (q * q) -
    (ny * q - n * qy) * (qx * q + q * qx)

/-- The actual second rational partial reads the same original numerator and denominator variations. -/
private theorem secondPartial_reading (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    ((input.derivative inner).derivative outer).eval environment =
      secondNumerator (input.numerator.eval environment) (input.denominator.eval environment)
        ((input.numerator.derivative outer).eval environment) ((input.denominator.derivative outer).eval environment)
        ((input.numerator.derivative inner).eval environment) ((input.denominator.derivative inner).eval environment)
        (((input.numerator.derivative inner).derivative outer).eval environment)
        (((input.denominator.derivative inner).derivative outer).eval environment) /
      ((input.denominator.eval environment * input.denominator.eval environment) *
        (input.denominator.eval environment * input.denominator.eval environment)) := secondPartial _ _ _ _

/-- The original second product quotient numerator splits into four ordered rational Leibniz numerators. -/
private theorem secondNumerator_product
    (n q m r nx qx mx rx ny qy my ry nxy qxy mxy rxy : Rational) :
    secondNumerator (n * m) (q * r) (nx * m + n * mx) (qx * r + q * rx)
      (ny * m + n * my) (qy * r + q * ry)
      (nxy * m + ny * mx + (nx * my + n * mxy))
      (qxy * r + qy * rx + (qx * ry + q * rxy)) =
    secondNumerator n q nx qx ny qy nxy qxy * m * (r * r * r) +
      (ny * q - n * qy) * (mx * r - m * rx) * (q * q) * (r * r) +
      ((nx * q - n * qx) * (my * r - m * ry) * (q * q) * (r * r) +
        n * secondNumerator m r mx rx my ry mxy rxy * (q * q * q)) := by
  dsimp only [secondNumerator]
  ring1

/-- Nonzero original denominator factors cancel in the actual second product quotient. -/
private theorem quotientSecondProduct
    (n q m r nx qx mx rx ny qy my ry nxy qxy mxy rxy : Rational)
    (qNonzero : q ≠ 0) (rNonzero : r ≠ 0) :
    secondNumerator (n * m) (q * r) (nx * m + n * mx) (qx * r + q * rx)
      (ny * m + n * my) (qy * r + q * ry)
      (nxy * m + ny * mx + (nx * my + n * mxy))
      (qxy * r + qy * rx + (qx * ry + q * rxy)) /
      (((q * r) * (q * r)) * ((q * r) * (q * r))) =
    (secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q))) * (m / r) +
      ((ny * q - n * qy) / (q * q)) * ((mx * r - m * rx) / (r * r)) +
      (((nx * q - n * qx) / (q * q)) * ((my * r - m * ry) / (r * r)) +
        (n / q) * (secondNumerator m r mx rx my ry mxy rxy / ((r * r) * (r * r)))) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have rSquare := Fraction.Field.mul_ne_zero_direct rNonzero rNonzero
  have qFourth := Fraction.Field.mul_ne_zero_direct qSquare qSquare
  have rFourth := Fraction.Field.mul_ne_zero_direct rSquare rSquare
  have product := Fraction.Field.mul_ne_zero_direct qNonzero rNonzero
  have productSquare := Fraction.Field.mul_ne_zero_direct product product
  have productFourth := Fraction.Field.mul_ne_zero_direct productSquare productSquare
  apply Fraction.Field.mul_right_cancel_of_ne productFourth
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ productFourth, secondNumerator_product]
  calc
    _ = (((secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q))) *
          ((q * q) * (q * q))) * ((m / r) * r)) * (r * r * r) +
        (((ny * q - n * qy) / (q * q)) * (q * q)) *
          (((mx * r - m * rx) / (r * r)) * (r * r)) * (q * q) * (r * r) +
        ((((nx * q - n * qx) / (q * q)) * (q * q)) *
          (((my * r - m * ry) / (r * r)) * (r * r)) * (q * q) * (r * r) +
          ((n / q) * q) * ((secondNumerator m r mx rx my ry mxy rxy / ((r * r) * (r * r))) *
            ((r * r) * (r * r))) * (q * q * q)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ qFourth,
        Fraction.Field.div_mul_cancel_of_ne _ _ rNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ qSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ rSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ qSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ rSquare,
        Fraction.Field.div_mul_cancel_of_ne _ _ qNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ rFourth]
      rfl
    _ = _ := by ring1

/-- The actual second partial of the original rational product has its four ordered Leibniz readings.

The original numerator and denominator convolutions supply their actual
second partials. Cancellation uses both retained denominator domains,
without replacing either rational-function owner.
-/
theorem derivative_eval_second_mul (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (((mul left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment * right.eval environment +
        (left.derivative inner).eval environment * (right.derivative outer).eval environment +
      ((left.derivative outer).eval environment * (right.derivative inner).eval environment +
        left.eval environment * ((right.derivative inner).derivative outer).eval environment) := by
  rewrite [secondPartial_reading, secondPartial_reading, secondPartial_reading,
    eval_derivative, eval_derivative, eval_derivative, eval_derivative]
  dsimp only [mul, eval]
  rewrite [Sparse.eval_partial_second_mul, Sparse.eval_partial_second_mul,
    Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_mul, Sparse.eval_mul]
  exact quotientSecondProduct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftDefined rightDefined

/-- The retained polynomial quotient's actual second partial is its original ordered sparse second reading. -/
theorem derivative_eval_second_ofPolynomial (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) :
    (((ofPolynomial input).derivative inner).derivative outer).eval environment =
      ((input.derivative inner).derivative outer).eval environment := by
  rewrite [secondPartial_reading]
  dsimp only [ofPolynomial, secondNumerator]
  rewrite [Sparse.eval_partial_second_constant, Sparse.eval_partial_constant,
    Sparse.eval_partial_constant, Sparse.eval_constant]
  change _ / (1 : Rational) = _
  rewrite [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- The actual ordered second partial of a displayed rational constant is zero. -/
theorem derivative_eval_second_constant (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (value : Rational) :
    (((constant value : RationalFunction 2).derivative inner).derivative outer).eval environment = 0 :=
  (derivative_eval_second_ofPolynomial outer inner environment _).trans
    (Sparse.eval_partial_second_constant outer inner environment value)

/-- Every actual ordered second partial of an original linear coordinate is zero. -/
theorem derivative_eval_second_coordinate (environment : Fin 2 → Rational)
    (index outer inner : Fin 2) : (((coordinate index).derivative inner).derivative outer).eval environment = 0 := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions index with rfl | rfl <;> rcases positions outer with rfl | rfl <;>
    rcases positions inner with rfl | rfl
  all_goals
    dsimp only [coordinate]
    rewrite [derivative_eval_second_ofPolynomial]
    change (0 : Rational) = 0
    rfl

/-- The original sum quotient's second numerator reads the same two second quotient numerators. -/
private theorem secondNumerator_sum
    (n q m r nx qx mx rx ny qy my ry nxy qxy mxy rxy : Rational) :
    secondNumerator (n * r + m * q) (q * r)
      (nx * r + n * rx + (mx * q + m * qx)) (qx * r + q * rx)
      (ny * r + n * ry + (my * q + m * qy)) (qy * r + q * ry)
      ((nxy * r + ny * rx + (nx * ry + n * rxy)) +
        (mxy * q + my * qx + (mx * qy + m * qxy)))
      (qxy * r + qy * rx + (qx * ry + q * rxy)) =
      secondNumerator n q nx qx ny qy nxy qxy * ((r * r) * (r * r)) +
        secondNumerator m r mx rx my ry mxy rxy * ((q * q) * (q * q)) := by
  dsimp only [secondNumerator]
  ring1

/-- The original nonzero denominator factors cancel in the second quotient sum. -/
private theorem quotientSecondSum
    (n q m r nx qx mx rx ny qy my ry nxy qxy mxy rxy : Rational)
    (qNonzero : q ≠ 0) (rNonzero : r ≠ 0) :
    secondNumerator (n * r + m * q) (q * r)
      (nx * r + n * rx + (mx * q + m * qx)) (qx * r + q * rx)
      (ny * r + n * ry + (my * q + m * qy)) (qy * r + q * ry)
      ((nxy * r + ny * rx + (nx * ry + n * rxy)) +
        (mxy * q + my * qx + (mx * qy + m * qxy)))
      (qxy * r + qy * rx + (qx * ry + q * rxy)) /
      (((q * r) * (q * r)) * ((q * r) * (q * r))) =
    secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q)) +
      secondNumerator m r mx rx my ry mxy rxy / ((r * r) * (r * r)) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have rSquare := Fraction.Field.mul_ne_zero_direct rNonzero rNonzero
  have qFourth := Fraction.Field.mul_ne_zero_direct qSquare qSquare
  have rFourth := Fraction.Field.mul_ne_zero_direct rSquare rSquare
  have product := Fraction.Field.mul_ne_zero_direct qNonzero rNonzero
  have productSquare := Fraction.Field.mul_ne_zero_direct product product
  have productFourth := Fraction.Field.mul_ne_zero_direct productSquare productSquare
  apply Fraction.Field.mul_right_cancel_of_ne productFourth
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ productFourth, secondNumerator_sum]
  calc
    _ = ((secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q))) *
        ((q * q) * (q * q))) * ((r * r) * (r * r)) +
      ((secondNumerator m r mx rx my ry mxy rxy / ((r * r) * (r * r))) *
        ((r * r) * (r * r))) * ((q * q) * (q * q)) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ qFourth,
        Fraction.Field.div_mul_cancel_of_ne _ _ rFourth]
      rfl
    _ = _ := by ring1

/-- The original rational sum's actual ordered second partial is the sum of the same two second partials.

The original sparse numerator sum and denominator product remain intact.
Their actual second variations and the retained denominator domains give
the exact quotient cancellation.
-/
theorem derivative_eval_second_add (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (((add left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment +
        ((right.derivative inner).derivative outer).eval environment := by
  rewrite [secondPartial_reading, secondPartial_reading, secondPartial_reading]
  dsimp only [add]
  rewrite [Sparse.eval_partial_second_add, Sparse.eval_partial_second_mul, Sparse.eval_partial_second_mul,
    Sparse.eval_partial_second_mul, Sparse.eval_partial_add, Sparse.eval_partial_add,
    Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  exact quotientSecondSum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftDefined rightDefined

/-- The actual second partial of the original rational numerator negation negates its original second reading. -/
theorem derivative_eval_second_neg (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    (((neg input).derivative inner).derivative outer).eval environment =
      -((input.derivative inner).derivative outer).eval environment := by
  rewrite [secondPartial_reading, secondPartial_reading]
  dsimp only [neg]
  rewrite [Sparse.eval_partial_second_neg, Sparse.eval_partial_neg, Sparse.eval_partial_neg, Sparse.eval_neg]
  calc
    _ = -(secondNumerator (input.numerator.eval environment) (input.denominator.eval environment)
        ((input.numerator.derivative outer).eval environment) ((input.denominator.derivative outer).eval environment)
        ((input.numerator.derivative inner).eval environment) ((input.denominator.derivative inner).eval environment)
        (((input.numerator.derivative inner).derivative outer).eval environment)
        (((input.denominator.derivative inner).derivative outer).eval environment)) /
      ((input.denominator.eval environment * input.denominator.eval environment) *
        (input.denominator.eval environment * input.denominator.eval environment)) := by
      apply congrArg (fun value : Rational => value /
        ((input.denominator.eval environment * input.denominator.eval environment) *
          (input.denominator.eval environment * input.denominator.eval environment)))
      dsimp only [secondNumerator]
      ring1
    _ = _ := Fraction.Compatibility.negativeDiv _ _

/-- The actual second partial of the retained rational difference subtracts its original two second readings. -/
theorem derivative_eval_second_sub (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (((sub left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment -
        ((right.derivative inner).derivative outer).eval environment := by
  rewrite [sub, derivative_eval_second_add _ _ _ _ _ leftDefined (defined_neg _ _ rightDefined),
    derivative_eval_second_neg]
  rfl

/-- The actual first quotient partial satisfies the original differentiated numerator equation. -/
private theorem quotientFirstRelation (n q nx qx : Rational) (nonzero : q ≠ 0) :
    ((nx * q - n * qx) / (q * q)) * q + (n / q) * qx = nx := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  calc
    _ = (((nx * q - n * qx) / (q * q)) * (q * q)) * q +
      ((n / q) * q) * qx * q := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1

/-- The actual second quotient partial satisfies the original twice differentiated numerator equation. -/
private theorem quotientSecondRelation (n q nx qx ny qy nxy qxy : Rational) (nonzero : q ≠ 0) :
    (secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q))) * q +
      ((ny * q - n * qy) / (q * q)) * qx +
      (((nx * q - n * qx) / (q * q)) * qy + (n / q) * qxy) = nxy := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have fourth := Fraction.Field.mul_ne_zero_direct square square
  apply Fraction.Field.mul_right_cancel_of_ne fourth
  calc
    _ = ((secondNumerator n q nx qx ny qy nxy qxy / ((q * q) * (q * q))) *
        ((q * q) * (q * q))) * q +
      (((ny * q - n * qy) / (q * q)) * (q * q)) * qx * (q * q) +
      ((((nx * q - n * qx) / (q * q)) * (q * q)) * qy * (q * q) +
        ((n / q) * q) * qxy * (q * q * q)) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ fourth,
        Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      dsimp only [secondNumerator]
      ring1

/-- The original rational partial and denominator variations recover its actual numerator partial.

The equation consumes the same original numerator, denominator and point
readings. Its domain witness cancels only that original denominator.
-/
theorem derivative_eval_denominator (direction : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) :
    (input.derivative direction).eval environment * input.denominator.eval environment +
      input.eval environment * (input.denominator.derivative direction).eval environment =
        (input.numerator.derivative direction).eval environment := by
  rewrite [eval_derivative]
  exact quotientFirstRelation _ _ _ _ defined

/-- The actual ordered second quotient partial recovers the original ordered second numerator variation.

Both first quotient variations and both original denominator variations
retain their order. The same actual second denominator partial contributes
the fourth term, and the retained original denominator domain cancels its
fourth power.
-/
theorem derivative_eval_second_denominator (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) :
    ((input.derivative inner).derivative outer).eval environment * input.denominator.eval environment +
      (input.derivative inner).eval environment * (input.denominator.derivative outer).eval environment +
      ((input.derivative outer).eval environment * (input.denominator.derivative inner).eval environment +
        input.eval environment * ((input.denominator.derivative inner).derivative outer).eval environment) =
      ((input.numerator.derivative inner).derivative outer).eval environment := by
  rewrite [secondPartial_reading, eval_derivative, eval_derivative]
  exact quotientSecondRelation _ _ _ _ _ _ _ _ defined

/-- Original forward and reciprocal quotient equations give the actual second reciprocal product relation. -/
private theorem reciprocalSecondRelation
    (n q nx qx ny qy nxy qxy f fx fy fxy h hx hy hxy : Rational) (qNonzero : q ≠ 0)
    (value : f * q = n) (first : fx * q + f * qx = nx) (second : fy * q + f * qy = ny)
    (mixed : fxy * q + fy * qx + (fx * qy + f * qxy) = nxy)
    (inverseValue : h * n = q) (inverseFirst : hx * n + h * nx = qx)
    (inverseSecond : hy * n + h * ny = qy)
    (inverseMixed : hxy * n + hy * nx + (hx * ny + h * nxy) = qxy) :
    hxy * f + hy * fx + (hx * fy + h * fxy) = 0 := by
  have inverse : h * f = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne qNonzero
    calc
      _ = h * (f * q) := by ring1
      _ = q := by rewrite [value]; exact inverseValue
      _ = _ := by ring1
  have firstZero : hx * f + h * fx = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne qNonzero
    calc
      _ = (hx * n + h * nx - qx) + (1 - h * f) * qx := by
        rewrite [← value, ← first]
        ring1
      _ = _ := by rewrite [inverseFirst, inverse]; ring1
  have secondZero : hy * f + h * fy = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne qNonzero
    calc
      _ = (hy * n + h * ny - qy) + (1 - h * f) * qy := by
        rewrite [← value, ← second]
        ring1
      _ = _ := by rewrite [inverseSecond, inverse]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne qNonzero
  calc
    _ = (hxy * n + hy * nx + (hx * ny + h * nxy) - qxy) -
        (hy * f + h * fy) * qx - (hx * f + h * fx) * qy + (1 - h * f) * qxy := by
      rewrite [← value, ← first, ← second, ← mixed]
      ring1
    _ = _ := by rewrite [inverseMixed, firstZero, secondZero, inverse]; ring1

/-- The actual reciprocal and original quotient satisfy the second differentiated product identity.

Both sets of partials come from their original swapped numerator and
denominator owners. The genuine first and second quotient equations derive
the zero product variation on their same retained nonzero domains.
-/
theorem derivative_eval_second_inv_relation (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) (nonzero : input.eval environment ≠ 0) :
    (((inv input).derivative inner).derivative outer).eval environment * input.eval environment +
      ((inv input).derivative inner).eval environment * (input.derivative outer).eval environment +
      (((inv input).derivative outer).eval environment * (input.derivative inner).eval environment +
        (inv input).eval environment * ((input.derivative inner).derivative outer).eval environment) = 0 := by
  have inverseDefined := defined_inv environment input nonzero
  exact reciprocalSecondRelation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ defined
    (Fraction.Field.div_mul_cancel_of_ne _ _ defined)
    (derivative_eval_denominator outer environment input defined)
    (derivative_eval_denominator inner environment input defined)
    (derivative_eval_second_denominator outer inner environment input defined)
    (Fraction.Field.div_mul_cancel_of_ne _ _ inverseDefined)
    (derivative_eval_denominator outer environment (inv input) inverseDefined)
    (derivative_eval_denominator inner environment (inv input) inverseDefined)
    (derivative_eval_second_denominator outer inner environment (inv input) inverseDefined)

/-- A scalar reciprocal's original second product equation gives its cubic-denominator reading. -/
private theorem reciprocalSecondQuotient (f fx fy fxy hxy : Rational) (nonzero : f ≠ 0)
    (relation : hxy * f + (-(fy / (f * f))) * fx +
      ((-(fx / (f * f))) * fy + f⁻¹ * fxy) = 0) :
    hxy = (fx * fy + fy * fx - f * fxy) / (f * f * f) := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have cube := Fraction.Field.mul_ne_zero_direct square nonzero
  have isolated : hxy * f = (fy / (f * f)) * fx + (fx / (f * f)) * fy - f⁻¹ * fxy := by
    calc
      _ = (hxy * f + (-(fy / (f * f))) * fx +
          ((-(fx / (f * f))) * fy + f⁻¹ * fxy)) +
        ((fy / (f * f)) * fx + (fx / (f * f)) * fy - f⁻¹ * fxy) := by ring1
      _ = _ := by rewrite [relation]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne cube
  calc
    _ = (hxy * f) * (f * f) := by ring1
    _ = ((fy / (f * f)) * (f * f)) * fx + ((fx / (f * f)) * (f * f)) * fy -
        (f⁻¹ * f) * fxy * f := by rewrite [isolated]; ring1
    _ = fx * fy + fy * fx - f * fxy := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ square, Fraction.Field.inv_mul_cancel f nonzero]
      ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ cube).symm

/-- The actual original reciprocal's ordered second partial has its cubic-denominator inverse reading.

The numerator contains both ordered first-partial products and the same
original second partial. Its proof derives the differentiated reciprocal
product relation from the actual swapped coefficient owners before cancelling
the original nonzero quotient reading.
-/
theorem derivative_eval_second_inv (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) (nonzero : input.eval environment ≠ 0) :
    (((inv input).derivative inner).derivative outer).eval environment =
      ((input.derivative outer).eval environment * (input.derivative inner).eval environment +
        (input.derivative inner).eval environment * (input.derivative outer).eval environment -
        input.eval environment * ((input.derivative inner).derivative outer).eval environment) /
      (input.eval environment * input.eval environment * input.eval environment) := by
  have relation := derivative_eval_second_inv_relation outer inner environment input defined nonzero
  rewrite [derivative_eval_inv inner environment input defined nonzero,
    derivative_eval_inv outer environment input defined nonzero,
    eval_inv environment input defined nonzero,
    Fraction.Compatibility.negativeDiv, Fraction.Compatibility.negativeDiv] at relation
  exact reciprocalSecondQuotient _ _ _ _ _ nonzero relation

/-- The original quotient's actual ordered second partial reads the genuine second product with its same reciprocal.

The original two denominator witnesses and the nonzero divisor reading
admit the displayed reciprocal. Its actual second variation supplies the
last Leibniz occurrence without replacing the source quotient owner.
-/
theorem derivative_eval_second_div (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) (rightNonzero : right.eval environment ≠ 0) :
    (((div left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment * (right.eval environment)⁻¹ +
        (left.derivative inner).eval environment *
          (-(right.derivative outer).eval environment / (right.eval environment * right.eval environment)) +
      ((left.derivative outer).eval environment *
          (-(right.derivative inner).eval environment / (right.eval environment * right.eval environment)) +
        left.eval environment *
          (((right.derivative outer).eval environment * (right.derivative inner).eval environment +
            (right.derivative inner).eval environment * (right.derivative outer).eval environment -
            right.eval environment * ((right.derivative inner).derivative outer).eval environment) /
            (right.eval environment * right.eval environment * right.eval environment))) := by
  rewrite [div, derivative_eval_second_mul _ _ _ _ _ leftDefined (defined_inv _ _ rightNonzero),
    eval_inv _ _ rightDefined rightNonzero, derivative_eval_inv _ _ _ rightDefined rightNonzero,
    derivative_eval_inv _ _ _ rightDefined rightNonzero,
    derivative_eval_second_inv _ _ _ _ rightDefined rightNonzero]
  rfl

/-- A scalar inverse's actual first reading has zero product variation with its same nonzero value. -/
private theorem inverseFirstRelation (value variation : Rational) (nonzero : value ≠ 0) :
    (-(variation / (value * value))) * value + value⁻¹ * variation = 0 := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  calc
    _ = -((variation / (value * value)) * (value * value)) * value +
      (value⁻¹ * value) * variation * value := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square, Fraction.Field.inv_mul_cancel value nonzero]
      ring1

/-- The original reciprocal and quotient have zero actual first product variation on their same admitted domains. -/
theorem derivative_eval_inv_relation (direction : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) (nonzero : input.eval environment ≠ 0) :
    ((inv input).derivative direction).eval environment * input.eval environment +
      (inv input).eval environment * (input.derivative direction).eval environment = 0 := by
  rewrite [derivative_eval_inv _ _ _ defined nonzero, eval_inv _ _ defined nonzero,
    Fraction.Compatibility.negativeDiv]
  exact inverseFirstRelation _ _ nonzero

/-- Genuine reciprocal product equations recover the original second numerator variation. -/
private theorem quotientSecondProductRelation
    (n nx ny nxy q qx qy qxy h hx hy hxy : Rational)
    (value : h * q = 1) (first : hx * q + h * qx = 0) (second : hy * q + h * qy = 0)
    (mixed : hxy * q + hy * qx + (hx * qy + h * qxy) = 0) :
    (nxy * h + ny * hx + (nx * hy + n * hxy)) * q + (ny * h + n * hy) * qx +
      ((nx * h + n * hx) * qy + (n * h) * qxy) = nxy := by
  calc
    _ = nxy * (h * q) + ny * (hx * q + h * qx) + nx * (hy * q + h * qy) +
      n * (hxy * q + hy * qx + (hx * qy + h * qxy)) := by ring1
    _ = _ := by rewrite [value, first, second, mixed]; ring1

/-- The original rational quotient's actual second partial recovers the original second numerator-owner reading.

Both input quotient owners and their original domains remain arguments.
The original reciprocal's genuine first and second product equations and
the actual product derivative laws derive this quotient equation.
-/
theorem derivative_eval_second_div_relation (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : RationalFunction 2) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) (rightNonzero : right.eval environment ≠ 0) :
    (((div left right).derivative inner).derivative outer).eval environment * right.eval environment +
      ((div left right).derivative inner).eval environment * (right.derivative outer).eval environment +
      (((div left right).derivative outer).eval environment * (right.derivative inner).eval environment +
        (div left right).eval environment * ((right.derivative inner).derivative outer).eval environment) =
      ((left.derivative inner).derivative outer).eval environment := by
  have inverseDefined := defined_inv environment right rightNonzero
  have value : (inv right).eval environment * right.eval environment = 1 := by
    rewrite [eval_inv environment right rightDefined rightNonzero]
    exact Fraction.Field.inv_mul_cancel _ rightNonzero
  rewrite [div, derivative_eval_second_mul _ _ _ _ _ leftDefined inverseDefined,
    derivative_eval_mul _ _ _ _ leftDefined inverseDefined,
    derivative_eval_mul _ _ _ _ leftDefined inverseDefined, eval_mul]
  exact quotientSecondProductRelation _ _ _ _ _ _ _ _ _ _ _ _ value
    (derivative_eval_inv_relation outer environment right rightDefined rightNonzero)
    (derivative_eval_inv_relation inner environment right rightDefined rightNonzero)
    (derivative_eval_second_inv_relation outer inner environment right rightDefined rightNonzero)

/-- The actual two coordinate partials of an original rational expression commute. -/
theorem derivative_eval_commute (first second : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    ((input.derivative second).derivative first).eval environment =
      ((input.derivative first).derivative second).eval environment := by
  rewrite [secondPartial, secondPartial,
    Sparse.eval_partial_commute first second environment input.numerator,
    Sparse.eval_partial_commute first second environment input.denominator]
  apply congrArg (fun value : Rational => value /
    ((input.denominator.eval environment * input.denominator.eval environment) *
      (input.denominator.eval environment * input.denominator.eval environment)))
  ring1

/-- The actual third quotient numerator reads its retained ordered numerator and denominator variations.

The scalar inputs are the original numerator and denominator readings and
their ordered first, second and third variations. The same squared and
fourth-power denominator factors construct the actual third numerator.
-/
private def thirdNumerator
    (n q nx qx ny qy nz qz nxy qxy nxz qxz nyz qyz nxyz qxyz : Rational) : Rational :=
  let u := ny * q - n * qy
  let ux := nxy * q + ny * qx - (nx * qy + n * qxy)
  let uz := nyz * q + ny * qz - (nz * qy + n * qyz)
  let uxz := (nxyz * q + nxy * qz + (nyz * qx + ny * qxz)) -
    (nxz * qy + nx * qyz + (nz * qxy + n * qxyz))
  let square := q * q
  let sx := qx * q + q * qx
  let sz := qz * q + q * qz
  let sxz := qxz * q + qx * qz + (qz * qx + q * qxz)
  let numerator := ux * square - u * sx
  let variation := uxz * square + ux * sz - (uz * sx + u * sxz)
  variation * (square * square) - numerator * (sz * square + square * sz)

/-- The original third rational partial reads the genuine higher partials of its same numerator and denominator.

The original sparse second product and subtraction laws differentiate the
retained quotient numerator twice. The resulting scalar formula reads the
same actual ordered partials and original eighth-power denominator.
-/
private theorem thirdPartial (outer middle inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    (((input.derivative inner).derivative middle).derivative outer).eval environment =
      thirdNumerator (input.numerator.eval environment) (input.denominator.eval environment)
        ((input.numerator.derivative middle).eval environment) ((input.denominator.derivative middle).eval environment)
        ((input.numerator.derivative inner).eval environment) ((input.denominator.derivative inner).eval environment)
        ((input.numerator.derivative outer).eval environment) ((input.denominator.derivative outer).eval environment)
        (((input.numerator.derivative inner).derivative middle).eval environment)
        (((input.denominator.derivative inner).derivative middle).eval environment)
        (((input.numerator.derivative middle).derivative outer).eval environment)
        (((input.denominator.derivative middle).derivative outer).eval environment)
        (((input.numerator.derivative inner).derivative outer).eval environment)
        (((input.denominator.derivative inner).derivative outer).eval environment)
        ((((input.numerator.derivative inner).derivative middle).derivative outer).eval environment)
        ((((input.denominator.derivative inner).derivative middle).derivative outer).eval environment) /
      (((input.denominator.eval environment * input.denominator.eval environment) *
        (input.denominator.eval environment * input.denominator.eval environment)) *
      ((input.denominator.eval environment * input.denominator.eval environment) *
        (input.denominator.eval environment * input.denominator.eval environment))) := by
  rewrite [eval_derivative]
  dsimp only [derivative]
  simp only [Sparse.eval_partial_second_sub, Sparse.eval_partial_second_mul,
    Sparse.eval_partial_sub, Sparse.eval_partial_mul, Sparse.eval_sub, Sparse.eval_mul,
    -eq_self, -iff_self]
  rfl

/-- The original third quotient numerator is symmetric in the same two inner coordinate variations.

The shared mixed second and third readings stay fixed. The identity
interchanges both original first variations and their paired outer
variations in the same finite scalar numerator.
-/
private theorem thirdNumerator_commute
    (n q nx qx ny qy nz qz nxy qxy nxz qxz nyz qyz nxyz qxyz : Rational) :
    thirdNumerator n q nx qx ny qy nz qz nxy qxy nxz qxz nyz qyz nxyz qxyz =
      thirdNumerator n q ny qy nx qx nz qz nxy qxy nyz qyz nxz qxz nxyz qxyz := by
  dsimp only [thirdNumerator]
  ring1

/-- Differentiating either order of the same original two rational partials gives identical actual third readings.

The higher sparse insertion and product laws supply the actual ordered third
numerator and denominator partials. Their mixed-partial laws and the finite
quotient numerator identity establish this equality on the original owners.
-/
theorem derivative_eval_commute_after (outer first second : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) :
    (((input.derivative second).derivative first).derivative outer).eval environment =
      (((input.derivative first).derivative second).derivative outer).eval environment := by
  rewrite [thirdPartial, thirdPartial,
    Sparse.eval_partial_commute first second environment input.numerator,
    Sparse.eval_partial_commute first second environment input.denominator,
    Sparse.eval_partial_commute_after outer first second environment input.numerator,
    Sparse.eval_partial_commute_after outer first second environment input.denominator]
  apply congrArg (fun value : Rational => value /
    (((input.denominator.eval environment * input.denominator.eval environment) *
      (input.denominator.eval environment * input.denominator.eval environment)) *
    ((input.denominator.eval environment * input.denominator.eval environment) *
      (input.denominator.eval environment * input.denominator.eval environment))))
  exact thirdNumerator_commute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem powerVariation (value derivative : Rational) (exponent : Nat) :
    (((exponent : Rational) * value ^ (exponent - 1) * derivative) * value + value ^ exponent * derivative) =
      ((exponent + 1 : Nat) : Rational) * value ^ exponent * derivative := by
  cases exponent with
  | zero =>
      simp only [Nat.cast_zero, Nat.cast_one, pow_zero, zero_mul, zero_add, one_mul,
        -eq_self, -iff_self]
      rfl
  | succ exponent =>
      rewrite [Nat.add_sub_cancel, Fraction.Cast.natCast_add_direct (exponent + 1) 1, Nat.cast_one,
        pow_succ]
      ring1

/-- The actual quotient power partial obeys the finite power rule on the original denominator domain. -/
theorem derivative_eval_pow (index : Fin 2) (environment : Fin 2 → Rational) (input : RationalFunction 2)
    (defined : input.Defined environment) (exponent : Nat) :
    ((pow input exponent).derivative index).eval environment =
      (exponent : Rational) * input.eval environment ^ (exponent - 1) *
        (input.derivative index).eval environment := by
  induction exponent with
  | zero =>
      dsimp only [pow]
      rewrite [derivative_eval_constant]
      simp only [Nat.cast_zero, zero_mul, -eq_self, -iff_self]
      rfl
  | succ exponent ih =>
      dsimp only [pow]
      rewrite [derivative_eval_mul index environment _ _ (defined_pow environment input defined exponent) defined,
        ih, eval_pow]
      exact powerVariation _ _ exponent

/-- The two ordered finite power variations combine into the next original power's second reading. -/
private theorem powerSecondVariation (value first second mixed : Rational) (exponent : Nat) :
    (((exponent : Rational) * ((exponent - 1 : Nat) : Rational) * value ^ (exponent - 2) * first * second +
        (exponent : Rational) * value ^ (exponent - 1) * mixed) * value +
      (exponent : Rational) * value ^ (exponent - 1) * second * first +
      ((exponent : Rational) * value ^ (exponent - 1) * first * second + value ^ exponent * mixed)) =
    ((exponent + 1 : Nat) : Rational) * (exponent : Rational) * value ^ (exponent - 1) * first * second +
      ((exponent + 1 : Nat) : Rational) * value ^ exponent * mixed := by
  cases exponent with
  | zero =>
      change (((0 : Rational) * 0 * value ^ 0 * first * second + 0 * value ^ 0 * mixed) * value +
        0 * value ^ 0 * second * first + (0 * value ^ 0 * first * second + value ^ 0 * mixed)) =
        1 * 0 * value ^ 0 * first * second + 1 * value ^ 0 * mixed
      rewrite [pow_zero]
      ring1
  | succ exponent =>
      cases exponent with
      | zero =>
          change (((1 : Rational) * 0 * value ^ 0 * first * second + 1 * value ^ 0 * mixed) * value +
            1 * value ^ 0 * second * first + (1 * value ^ 0 * first * second + value ^ 1 * mixed)) =
            2 * 1 * value ^ 0 * first * second + 2 * value ^ 1 * mixed
          simp only [pow_zero, pow_one, -eq_self, -iff_self]
          ring1
      | succ exponent =>
          change _ = ((exponent + 2 + 1 : Nat) : Rational) * ((exponent + 2 : Nat) : Rational) *
            value ^ (exponent + 2 - 1) * first * second +
            ((exponent + 2 + 1 : Nat) : Rational) * value ^ (exponent + 2) * mixed
          have decrement : exponent + 2 - 1 = exponent + 1 := by omega0
          rewrite [decrement, Nat.add_sub_cancel exponent 2,
            Fraction.Cast.natCast_add_direct (exponent + 2) 1,
            Fraction.Cast.natCast_add_direct exponent 2,
            Fraction.Cast.natCast_add_direct exponent 1, Nat.cast_one,
            pow_succ, pow_succ, pow_succ]
          ring1

/-- The actual ordered second power partial reads the original first and second quotient variations.

Finite induction uses the genuine second product law for the original power
constructor. The zero and unit exponents retain their actual vanishing
factors, so the formula also holds at zero coordinate readings.
-/
theorem derivative_eval_second_pow (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : RationalFunction 2) (defined : input.Defined environment) (exponent : Nat) :
    (((pow input exponent).derivative inner).derivative outer).eval environment =
      (exponent : Rational) * ((exponent - 1 : Nat) : Rational) * input.eval environment ^ (exponent - 2) *
        (input.derivative outer).eval environment * (input.derivative inner).eval environment +
      (exponent : Rational) * input.eval environment ^ (exponent - 1) *
        ((input.derivative inner).derivative outer).eval environment := by
  induction exponent with
  | zero =>
      dsimp only [pow]
      rewrite [derivative_eval_second_constant]
      simp only [Nat.cast_zero, zero_mul, zero_add, -eq_self, -iff_self]
      rfl
  | succ exponent ih =>
      dsimp only [pow]
      rewrite [derivative_eval_second_mul outer inner environment _ _
        (defined_pow environment input defined exponent) defined, ih,
        derivative_eval_pow inner environment input defined exponent,
        derivative_eval_pow outer environment input defined exponent, eval_pow,
        Nat.add_sub_cancel exponent 1, Nat.add_sub_add_right exponent 1 1]
      exact powerSecondVariation _ _ _ _ exponent

end Purelib.RationalFunctions.Multivariate.RationalFunction
