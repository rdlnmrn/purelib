module

public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact coordinate partials of retained plane polynomials

The finite terms remain owned by the original sparse polynomial. Coordinate
differentiation multiplies each coefficient by its original exponent and
decrements that coordinate. Canonical insertion retains the same derivative
reading, including cancellation of terms. No function-space derivative is used.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction

namespace Monomial

/-- Read an original exponent by structural traversal, with zero beyond the finite vector. -/
@[expose] def exponent : {arity : Nat} → Monomial arity → Nat → Nat
  | 0, .nil, _ => 0
  | _ + 1, .cons first _, 0 => first
  | _ + 1, .cons _ remaining, index + 1 => exponent remaining index

end Monomial

namespace Term

/-- Differentiate one original two-variable term at its displayed coordinate. -/
@[expose] def derivative (index : Fin 2) (term : Term Rational 2) : Term Rational 2 :=
  let first := term.monomial.exponent 0
  let second := term.monomial.exponent 1
  if index.val = 0 then
    ⟨.cons (first - 1) (.cons second .nil), term.coefficient * (first : Rational)⟩
  else
    ⟨.cons first (.cons (second - 1) .nil), term.coefficient * (second : Rational)⟩

/-- The derivative reading of a term is linear in its retained scalar coefficient. -/
theorem partial_coefficient (index : Fin 2) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (left right : Rational) :
    (derivative index ⟨monomial, left + right⟩).eval environment =
      (derivative index ⟨monomial, left⟩).eval environment +
        (derivative index ⟨monomial, right⟩).eval environment := by
  cases monomial with
  | cons first tail =>
      cases tail with
      | cons second tail =>
          cases tail
          dsimp only [derivative, eval, Monomial.exponent]
          split <;> ring1

/-- A zero coefficient still has zero reading after coordinate differentiation. -/
theorem partial_zero (index : Fin 2) (environment : Fin 2 → Rational) (monomial : Monomial 2) :
    (derivative index ⟨monomial, 0⟩).eval environment = 0 := by
  cases monomial with
  | cons first tail =>
      cases tail with
      | cons second tail =>
          cases tail
          dsimp only [derivative, eval, Monomial.exponent]
          split <;> ring1

private theorem weightedPower_add (value : Rational) (first second : Nat) :
    ((first + second : Nat) : Rational) * value ^ (first + second - 1) =
      (first : Rational) * value ^ (first - 1) * value ^ second +
        value ^ first * (second : Rational) * value ^ (second - 1) := by
  cases first with
  | zero =>
      rewrite [Nat.zero_add]
      simp only [Nat.cast_zero, zero_add, Field.zero_mul_direct, pow_zero,
        Purelib.Data.Rat.Fraction.one_mul, -eq_self, -iff_self]
      rfl
  | succ first =>
      cases second with
      | zero =>
          rewrite [Nat.add_zero]
          simp only [Nat.cast_zero, mul_zero, Field.zero_mul_direct, add_zero, pow_zero, mul_one,
            -eq_self, -iff_self]
          rfl
      | succ second =>
          have exponents : first + 1 + (second + 1) - 1 = first + second + 1 := by omega0
          rewrite [exponents, Cast.natCast_add_direct, Cast.natCast_add_direct first 1,
            Cast.natCast_add_direct second 1, Nat.cast_one]
          simp only [Nat.add_sub_cancel, pow_add, pow_one]
          ring1

/-- Differentiating the complete product term obeys the coordinate product rule. -/
theorem partial_product (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : Term Rational 2) :
    (derivative index ⟨Monomial.add left.monomial right.monomial,
      left.coefficient * right.coefficient⟩).eval environment =
      (derivative index left).eval environment * right.eval environment +
        left.eval environment * (derivative index right).eval environment := by
  cases left with
  | mk leftMonomial leftCoefficient =>
      cases leftMonomial with
      | cons first leftTail =>
          cases leftTail with
          | cons second leftTail =>
              cases leftTail
              cases right with
              | mk rightMonomial rightCoefficient =>
                  cases rightMonomial with
                  | cons third rightTail =>
                      cases rightTail with
                      | cons fourth rightTail =>
                          cases rightTail
                          dsimp only [derivative, eval, Monomial.add, Monomial.eval, Monomial.exponent]
                          by_cases coordinate : index.val = 0
                          · simp only [ite_eq_left coordinate, Monomial.add, Monomial.exponent, Monomial.eval]
                            rewrite [pow_add]
                            calc
                              _ = ((first + third : Nat) : Rational) *
                                  environment 0 ^ (first + third - 1) *
                                    (leftCoefficient * rightCoefficient *
                                      environment (Fin.succ 0) ^ second * environment (Fin.succ 0) ^ fourth) := by ring1
                              _ = _ := by rewrite [weightedPower_add]; ring1
                          · simp only [ite_eq_right coordinate, Monomial.add, Monomial.exponent, Monomial.eval]
                            rewrite [pow_add]
                            calc
                              _ = ((second + fourth : Nat) : Rational) *
                                  environment (Fin.succ 0) ^ (second + fourth - 1) *
                                    (leftCoefficient * rightCoefficient *
                                      environment 0 ^ first * environment 0 ^ third) := by ring1
                              _ = _ := by rewrite [weightedPower_add]; ring1

/-- Negating an original coefficient negates its coordinate derivative reading. -/
theorem partial_negative (index : Fin 2) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (coefficient : Rational) :
    (derivative index ⟨monomial, -coefficient⟩).eval environment =
      -(derivative index ⟨monomial, coefficient⟩).eval environment := by
  dsimp only [derivative, eval]
  split <;> ring1

/-- Two coordinate derivatives of one retained term have the same scalar reading in either order. -/
theorem partial_commute (first second : Fin 2) (environment : Fin 2 → Rational)
    (term : Term Rational 2) :
    (derivative first (derivative second term)).eval environment =
      (derivative second (derivative first term)).eval environment := by
  by_cases firstZero : first.val = 0
  · by_cases secondZero : second.val = 0
    · simp only [derivative, ite_eq_left firstZero, ite_eq_left secondZero, Monomial.exponent,
        eval, -eq_self, -iff_self]
      rfl
    · simp only [derivative, ite_eq_left firstZero, ite_eq_right secondZero, Monomial.exponent, eval]
      ring1
  · by_cases secondZero : second.val = 0
    · simp only [derivative, ite_eq_right firstZero, ite_eq_left secondZero, Monomial.exponent, eval]
      ring1
    · simp only [derivative, ite_eq_right firstZero, ite_eq_right secondZero, Monomial.exponent,
        eval, -eq_self, -iff_self]
      rfl

/-- The actual original term derivatives commute as retained coefficient and exponent data. -/
private theorem derivative_commute (first second : Fin 2) (term : Term Rational 2) :
    derivative first (derivative second term) = derivative second (derivative first term) := by
  by_cases firstZero : first.val = 0
  · by_cases secondZero : second.val = 0
    · simp only [derivative, ite_eq_left firstZero, ite_eq_left secondZero, Monomial.exponent, -eq_self, -iff_self]
      rfl
    · simp only [derivative, ite_eq_left firstZero, ite_eq_right secondZero, Monomial.exponent, -eq_self, -iff_self]
      apply congrArg (Term.mk _)
      ring1
  · by_cases secondZero : second.val = 0
    · simp only [derivative, ite_eq_right firstZero, ite_eq_left secondZero, Monomial.exponent, -eq_self, -iff_self]
      apply congrArg (Term.mk _)
      ring1
    · simp only [derivative, ite_eq_right firstZero, ite_eq_right secondZero, Monomial.exponent, -eq_self, -iff_self]
      rfl

/-- Apply the retained finite list of original coordinate derivatives in its actual execution order. -/
private def iteratedDerivative : List (Fin 2) → Term Rational 2 → Term Rational 2
  | [], term => term
  | direction :: remaining, term => iteratedDerivative remaining (term.derivative direction)

/-- Every finite original term partial reading remains linear in its original coefficient.

The original direction list is retained. Each step changes only its selected
exponent and multiplies the coefficient by that original exponent, so the
remaining reading preserves coefficient addition.
-/
private theorem iterated_coefficient (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (left right : Rational) :
    (iteratedDerivative directions ⟨monomial, left + right⟩).eval environment =
      (iteratedDerivative directions ⟨monomial, left⟩).eval environment +
        (iteratedDerivative directions ⟨monomial, right⟩).eval environment := by
  induction directions generalizing monomial left right with
  | nil => dsimp only [iteratedDerivative, eval]; ring1
  | cons direction remaining ih =>
    dsimp only [iteratedDerivative, derivative]
    split
    · rewrite [show (left + right) * (monomial.exponent 0 : Rational) =
        left * (monomial.exponent 0 : Rational) + right * (monomial.exponent 0 : Rational) by ring1]
      exact ih _ _ _
    · rewrite [show (left + right) * (monomial.exponent 1 : Rational) =
        left * (monomial.exponent 1 : Rational) + right * (monomial.exponent 1 : Rational) by ring1]
      exact ih _ _ _

/-- A zero original coefficient has zero reading after every retained finite partial list. -/
private theorem iterated_zero (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) : (iteratedDerivative directions ⟨monomial, 0⟩).eval environment = 0 := by
  induction directions generalizing monomial with
  | nil => dsimp only [iteratedDerivative, eval]; exact Field.zero_mul_direct _
  | cons direction remaining ih =>
    dsimp only [iteratedDerivative, derivative]
    split <;> rewrite [Field.zero_mul_direct] <;> exact ih _

/-- The original finite partial reading splits a summed exponent coefficient over its two original term factors.

The three displayed exponents describe the original product and its two
coordinate variations. Zero coefficients vanish under every remaining
partial, including the cases where an original exponent is zero.
-/
private theorem iterated_exponent_sum (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (build : Nat → Monomial 2) (first second : Nat) (left right : Rational) :
    (iteratedDerivative directions ⟨build (first + second - 1),
      left * right * ((first + second : Nat) : Rational)⟩).eval environment =
      (iteratedDerivative directions ⟨build (first - 1 + second), left * (first : Rational) * right⟩).eval environment +
        (iteratedDerivative directions ⟨build (first + (second - 1)),
          left * (right * (second : Rational))⟩).eval environment := by
  cases first with
  | zero =>
    cases second with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_zero, Field.zero_mul_direct, mul_zero]
      rewrite [iterated_zero, Fraction.zero_add]
      rfl
    | succ second =>
      simp only [Nat.zero_add, Nat.cast_zero, Nat.add_sub_cancel, mul_zero, Field.zero_mul_direct]
      rewrite [iterated_zero, Fraction.zero_add]
      exact congrArg (fun coefficient : Rational =>
        (iteratedDerivative directions ⟨build second, coefficient⟩).eval environment) (by ring1)
  | succ first =>
    cases second with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, Nat.add_sub_cancel, mul_zero]
      rewrite [iterated_zero, add_zero]
      exact congrArg (fun coefficient : Rational =>
        (iteratedDerivative directions ⟨build first, coefficient⟩).eval environment) (by ring1)
    | succ second =>
      have together : first + 1 + (second + 1) - 1 = first + second + 1 := by omega0
      have leftPart : first + (second + 1) = first + second + 1 := by omega0
      have rightPart : first + 1 + second = first + second + 1 := by omega0
      rewrite [together, Nat.add_sub_cancel first 1, Nat.add_sub_cancel second 1,
        leftPart, rightPart, Cast.natCast_add_direct (first + 1) (second + 1)]
      calc
        _ = (iteratedDerivative directions ⟨build (first + second + 1),
            left * (first + 1 : Nat) * right + left * (right * (second + 1 : Nat))⟩).eval environment :=
          congrArg (fun coefficient : Rational =>
            (iteratedDerivative directions ⟨build (first + second + 1), coefficient⟩).eval environment) (by ring1)
        _ = _ := iterated_coefficient _ _ _ _ _

/-- Differentiating the original term product splits correctly before every remaining finite partial list.

The two original monomials determine the selected exponent sum. Its two
coefficient contributions share the same resulting monomial whenever both
exponents are positive; the zero cases retain their exact zero readings.
-/
private theorem iterated_product (directions : List (Fin 2)) (direction : Fin 2) (environment : Fin 2 → Rational)
    (left right : Term Rational 2) :
    (iteratedDerivative directions (derivative direction
      ⟨Monomial.add left.monomial right.monomial, left.coefficient * right.coefficient⟩)).eval environment =
      (iteratedDerivative directions ⟨Monomial.add (derivative direction left).monomial right.monomial,
        (derivative direction left).coefficient * right.coefficient⟩).eval environment +
      (iteratedDerivative directions ⟨Monomial.add left.monomial (derivative direction right).monomial,
        left.coefficient * (derivative direction right).coefficient⟩).eval environment := by
  cases left with
  | mk leftMonomial leftCoefficient =>
    cases leftMonomial with
    | cons first leftTail =>
      cases leftTail with
      | cons second leftTail =>
        cases leftTail
        cases right with
        | mk rightMonomial rightCoefficient =>
          cases rightMonomial with
          | cons third rightTail =>
            cases rightTail with
            | cons fourth rightTail =>
              cases rightTail
              dsimp only [derivative, Monomial.add, Monomial.exponent]
              by_cases coordinate : direction.val = 0
              · simp only [ite_eq_left coordinate, Monomial.add, Monomial.exponent, -eq_self, -iff_self]
                exact iterated_exponent_sum directions environment
                  (fun exponent => .cons exponent (.cons (second + fourth) .nil)) first third _ _
              · simp only [ite_eq_right coordinate, Monomial.add, Monomial.exponent, -eq_self, -iff_self]
                exact iterated_exponent_sum directions environment
                  (fun exponent => .cons (first + third) (.cons exponent .nil)) second fourth _ _

/-- Negating the same original coefficient negates every retained finite term-partial reading. -/
private theorem iterated_negative (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (coefficient : Rational) :
    (iteratedDerivative directions ⟨monomial, -coefficient⟩).eval environment =
      -(iteratedDerivative directions ⟨monomial, coefficient⟩).eval environment := by
  have sum := (iterated_coefficient directions environment monomial coefficient (-coefficient)).symm
  rewrite [show coefficient + -coefficient = 0 by ring1, iterated_zero] at sum
  calc
    _ = ((iteratedDerivative directions ⟨monomial, coefficient⟩).eval environment +
      (iteratedDerivative directions ⟨monomial, -coefficient⟩).eval environment) -
        (iteratedDerivative directions ⟨monomial, coefficient⟩).eval environment := by ring1
    _ = _ := by rewrite [sum]; ring1

end Term

namespace Terms

/-- Read the derivative of each original term before summing the retained list. -/
@[expose] def partialEval (index : Fin 2) (environment : Fin 2 → Rational)
    (terms : List (Term Rational 2)) : Rational :=
  eval environment (terms.map (Term.derivative index))

/-- Canonical insertion preserves the derivative of the original coefficient sum. -/
theorem partialEval_insert (index : Fin 2) (environment : Fin 2 → Rational)
    (term : Term Rational 2) (terms : List (Term Rational 2)) :
    partialEval index environment (insert term terms) =
      (term.derivative index).eval environment + partialEval index environment terms := by
  induction terms with
  | nil =>
      dsimp only [insert]
      split
      · rename_i zero
        change 0 = (term.derivative index).eval environment + 0
        have same := Term.partial_zero index environment term.monomial
        cases term with
        | mk monomial coefficient =>
            change coefficient = 0 at zero
            subst coefficient
            rewrite [same, add_zero]
            rfl
      · rfl
  | cons first remaining ih =>
      dsimp only [insert]
      split
      · rename_i zero
        have same : (term.derivative index).eval environment = 0 := by
          cases term with
          | mk monomial coefficient =>
              change coefficient = 0 at zero
              subst coefficient
              exact Term.partial_zero index environment monomial
        rewrite [same, zero_add]
        rfl
      · split
        · rfl
        · split
          · rename_i monomialEqual
            split
            · rename_i cancellation
              change partialEval index environment remaining =
                (term.derivative index).eval environment +
                  ((first.derivative index).eval environment + partialEval index environment remaining)
              have combined := Term.partial_coefficient index environment first.monomial
                term.coefficient first.coefficient
              rewrite [cancellation, Term.partial_zero] at combined
              have same : (term.derivative index).eval environment =
                  (Term.derivative index ⟨first.monomial, term.coefficient⟩).eval environment := by
                cases term with
                | mk monomial coefficient =>
                    change monomial = first.monomial at monomialEqual
                    subst monomial
                    rfl
              rewrite [same, ← add_assoc, ← combined, zero_add]
              rfl
            · change (Term.derivative index
                ⟨first.monomial, term.coefficient + first.coefficient⟩).eval environment +
                  partialEval index environment remaining =
                (term.derivative index).eval environment +
                  ((first.derivative index).eval environment + partialEval index environment remaining)
              rewrite [Term.partial_coefficient]
              have same : (term.derivative index).eval environment =
                  (Term.derivative index ⟨first.monomial, term.coefficient⟩).eval environment := by
                cases term with
                | mk monomial coefficient =>
                    change monomial = first.monomial at monomialEqual
                    subst monomial
                    rfl
              rewrite [same, add_assoc]
              rfl
          · change (first.derivative index).eval environment +
                partialEval index environment (insert term remaining) = _
            rewrite [ih]
            change _ = (term.derivative index).eval environment +
              ((first.derivative index).eval environment + partialEval index environment remaining)
            ring1

/-- Accumulation preserves coordinate derivative readings, including canceled coefficients. -/
theorem partialEval_accumulate (index : Fin 2) (environment : Fin 2 → Rational)
    (input result : List (Term Rational 2)) :
    partialEval index environment (accumulate input result) =
      partialEval index environment input + partialEval index environment result := by
  induction input generalizing result with
  | nil => exact (zero_add _).symm
  | cons first remaining ih =>
      change partialEval index environment (accumulate remaining (insert first result)) = _
      rewrite [ih, partialEval_insert]
      change _ = ((first.derivative index).eval environment + partialEval index environment remaining) + _
      ring1

/-- Sum the supplied exact scalar reading over the original retained finite coefficient list. -/
private def foldReading (reading : Term Rational 2 → Rational) : List (Term Rational 2) → Rational
  | [] => 0
  | first :: remaining => reading first + foldReading reading remaining

/-- The original canonical insertion preserves a scalar reading linear in the same original coefficient.

The supplied reading preserves coefficient addition and zero at each
original monomial. These are exactly the conditions needed by canonical
insertion when it combines or cancels original coefficient occurrences.
-/
private theorem foldReading_insert (reading : Term Rational 2 → Rational)
    (linear : ∀ monomial left right, reading ⟨monomial, left + right⟩ =
      reading ⟨monomial, left⟩ + reading ⟨monomial, right⟩)
    (zeroReading : ∀ monomial, reading ⟨monomial, 0⟩ = 0)
    (term : Term Rational 2) (terms : List (Term Rational 2)) :
    foldReading reading (insert term terms) =
      reading term + foldReading reading terms := by
  induction terms with
  | nil =>
      dsimp only [insert]
      split
      · rename_i zero
        change 0 = reading term + 0
        have same := zeroReading term.monomial
        cases term with
        | mk monomial coefficient =>
            change coefficient = 0 at zero
            subst coefficient
            rewrite [same, add_zero]
            rfl
      · rfl
  | cons first remaining ih =>
      dsimp only [insert]
      split
      · rename_i zero
        have same : reading term = 0 := by
          cases term with
          | mk monomial coefficient =>
              change coefficient = 0 at zero
              subst coefficient
              exact zeroReading monomial
        rewrite [same, Fraction.zero_add]
        rfl
      · split
        · rfl
        · split
          · rename_i monomialEqual
            split
            · rename_i cancellation
              change foldReading reading remaining =
                reading term +
                  (reading first +
                    foldReading reading remaining)
              have combined := linear first.monomial
                term.coefficient first.coefficient
              rewrite [cancellation, zeroReading] at combined
              have same : reading term =
                  reading ⟨first.monomial, term.coefficient⟩ := by
                cases term with
                | mk monomial coefficient =>
                    change monomial = first.monomial at monomialEqual
                    subst monomial
                    rfl
              rewrite [same, ← Fraction.add_assoc, ← combined, Fraction.zero_add]
              rfl
            · change reading ⟨first.monomial, term.coefficient + first.coefficient⟩ +
                  foldReading reading remaining =
                reading term +
                  (reading first +
                    foldReading reading remaining)
              rewrite [linear]
              have same : reading term =
                  reading ⟨first.monomial, term.coefficient⟩ := by
                cases term with
                | mk monomial coefficient =>
                    change monomial = first.monomial at monomialEqual
                    subst monomial
                    rfl
              rewrite [same, Fraction.add_assoc]
              rfl
          · change reading first +
                foldReading reading (insert term remaining) = _
            rewrite [ih]
            change _ = reading term +
              (reading first +
                foldReading reading remaining)
            ring1

/-- The original canonical accumulation preserves the same linear scalar reading of the original finite terms.

The original accumulator remains an input. Each insertion consumes its
original term and retained tail, using the same linearity and zero witnesses.
-/
private theorem foldReading_accumulate (reading : Term Rational 2 → Rational)
    (linear : ∀ monomial left right, reading ⟨monomial, left + right⟩ =
      reading ⟨monomial, left⟩ + reading ⟨monomial, right⟩)
    (zeroReading : ∀ monomial, reading ⟨monomial, 0⟩ = 0) (input result : List (Term Rational 2)) :
    foldReading reading (accumulate input result) = foldReading reading input + foldReading reading result := by
  induction input generalizing result with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change foldReading reading (accumulate remaining (insert first result)) = _
    rewrite [ih, foldReading_insert reading linear zeroReading]
    change _ = (reading first + foldReading reading remaining) + _
    ring1

/-- Sum the actual ordered finite term-partial readings of the original retained coefficient list. -/
private def iteratedEval (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (terms : List (Term Rational 2)) : Rational :=
  foldReading (fun term => (Term.iteratedDerivative directions term).eval environment) terms

/-- Original canonical accumulation preserves every retained finite partial reading. -/
private theorem iteratedEval_accumulate (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (input result : List (Term Rational 2)) :
    iteratedEval directions environment (accumulate input result) =
      iteratedEval directions environment input + iteratedEval directions environment result :=
  foldReading_accumulate _ (Term.iterated_coefficient directions environment)
    (Term.iterated_zero directions environment) input result

/-- Original canonical insertion preserves each retained finite term-partial reading. -/
private theorem iteratedEval_insert (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (term : Term Rational 2) (terms : List (Term Rational 2)) :
    iteratedEval directions environment (insert term terms) =
      (Term.iteratedDerivative directions term).eval environment + iteratedEval directions environment terms :=
  foldReading_insert _ (Term.iterated_coefficient directions environment)
    (Term.iterated_zero directions environment) term terms

/-- Read the same original product term after its retained finite partial list. -/
private def productReading (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right : Term Rational 2) : Rational :=
  (Term.iteratedDerivative directions
    ⟨Monomial.add left.monomial right.monomial, left.coefficient * right.coefficient⟩).eval environment

/-- Sum the original pair-product partial readings over the retained second term list. -/
private def termProductEval (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left : Term Rational 2) (right : List (Term Rational 2)) : Rational :=
  foldReading (productReading directions environment left) right

/-- Sum the actual original convolution-pair partial readings over both retained finite term lists. -/
private def productEval (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right : List (Term Rational 2)) : Rational :=
  foldReading (fun term => termProductEval directions environment term right) left

/-- The original pair-product partial reading is linear in its retained right coefficient. -/
private theorem productReading_coefficient_right (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left : Term Rational 2) (monomial : Monomial 2) (first second : Rational) :
    productReading directions environment left ⟨monomial, first + second⟩ =
      productReading directions environment left ⟨monomial, first⟩ +
        productReading directions environment left ⟨monomial, second⟩ := by
  dsimp only [productReading]
  rewrite [show left.coefficient * (first + second) =
    left.coefficient * first + left.coefficient * second by ring1]
  exact Term.iterated_coefficient _ _ _ _ _

/-- A zero original right coefficient has zero pair-product partial reading. -/
private theorem productReading_zero_right (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left : Term Rational 2) (monomial : Monomial 2) :
    productReading directions environment left ⟨monomial, 0⟩ = 0 := by
  dsimp only [productReading]
  rewrite [mul_zero]
  exact Term.iterated_zero _ _ _

/-- The original pair-product partial reading is linear in its retained left coefficient. -/
private theorem productReading_coefficient_left (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (first second : Rational) (right : Term Rational 2) :
    productReading directions environment ⟨monomial, first + second⟩ right =
      productReading directions environment ⟨monomial, first⟩ right +
        productReading directions environment ⟨monomial, second⟩ right := by
  dsimp only [productReading]
  rewrite [show (first + second) * right.coefficient =
    first * right.coefficient + second * right.coefficient by ring1]
  exact Term.iterated_coefficient _ _ _ _ _

/-- A zero original left coefficient has zero pair-product partial reading. -/
private theorem productReading_zero_left (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (monomial : Monomial 2) (right : Term Rational 2) :
    productReading directions environment ⟨monomial, 0⟩ right = 0 := by
  dsimp only [productReading]
  rewrite [Field.zero_mul_direct]
  exact Term.iterated_zero _ _ _

/-- Summing original pair-product partials retains linearity in the same original left coefficient. -/
private theorem termProductEval_coefficient_left (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (right : List (Term Rational 2)) (monomial : Monomial 2) (first second : Rational) :
    termProductEval directions environment ⟨monomial, first + second⟩ right =
      termProductEval directions environment ⟨monomial, first⟩ right +
        termProductEval directions environment ⟨monomial, second⟩ right := by
  induction right with
  | nil => exact (Fraction.zero_add _).symm
  | cons head remaining ih =>
    change productReading directions environment ⟨monomial, first + second⟩ head +
        termProductEval directions environment ⟨monomial, first + second⟩ remaining =
      (productReading directions environment ⟨monomial, first⟩ head +
        termProductEval directions environment ⟨monomial, first⟩ remaining) +
      (productReading directions environment ⟨monomial, second⟩ head +
        termProductEval directions environment ⟨monomial, second⟩ remaining)
    rewrite [productReading_coefficient_left, ih]
    ring1

/-- Summing original pair-product partials preserves the same original zero left coefficient. -/
private theorem termProductEval_zero_left (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (right : List (Term Rational 2)) (monomial : Monomial 2) :
    termProductEval directions environment ⟨monomial, 0⟩ right = 0 := by
  induction right with
  | nil => rfl
  | cons head remaining ih =>
    change productReading directions environment ⟨monomial, 0⟩ head +
      termProductEval directions environment ⟨monomial, 0⟩ remaining = 0
    rewrite [productReading_zero_left, ih, Fraction.zero_add]
    rfl

/-- Normalizing the original left term list preserves every retained finite convolution-partial reading. -/
private theorem productEval_accumulate_left (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (input result right : List (Term Rational 2)) :
    productEval directions environment (accumulate input result) right =
      productEval directions environment input right + productEval directions environment result right :=
  foldReading_accumulate _ (termProductEval_coefficient_left directions environment right)
    (termProductEval_zero_left directions environment right) input result

/-- Normalizing the original right term list preserves the same original left term's finite product partials. -/
private theorem termProductEval_accumulate_right (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left : Term Rational 2) (input result : List (Term Rational 2)) :
    termProductEval directions environment left (accumulate input result) =
      termProductEval directions environment left input + termProductEval directions environment left result :=
  foldReading_accumulate _ (productReading_coefficient_right directions environment left)
    (productReading_zero_right directions environment left) input result

/-- Normalizing the original right term list preserves every retained finite convolution-partial reading. -/
private theorem productEval_accumulate_right (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left input result : List (Term Rational 2)) :
    productEval directions environment left (accumulate input result) =
      productEval directions environment left input + productEval directions environment left result := by
  induction left with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change termProductEval directions environment first (accumulate input result) +
        productEval directions environment remaining (accumulate input result) =
      (termProductEval directions environment first input + productEval directions environment remaining input) +
      (termProductEval directions environment first result + productEval directions environment remaining result)
    rewrite [termProductEval_accumulate_right, ih]
    ring1

/-- Every remaining finite pair-product partial preserves the original two-term product split. -/
private theorem termProductEval_step (directions : List (Fin 2)) (direction : Fin 2)
    (environment : Fin 2 → Rational) (left : Term Rational 2) (right : List (Term Rational 2)) :
    termProductEval (direction :: directions) environment left right =
      termProductEval directions environment (left.derivative direction) right +
        termProductEval directions environment left (right.map (Term.derivative direction)) := by
  induction right with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change (Term.iteratedDerivative directions (Term.derivative direction
        ⟨Monomial.add left.monomial first.monomial, left.coefficient * first.coefficient⟩)).eval environment +
        termProductEval (direction :: directions) environment left remaining =
      (productReading directions environment (left.derivative direction) first +
        termProductEval directions environment (left.derivative direction) remaining) +
      (productReading directions environment left (first.derivative direction) +
        termProductEval directions environment left (remaining.map (Term.derivative direction)))
    rewrite [Term.iterated_product, ih]
    dsimp only [productReading]
    ring1

/-- Every remaining finite convolution partial preserves the actual two original derivative term lists.

The first derivative acts on each original product term. The remaining
finite list preserves that two-term split, and structural summation retains
both original input lists and their actual derivative occurrences.
-/
private theorem productEval_step (directions : List (Fin 2)) (direction : Fin 2)
    (environment : Fin 2 → Rational) (left right : List (Term Rational 2)) :
    productEval (direction :: directions) environment left right =
      productEval directions environment (left.map (Term.derivative direction)) right +
        productEval directions environment left (right.map (Term.derivative direction)) := by
  induction left with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change termProductEval (direction :: directions) environment first right +
        productEval (direction :: directions) environment remaining right =
      (termProductEval directions environment (first.derivative direction) right +
        productEval directions environment (remaining.map (Term.derivative direction)) right) +
      (termProductEval directions environment first (right.map (Term.derivative direction)) +
        productEval directions environment remaining (right.map (Term.derivative direction)))
    rewrite [termProductEval_step, ih]
    ring1

/-- The original normalized term convolution preserves every retained finite pair-product partial reading. -/
private theorem iteratedEval_multiplyTerm (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left : Term Rational 2) (right result : List (Term Rational 2)) :
    iteratedEval directions environment (multiplyTerm left right result) =
      termProductEval directions environment left right + iteratedEval directions environment result := by
  induction right generalizing result with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change iteratedEval directions environment (multiplyTerm left remaining
      (insert ⟨Monomial.add left.monomial first.monomial, left.coefficient * first.coefficient⟩ result)) = _
    rewrite [ih, iteratedEval_insert]
    change termProductEval directions environment left remaining +
      (productReading directions environment left first + iteratedEval directions environment result) =
        (productReading directions environment left first + termProductEval directions environment left remaining) +
          iteratedEval directions environment result
    ring1

/-- The original complete normalized convolution preserves every retained finite product partial reading. -/
private theorem iteratedEval_multiply (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right result : List (Term Rational 2)) :
    iteratedEval directions environment (multiply left right result) =
      productEval directions environment left right + iteratedEval directions environment result := by
  induction left generalizing result with
  | nil => exact (Fraction.zero_add _).symm
  | cons first remaining ih =>
    change iteratedEval directions environment (multiply remaining right (multiplyTerm first right result)) = _
    rewrite [ih, iteratedEval_multiplyTerm]
    change productEval directions environment remaining right +
      (termProductEval directions environment first right + iteratedEval directions environment result) =
        (termProductEval directions environment first right + productEval directions environment remaining right) +
          iteratedEval directions environment result
    ring1

/-- Negating the same original coefficient list negates every retained finite partial reading. -/
private theorem iteratedEval_negative (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (terms : List (Term Rational 2)) :
    iteratedEval directions environment (terms.map (fun term => ⟨term.monomial, -term.coefficient⟩)) =
      -iteratedEval directions environment terms := by
  induction terms with
  | nil => change (0 : Rational) = -0; ring1
  | cons first remaining ih =>
    change (Term.iteratedDerivative directions ⟨first.monomial, -first.coefficient⟩).eval environment +
        iteratedEval directions environment (remaining.map (fun term => ⟨term.monomial, -term.coefficient⟩)) =
      -((Term.iteratedDerivative directions first).eval environment + iteratedEval directions environment remaining)
    rewrite [Term.iterated_negative, ih]
    have firstOriginal : first = ⟨first.monomial, first.coefficient⟩ := rfl
    rewrite [← firstOriginal]
    ring1

/-- Differentiating a retained term convolution uses its actual two scalar factors. -/
theorem partialEval_multiplyTerm (index : Fin 2) (environment : Fin 2 → Rational)
    (term : Term Rational 2) (input result : List (Term Rational 2)) :
    partialEval index environment (multiplyTerm term input result) =
      (term.derivative index).eval environment * eval environment input +
        term.eval environment * partialEval index environment input + partialEval index environment result := by
  induction input generalizing result with
  | nil => change partialEval index environment result = _ * 0 + _ * 0 + _; ring1
  | cons first remaining ih =>
      change partialEval index environment (multiplyTerm term remaining (insert _ result)) = _
      rewrite [ih, partialEval_insert, Term.partial_product]
      change _ = (term.derivative index).eval environment *
        (first.eval environment + eval environment remaining) +
        term.eval environment *
          ((first.derivative index).eval environment + partialEval index environment remaining) + _
      ring1

/-- The complete finite convolution obeys the coordinate product rule. -/
theorem partialEval_multiply (index : Fin 2) (environment : Fin 2 → Rational)
    (left right result : List (Term Rational 2)) :
    partialEval index environment (multiply left right result) =
      partialEval index environment left * eval environment right +
        eval environment left * partialEval index environment right + partialEval index environment result := by
  induction left generalizing result with
  | nil => change partialEval index environment result = 0 * _ + 0 * _ + _; ring1
  | cons first remaining ih =>
      change partialEval index environment (multiply remaining right (multiplyTerm first right result)) = _
      rewrite [ih, partialEval_multiplyTerm]
      change _ = ((first.derivative index).eval environment + partialEval index environment remaining) *
        eval environment right + (first.eval environment + eval environment remaining) *
          partialEval index environment right + partialEval index environment result
      ring1

end Terms

namespace Sparse

/-- Construct the coordinate partial from the original two-variable coefficient list. -/
@[expose] def derivative (index : Fin 2) (polynomial : Sparse Rational 2) : Sparse Rational 2 :=
  ofTerms (polynomial.terms.map (Term.derivative index))

/-- The constructed derivative evaluates to the derivative readings of its original terms. -/
theorem eval_partial (index : Fin 2) (environment : Fin 2 → Rational) (polynomial : Sparse Rational 2) :
    eval environment (derivative index polynomial) = Terms.partialEval index environment polynomial.terms :=
  eval_ofTerms environment _

/-- Partial differentiation is unaffected by canonicalizing the original finite terms. -/
theorem eval_partial_ofTerms (index : Fin 2) (environment : Fin 2 → Rational)
    (terms : List (Term Rational 2)) :
    eval environment (derivative index (ofTerms terms)) = Terms.partialEval index environment terms := by
  rewrite [eval_partial]
  change Terms.partialEval index environment (Terms.accumulate terms []) = _
  rewrite [Terms.partialEval_accumulate]
  change Terms.partialEval index environment terms + 0 = _
  exact add_zero _

/-- Differentiating a retained sparse sum adds the two actual derivative readings. -/
theorem eval_partial_add (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    eval environment (derivative index (add left right)) =
      eval environment (derivative index left) + eval environment (derivative index right) := by
  rewrite [eval_partial, eval_partial, eval_partial]
  change Terms.partialEval index environment (Terms.merge left.terms right.terms) = _
  rw [Terms.merge_eq_accumulate left.canonical right.canonical]
  exact Terms.partialEval_accumulate index environment left.terms right.terms

/-- Differentiating a retained sparse product obeys the exact coordinate product rule. -/
theorem eval_partial_mul (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    eval environment (derivative index (mul left right)) =
      eval environment (derivative index left) * eval environment right +
        eval environment left * eval environment (derivative index right) := by
  rewrite [eval_partial, eval_partial, eval_partial]
  change Terms.partialEval index environment (Terms.multiplyBalanced left.terms right.terms) = _
  rw [Terms.multiplyBalanced_hom Eq 0 (· + ·) (fun _ => rfl) Eq.symm Eq.trans
    (fun h1 h2 => congrArg₂ (· + ·) h1 h2) add_zero add_assoc _root_.add_comm
    (Terms.partialEval index environment) rfl (Terms.partialEval_accumulate index environment)
    (fun t rs => (Term.derivative index t).eval environment * Terms.eval environment rs +
      t.eval environment * Terms.partialEval index environment rs)
    (Terms.partialEval_multiplyTerm index environment) left.terms right.terms right.canonical]
  rewrite [Terms.partialEval_multiply]
  change _ + 0 = _
  exact add_zero _

/-- A scalar constant has zero coordinate derivative at every environment. -/
theorem eval_partial_constant (index : Fin 2) (environment : Fin 2 → Rational) (value : Rational) :
    eval environment (derivative index (constant value)) = 0 := by
  rewrite [constant, eval_partial_ofTerms]
  change (Term.derivative index ⟨Monomial.zero 2, value⟩).eval environment + 0 = 0
  simp only [Term.derivative, Monomial.zero, Monomial.exponent, Term.eval]
  split <;> ring1

/-- Differentiating an actual retained sparse power reads its original finite power derivative. -/
theorem eval_partial_pow (index : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) (exponent : Nat) :
    eval environment (derivative index (pow input exponent)) =
      (exponent : Rational) * eval environment input ^ (exponent - 1) *
        eval environment (derivative index input) := by
  induction exponent with
  | zero =>
      dsimp only [pow]
      rewrite [eval_partial_constant]
      change 0 = (0 : Rational) * _ * _
      rewrite [Field.zero_mul_direct, Field.zero_mul_direct]
      rfl
  | succ exponent induction =>
      dsimp only [pow]
      rewrite [eval_partial_mul, eval_pow, induction]
      cases exponent with
      | zero =>
          change eval environment (derivative index input) * eval environment input ^ 0 +
            eval environment input * ((0 : Rational) * eval environment input ^ 0 *
              eval environment (derivative index input)) =
                (1 : Rational) * eval environment input ^ 0 * eval environment (derivative index input)
          ring1
      | succ exponent =>
          change eval environment (derivative index input) * eval environment input ^ (exponent + 1) +
            eval environment input * (((exponent + 1 : Nat) : Rational) * eval environment input ^ exponent *
              eval environment (derivative index input)) =
                ((exponent + 1 + 1 : Nat) : Rational) * eval environment input ^ (exponent + 1) *
                  eval environment (derivative index input)
          simp only [-eq_self, -iff_self, Cast.natCast_add_direct, Nat.cast_one, pow_succ]
          ring1

/-- Differentiating a retained coefficient negation negates the original derivative reading. -/
theorem eval_partial_neg (index : Fin 2) (environment : Fin 2 → Rational) (input : Sparse Rational 2) :
    eval environment (derivative index (neg input)) = -eval environment (derivative index input) := by
  rewrite [neg, eval_partial_ofTerms, eval_partial]
  have pointwise : ∀ terms : List (Term Rational 2),
      Terms.partialEval index environment (terms.map (fun term => ⟨term.monomial, -term.coefficient⟩)) =
        -Terms.partialEval index environment terms := by
    intro terms
    induction terms with
    | nil => change (0 : Rational) = -0; exact neg_zero.symm
    | cons first remaining ih =>
        change (Term.derivative index ⟨first.monomial, -first.coefficient⟩).eval environment +
          Terms.partialEval index environment (remaining.map _) =
            -((first.derivative index).eval environment + Terms.partialEval index environment remaining)
        rewrite [Term.partial_negative, ih]
        ring1
  exact pointwise input.terms

/-- The actual coordinate partial of a retained sparse difference subtracts the original derivative readings. -/
theorem eval_partial_sub (index : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    eval environment (derivative index (sub left right)) =
      eval environment (derivative index left) - eval environment (derivative index right) := by
  rewrite [sub, eval_partial_add, eval_partial_neg]
  rfl

/-- The two constructed coordinate partials commute on every exact rational environment. -/
theorem eval_partial_commute (first second : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) :
    eval environment (derivative first (derivative second input)) =
      eval environment (derivative second (derivative first input)) := by
  change eval environment (derivative first (ofTerms (input.terms.map (Term.derivative second)))) =
    eval environment (derivative second (ofTerms (input.terms.map (Term.derivative first))))
  rewrite [eval_partial_ofTerms, eval_partial_ofTerms]
  have pointwise : ∀ terms : List (Term Rational 2),
      Terms.partialEval first environment (terms.map (Term.derivative second)) =
        Terms.partialEval second environment (terms.map (Term.derivative first)) := by
    intro terms
    induction terms with
    | nil => rfl
    | cons head remaining ih =>
        change (Term.derivative first (Term.derivative second head)).eval environment +
          Terms.partialEval first environment (remaining.map _) =
            (Term.derivative second (Term.derivative first head)).eval environment +
              Terms.partialEval second environment (remaining.map _)
        exact congrArg₂ (fun left right : Rational => left + right)
          (Term.partial_commute first second environment head) ih
  exact pointwise input.terms

/-- The actual ordered sparse second partial reads both original unnormalized term variations.

The original first derivative constructs its canonical coefficient table.
The outer partial's normalization law retains the same original inner term
variations and their actual outer partial readings.
-/
theorem eval_partial_second (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) :
    ((input.derivative inner).derivative outer).eval environment =
      Terms.partialEval outer environment (input.terms.map (Term.derivative inner)) :=
  eval_partial_ofTerms outer environment _

/-- Iterate the original canonical sparse derivative in the same retained finite direction order. -/
private def iteratedDerivative : List (Fin 2) → Sparse Rational 2 → Sparse Rational 2
  | [], polynomial => polynomial
  | direction :: remaining, polynomial => iteratedDerivative remaining (polynomial.derivative direction)

/-- The original canonical finite partial iteration reads the same actual original unnormalized term partials.

Each derivative uses the original canonical sparse operation. Finite term
readings preserve its insertion and cancellation, so normalization between
steps retains the same ordered partial reading.
-/
private theorem eval_iteratedDerivative (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (polynomial : Sparse Rational 2) :
    (iteratedDerivative directions polynomial).eval environment =
      Terms.iteratedEval directions environment polynomial.terms := by
  induction directions generalizing polynomial with
  | nil =>
    have same : ∀ terms : List (Term Rational 2), Terms.eval environment terms =
        Terms.iteratedEval [] environment terms := by
      intro terms
      induction terms with
      | nil => rfl
      | cons first remaining ih => exact congrArg₂ (fun left right : Rational => left + right) rfl ih
    exact same polynomial.terms
  | cons direction remaining ih =>
    change (iteratedDerivative remaining (polynomial.derivative direction)).eval environment = _
    rewrite [ih]
    change Terms.iteratedEval remaining environment (Terms.accumulate
      (polynomial.terms.map (Term.derivative direction)) []) = _
    rewrite [Terms.iteratedEval_accumulate]
    change Terms.iteratedEval remaining environment (polynomial.terms.map (Term.derivative direction)) + 0 = _
    rewrite [add_zero]
    have same : ∀ terms : List (Term Rational 2),
        Terms.iteratedEval remaining environment (terms.map (Term.derivative direction)) =
          Terms.iteratedEval (direction :: remaining) environment terms := by
      intro terms
      induction terms with
      | nil => rfl
      | cons first tail ih => exact congrArg₂ (fun left right : Rational => left + right) rfl ih
    exact same polynomial.terms

/-- Every original canonical product partial reads the same retained finite convolution pair partials. -/
private theorem eval_iterated_mul (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (iteratedDerivative directions (mul left right)).eval environment =
      Terms.productEval directions environment left.terms right.terms := by
  rewrite [eval_iteratedDerivative]
  change Terms.iteratedEval directions environment (Terms.multiplyBalanced left.terms right.terms) = _
  rw [Terms.multiplyBalanced_hom Eq 0 (· + ·) (fun _ => rfl) Eq.symm Eq.trans
    (fun h1 h2 => congrArg₂ (· + ·) h1 h2) add_zero add_assoc _root_.add_comm
    (Terms.iteratedEval directions environment) rfl (Terms.iteratedEval_accumulate directions environment)
    (fun t rs => Terms.termProductEval directions environment t rs)
    (Terms.iteratedEval_multiplyTerm directions environment) left.terms right.terms right.canonical]
  rewrite [Terms.iteratedEval_multiply]
  change Terms.productEval directions environment left.terms right.terms + 0 = _
  rewrite [add_zero]
  rfl

/-- The original product split persists through each actual remaining canonical sparse partial.

The normalized convolution and both normalized derivative input lists
preserve every remaining finite partial reading. The original term product
split therefore gives the two actual canonical sparse product derivatives.
-/
private theorem iterated_mul_step (directions : List (Fin 2)) (direction : Fin 2)
    (environment : Fin 2 → Rational) (left right : Sparse Rational 2) :
    (iteratedDerivative (direction :: directions) (mul left right)).eval environment =
      (iteratedDerivative directions (mul (left.derivative direction) right)).eval environment +
        (iteratedDerivative directions (mul left (right.derivative direction))).eval environment := by
  rewrite [eval_iterated_mul, Terms.productEval_step]
  rewrite [eval_iterated_mul directions, eval_iterated_mul directions]
  change _ = Terms.productEval directions environment
    (Terms.accumulate (left.terms.map (Term.derivative direction)) []) right.terms +
      Terms.productEval directions environment left.terms
        (Terms.accumulate (right.terms.map (Term.derivative direction)) [])
  rewrite [Terms.productEval_accumulate_left, Terms.productEval_accumulate_right]
  have empty : Terms.productEval directions environment left.terms [] = 0 := by
    induction left.terms with
    | nil => rfl
    | cons first remaining ih =>
      change 0 + Terms.productEval directions environment remaining [] = 0
      rewrite [ih, Fraction.zero_add]
      rfl
  change _ = (Terms.productEval directions environment
      (left.terms.map (Term.derivative direction)) right.terms + 0) +
    (Terms.productEval directions environment left.terms (right.terms.map (Term.derivative direction)) +
      Terms.productEval directions environment left.terms [])
  rewrite [empty, add_zero, add_zero]
  rfl

/-- Every actual finite sparse partial preserves addition of the same original two coefficient lists. -/
private theorem iterated_add (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (iteratedDerivative directions (add left right)).eval environment =
      (iteratedDerivative directions left).eval environment +
        (iteratedDerivative directions right).eval environment := by
  rewrite [eval_iteratedDerivative, eval_iteratedDerivative, eval_iteratedDerivative]
  change Terms.iteratedEval directions environment (Terms.merge left.terms right.terms) = _
  rw [Terms.merge_eq_accumulate left.canonical right.canonical]
  exact Terms.iteratedEval_accumulate _ _ _ _

/-- Every actual finite sparse partial preserves negation of the same original coefficient owner. -/
private theorem iterated_neg (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (polynomial : Sparse Rational 2) :
    (iteratedDerivative directions (neg polynomial)).eval environment =
      -(iteratedDerivative directions polynomial).eval environment := by
  rewrite [eval_iteratedDerivative, eval_iteratedDerivative]
  change Terms.iteratedEval directions environment (Terms.accumulate
    (polynomial.terms.map (fun term => ⟨term.monomial, -term.coefficient⟩)) []) = _
  rewrite [Terms.iteratedEval_accumulate]
  change Terms.iteratedEval directions environment
    (polynomial.terms.map (fun term => ⟨term.monomial, -term.coefficient⟩)) + 0 = _
  rewrite [add_zero, Terms.iteratedEval_negative]
  rfl

/-- Every actual finite sparse partial preserves subtraction of the same original coefficient owners. -/
private theorem iterated_sub (directions : List (Fin 2)) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (iteratedDerivative directions (sub left right)).eval environment =
      (iteratedDerivative directions left).eval environment -
        (iteratedDerivative directions right).eval environment := by
  change (iteratedDerivative directions (add left (neg right))).eval environment = _
  rewrite [iterated_add, iterated_neg]
  rfl

/-- The original scalar constant has zero actual ordered second partial after its same canonical normalization. -/
theorem eval_partial_second_constant (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (value : Rational) :
    (((constant value : Sparse Rational 2).derivative inner).derivative outer).eval environment = 0 := by
  change (iteratedDerivative [inner, outer] (constant value)).eval environment = 0
  rewrite [eval_iteratedDerivative]
  change Terms.iteratedEval [inner, outer] environment
    (Terms.accumulate [⟨Monomial.zero 2, value⟩] []) = 0
  rewrite [Terms.iteratedEval_accumulate]
  change (Term.iteratedDerivative [inner, outer] ⟨Monomial.zero 2, value⟩).eval environment + 0 + 0 = 0
  dsimp only [Term.iteratedDerivative, Term.derivative, Monomial.zero, Monomial.exponent, Term.eval]
  split <;> split <;> simp only [Monomial.exponent, Nat.cast_zero,
    mul_zero, zero_mul, zero_add, -eq_self, -iff_self] <;> rfl

/-- The actual original sparse product second partial is its four ordered Leibniz terms.

Both original polynomial owners and both ordered coordinate directions
remain arguments. The finite convolution split supplies the four actual
first and second partial occurrences.
-/
theorem eval_partial_second_mul (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (((mul left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment * right.eval environment +
        (left.derivative inner).eval environment * (right.derivative outer).eval environment +
      ((left.derivative outer).eval environment * (right.derivative inner).eval environment +
        left.eval environment * ((right.derivative inner).derivative outer).eval environment) := by
  change (iteratedDerivative [inner, outer] (mul left right)).eval environment = _
  rewrite [iterated_mul_step [outer] inner]
  change ((mul (left.derivative inner) right).derivative outer).eval environment +
    ((mul left (right.derivative inner)).derivative outer).eval environment = _
  rewrite [eval_partial_mul, eval_partial_mul]
  rfl

/-- The actual original sparse product third partial is its eight ordered Leibniz terms.

The three directions retain their execution order. The two successive
convolution splits produce eight terms involving the same original
polynomials and their actual ordered partials.
-/
theorem eval_partial_third_mul (outer middle inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    ((((mul left right).derivative inner).derivative middle).derivative outer).eval environment =
      ((((left.derivative inner).derivative middle).derivative outer).eval environment * right.eval environment +
        ((left.derivative inner).derivative middle).eval environment * (right.derivative outer).eval environment +
        (((left.derivative inner).derivative outer).eval environment * (right.derivative middle).eval environment +
          (left.derivative inner).eval environment * ((right.derivative middle).derivative outer).eval environment)) +
      (((left.derivative middle).derivative outer).eval environment * (right.derivative inner).eval environment +
        (left.derivative middle).eval environment * ((right.derivative inner).derivative outer).eval environment +
        ((left.derivative outer).eval environment * ((right.derivative inner).derivative middle).eval environment +
          left.eval environment *
            (((right.derivative inner).derivative middle).derivative outer).eval environment)) := by
  change (iteratedDerivative [inner, middle, outer] (mul left right)).eval environment = _
  rewrite [iterated_mul_step [middle, outer] inner]
  change (((mul (left.derivative inner) right).derivative middle).derivative outer).eval environment +
    (((mul left (right.derivative inner)).derivative middle).derivative outer).eval environment = _
  rewrite [eval_partial_second_mul outer middle environment (left.derivative inner) right,
    eval_partial_second_mul outer middle environment left (right.derivative inner)]
  rfl

/-- The same actual original sparse second partial preserves coefficient addition. -/
theorem eval_partial_second_add (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (((add left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment +
        ((right.derivative inner).derivative outer).eval environment :=
  iterated_add [inner, outer] environment left right

/-- The same actual original sparse second partial negates its original coefficient reading. -/
theorem eval_partial_second_neg (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (input : Sparse Rational 2) :
    (((neg input).derivative inner).derivative outer).eval environment =
      -((input.derivative inner).derivative outer).eval environment :=
  iterated_neg [inner, outer] environment input

/-- The same actual original sparse second partial preserves coefficient subtraction. -/
theorem eval_partial_second_sub (outer inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    (((sub left right).derivative inner).derivative outer).eval environment =
      ((left.derivative inner).derivative outer).eval environment -
        ((right.derivative inner).derivative outer).eval environment :=
  iterated_sub [inner, outer] environment left right

/-- The same actual original sparse third partial preserves coefficient addition. -/
theorem eval_partial_third_add (outer middle inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    ((((add left right).derivative inner).derivative middle).derivative outer).eval environment =
      (((left.derivative inner).derivative middle).derivative outer).eval environment +
        (((right.derivative inner).derivative middle).derivative outer).eval environment :=
  iterated_add [inner, middle, outer] environment left right

/-- The same actual original sparse third partial preserves coefficient subtraction. -/
theorem eval_partial_third_sub (outer middle inner : Fin 2) (environment : Fin 2 → Rational)
    (left right : Sparse Rational 2) :
    ((((sub left right).derivative inner).derivative middle).derivative outer).eval environment =
      (((left.derivative inner).derivative middle).derivative outer).eval environment -
        (((right.derivative inner).derivative middle).derivative outer).eval environment :=
  iterated_sub [inner, middle, outer] environment left right

/-- Differentiating either order of the same original two partials gives identical third partial readings.

Finite iterated term readings preserve the original canonical insertion and
cancellation laws. The actual inner term derivatives commute as coefficient
and exponent data, so their remaining original partial has the same reading.
-/
theorem eval_partial_commute_after (outer first second : Fin 2) (environment : Fin 2 → Rational)
    (polynomial : Sparse Rational 2) :
    (((polynomial.derivative second).derivative first).derivative outer).eval environment =
      (((polynomial.derivative first).derivative second).derivative outer).eval environment := by
  change (iteratedDerivative [second, first, outer] polynomial).eval environment =
    (iteratedDerivative [first, second, outer] polynomial).eval environment
  rewrite [eval_iteratedDerivative, eval_iteratedDerivative]
  have same : ∀ terms : List (Term Rational 2),
      Terms.iteratedEval [second, first, outer] environment terms =
        Terms.iteratedEval [first, second, outer] environment terms := by
    intro terms
    induction terms with
    | nil => rfl
    | cons head remaining ih =>
      change (Term.derivative outer (Term.derivative first (Term.derivative second head))).eval environment +
          Terms.iteratedEval [second, first, outer] environment remaining =
        (Term.derivative outer (Term.derivative second (Term.derivative first head))).eval environment +
          Terms.iteratedEval [first, second, outer] environment remaining
      exact congrArg₂ (fun left right : Rational => left + right)
        (congrArg (fun term => (term.derivative outer).eval environment)
          (Term.derivative_commute first second head)) ih
  exact same polynomial.terms

end Sparse

end Purelib.Polynomial.Multivariate
