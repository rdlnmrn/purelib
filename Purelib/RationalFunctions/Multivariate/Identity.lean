module

import Purelib.Polynomial.Multivariate.Sparse.Ring

public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Tactic.Ring

import Purelib.RationalFunctions.Multivariate.Differential

/-!
# Exact identities of retained rational expressions

An identity compares the actual canonical coefficient tables obtained by cross
multiplying the two original numerator and denominator owners. Its evaluation
and coordinate derivative laws follow from those same tables on their original
domains. No equality of completed function spaces or assumed derivative law
is needed.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate

variable {arity : Nat}

/-- The actual canonical cross-products of two original rational expressions have identical coefficient tables. -/
@[expose] def Identity (left right : RationalFunction arity) : Prop :=
  (Sparse.mul left.numerator right.denominator).terms = (Sparse.mul right.numerator left.denominator).terms

/-- Decide an exact rational-expression identity by comparing its original finite coefficient tables. -/
instance identityDecidable (left right : RationalFunction arity) : Decidable (Identity left right) :=
  inferInstanceAs (Decidable ((Sparse.mul left.numerator right.denominator).terms =
    (Sparse.mul right.numerator left.denominator).terms))

namespace Identity

/-- The exact coefficient certificate gives the original scalar cross-product identity at every environment. -/
theorem cross_eval {left right : RationalFunction arity} (identity : left.Identity right)
    (environment : Fin arity → Rational) :
    left.numerator.eval environment * right.denominator.eval environment =
      right.numerator.eval environment * left.denominator.eval environment := by
  have value := congrArg (Terms.eval environment) identity
  change (Sparse.mul left.numerator right.denominator).eval environment =
    (Sparse.mul right.numerator left.denominator).eval environment at value
  rewrite [Sparse.eval_mul, Sparse.eval_mul] at value
  exact value

/-- Exact coefficient identity gives equal rational readings on both original retained denominator domains. -/
theorem eval {left right : RationalFunction arity} (identity : left.Identity right)
    (environment : Fin arity → Rational) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) : left.eval environment = right.eval environment := by
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct leftDefined rightDefined)
  calc
    _ = left.numerator.eval environment * right.denominator.eval environment := by
      change (left.numerator.eval environment / left.denominator.eval environment) *
        (left.denominator.eval environment * right.denominator.eval environment) = _
      rewrite [← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ leftDefined]
      rfl
    _ = right.numerator.eval environment * left.denominator.eval environment := identity.cross_eval environment
    _ = _ := by
      change _ = (right.numerator.eval environment / right.denominator.eval environment) *
        (left.denominator.eval environment * right.denominator.eval environment)
      calc
        _ = ((right.numerator.eval environment / right.denominator.eval environment) *
            right.denominator.eval environment) * left.denominator.eval environment := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ rightDefined]
          rfl
        _ = _ := by ring1

private theorem derivativeQuotients (n q m r dn dq dm dr : Rational) (qNonzero : q ≠ 0) (rNonzero : r ≠ 0)
    (cross : n * r = m * q) (differentiated : dn * r + n * dr = dm * q + m * dq) :
    (dn * q - n * dq) / (q * q) = (dm * r - m * dr) / (r * r) := by
  have qSquare := Fraction.Field.mul_ne_zero_direct qNonzero qNonzero
  have rSquare := Fraction.Field.mul_ne_zero_direct rNonzero rNonzero
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct qSquare rSquare)
  calc
    _ = (dn * q - n * dq) * (r * r) := by
      rewrite [← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ qSquare]
      rfl
    _ = (dm * r - m * dr) * (q * q) := by
      calc
        _ = (dm * r - m * dr) * (q * q) +
            ((dn * r + n * dr) - (dm * q + m * dq)) * (q * r) +
            (m * q - n * r) * (dq * r + dr * q) := by ring1
        _ = _ := by rewrite [differentiated, cross]; ring1
    _ = _ := by
      calc
        _ = ((dm * r - m * dr) / (r * r) * (r * r)) * (q * q) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ rSquare]
          rfl
        _ = _ := by ring1

/-- Differentiating the actual coefficient identity gives equal constructed coordinate partial readings. -/
theorem derivative_eval {left right : RationalFunction 2} (identity : left.Identity right)
    (index : Fin 2) (environment : Fin 2 → Rational) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    (left.derivative index).eval environment = (right.derivative index).eval environment := by
  have value := congrArg (Terms.partialEval index environment) identity
  change Terms.partialEval index environment (Sparse.mul left.numerator right.denominator).terms =
    Terms.partialEval index environment (Sparse.mul right.numerator left.denominator).terms at value
  rewrite [← Sparse.eval_partial, ← Sparse.eval_partial, Sparse.eval_partial_mul, Sparse.eval_partial_mul] at value
  rewrite [RationalFunction.eval_derivative, RationalFunction.eval_derivative]
  exact derivativeQuotients _ _ _ _ _ _ _ _ leftDefined rightDefined (identity.cross_eval environment) value

/-- The same two quotient jets have equal mixed readings after their retained cross-product jets agree. -/
private theorem secondQuotients (f g fx gx fy gy fxy gxy q r qx rx qy ry qxy rxy : Rational)
    (qNonzero : q ≠ 0) (rNonzero : r ≠ 0) (base : f = g) (outer : fx = gx) (inner : fy = gy)
    (cross :
      (fxy * q + fy * qx + (fx * qy + f * qxy)) * r + (fy * q + f * qy) * rx +
        ((fx * q + f * qx) * ry + (f * q) * rxy) =
      (gxy * r + gy * rx + (gx * ry + g * rxy)) * q + (gy * r + g * ry) * qx +
        ((gx * r + g * rx) * qy + (g * r) * qxy)) : fxy = gxy := by
  rewrite [base, outer, inner] at cross
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct qNonzero rNonzero)
  let common := (gy * qx + (gx * qy + g * qxy)) * r + (gy * q + g * qy) * rx +
    ((gx * q + g * qx) * ry + (g * q) * rxy)
  calc
    _ = ((fxy * q + gy * qx + (gx * qy + g * qxy)) * r + (gy * q + g * qy) * rx +
        ((gx * q + g * qx) * ry + (g * q) * rxy)) - common := by dsimp only [common]; ring1
    _ = ((gxy * r + gy * rx + (gx * ry + g * rxy)) * q + (gy * r + g * ry) * qx +
        ((gx * r + g * rx) * qy + (g * r) * qxy)) - common := congrArg (fun value => value - common) cross
    _ = _ := by dsimp only [common]; ring1

/-- The original coefficient identity identifies both ordered second partials on its two genuine domains.

The same finite cross-product tables are read through the actual second
polynomial jet. The retained quotient denominator identities recover each
numerator jet, while both original nonzero denominators cancel the final
product; no function-space differentiation or replacement expression is used.
-/
theorem second_derivative_eval {left right : RationalFunction 2} (identity : left.Identity right)
    (outer inner : Fin 2) (environment : Fin 2 → Rational) (leftDefined : left.Defined environment)
    (rightDefined : right.Defined environment) :
    ((left.derivative inner).derivative outer).eval environment =
      ((right.derivative inner).derivative outer).eval environment := by
  have polynomials : Sparse.mul left.numerator right.denominator =
      Sparse.mul right.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) identity)
  have products : RationalFunction.mul (RationalFunction.ofPolynomial left.numerator)
      (RationalFunction.ofPolynomial right.denominator) =
      RationalFunction.mul (RationalFunction.ofPolynomial right.numerator)
        (RationalFunction.ofPolynomial left.denominator) := by
    change RationalFunction.ofPolynomial (Sparse.mul left.numerator right.denominator) =
      RationalFunction.ofPolynomial (Sparse.mul right.numerator left.denominator)
    exact congrArg RationalFunction.ofPolynomial polynomials
  have cross := congrArg (fun expression : RationalFunction 2 =>
    ((expression.derivative inner).derivative outer).eval environment) products
  rewrite [RationalFunction.derivative_eval_second_mul outer inner environment _ _
      (RationalFunction.defined_ofPolynomial environment _) (RationalFunction.defined_ofPolynomial environment _),
    RationalFunction.derivative_eval_second_mul outer inner environment _ _
      (RationalFunction.defined_ofPolynomial environment _)
      (RationalFunction.defined_ofPolynomial environment _)] at cross
  simp only [-eq_self, -iff_self, RationalFunction.eval_ofPolynomial,
    RationalFunction.derivative_eval_ofPolynomial, RationalFunction.derivative_eval_second_ofPolynomial] at cross
  have leftBase : left.eval environment * left.denominator.eval environment = left.numerator.eval environment :=
    Fraction.Field.div_mul_cancel_of_ne _ _ leftDefined
  have rightBase : right.eval environment * right.denominator.eval environment = right.numerator.eval environment :=
    Fraction.Field.div_mul_cancel_of_ne _ _ rightDefined
  rewrite [← RationalFunction.derivative_eval_second_denominator outer inner environment left leftDefined,
    ← RationalFunction.derivative_eval_second_denominator outer inner environment right rightDefined,
    ← RationalFunction.derivative_eval_denominator outer environment left leftDefined,
    ← RationalFunction.derivative_eval_denominator inner environment left leftDefined,
    ← RationalFunction.derivative_eval_denominator outer environment right rightDefined,
    ← RationalFunction.derivative_eval_denominator inner environment right rightDefined,
    ← leftBase, ← rightBase] at cross
  exact secondQuotients _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftDefined rightDefined
    (identity.eval environment leftDefined rightDefined)
    (identity.derivative_eval outer environment leftDefined rightDefined)
    (identity.derivative_eval inner environment leftDefined rightDefined) cross

/-- Two original cross-product identities compose when the same middle denominator is genuinely defined.

The supplied environment witnesses a nonzero original polynomial guard.
Finite leading-coefficient cancellation removes only that guard from the
two actual coefficient certificates. Raw zero-denominator expressions are
not supplied with an unconditional transitivity rule.
-/
theorem trans_of_defined {left middle right : RationalFunction arity}
    (first : left.Identity middle) (second : middle.Identity right)
    (environment : Fin arity → Rational) (middleDefined : middle.Defined environment) : left.Identity right := by
  have middleNonzero : middle.denominator ≠ 0 := by
    intro zero
    apply middleDefined
    have value := congrArg (fun polynomial : Sparse Rational arity => polynomial.eval environment) zero
    exact value
  have firstCross : Sparse.mul left.numerator middle.denominator =
      Sparse.mul middle.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) first)
  have secondCross : Sparse.mul middle.numerator right.denominator =
      Sparse.mul right.numerator middle.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) second)
  apply congrArg Sparse.terms
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct) middleNonzero
  change (left.numerator * right.denominator) * middle.denominator =
    (right.numerator * left.denominator) * middle.denominator
  calc
    _ = (left.numerator * middle.denominator) * right.denominator := by ring1
    _ = (middle.numerator * left.denominator) * right.denominator :=
      congrArg (fun polynomial : Sparse Rational arity => polynomial * right.denominator) firstCross
    _ = (middle.numerator * right.denominator) * left.denominator := by ring1
    _ = (right.numerator * middle.denominator) * left.denominator :=
      congrArg (fun polynomial : Sparse Rational arity => polynomial * left.denominator) secondCross
    _ = _ := by ring1

/-- Two original coefficient identities preserve their actual rational multiplication cross-products. -/
theorem mul {left first right second : RationalFunction arity}
    (one : left.Identity first) (two : right.Identity second) :
    (RationalFunction.mul left right).Identity (RationalFunction.mul first second) := by
  have a : Sparse.mul left.numerator first.denominator = Sparse.mul first.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) one)
  have b : Sparse.mul right.numerator second.denominator = Sparse.mul second.numerator right.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) two)
  apply congrArg Sparse.terms
  change (left.numerator * right.numerator) * (first.denominator * second.denominator) =
    (first.numerator * second.numerator) * (left.denominator * right.denominator)
  calc
    _ = (left.numerator * first.denominator) * (right.numerator * second.denominator) := by ring1
    _ = (first.numerator * left.denominator) * (second.numerator * right.denominator) :=
      congrArg₂ (fun first second : Sparse Rational arity => first * second) a b
    _ = _ := by ring1

/-- Reversing both original quotient pairs preserves their actual coefficient identity. -/
theorem inv {left right : RationalFunction arity} (identity : left.Identity right) :
    (RationalFunction.inv left).Identity (RationalFunction.inv right) := by
  have cross : Sparse.mul left.numerator right.denominator = Sparse.mul right.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) identity)
  apply congrArg Sparse.terms
  change left.denominator * right.numerator = right.denominator * left.numerator
  calc
    _ = right.numerator * left.denominator := mul_comm _ _
    _ = left.numerator * right.denominator := cross.symm
    _ = _ := mul_comm _ _

/-- Dividing the same two original coefficient identities preserves their actual rational cross-products. -/
theorem div {left first right second : RationalFunction arity}
    (one : left.Identity first) (two : right.Identity second) :
    (RationalFunction.div left right).Identity (RationalFunction.div first second) :=
  one.mul two.inv

/-- Adding two original coefficient identities preserves their actual displayed quotient cross-products. -/
theorem add {left first right second : RationalFunction arity}
    (one : left.Identity first) (two : right.Identity second) :
    (RationalFunction.add left right).Identity (RationalFunction.add first second) := by
  have a : Sparse.mul left.numerator first.denominator = Sparse.mul first.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) one)
  have b : Sparse.mul right.numerator second.denominator = Sparse.mul second.numerator right.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) two)
  apply congrArg Sparse.terms
  change (left.numerator * right.denominator + right.numerator * left.denominator) *
      (first.denominator * second.denominator) =
    (first.numerator * second.denominator + second.numerator * first.denominator) *
      (left.denominator * right.denominator)
  calc
    _ = (left.numerator * first.denominator) * (right.denominator * second.denominator) +
        (right.numerator * second.denominator) * (left.denominator * first.denominator) := by ring1
    _ = (first.numerator * left.denominator) * (right.denominator * second.denominator) +
        (second.numerator * right.denominator) * (left.denominator * first.denominator) :=
      congrArg₂ (fun u v : Sparse Rational arity =>
        u * (right.denominator * second.denominator) + v * (left.denominator * first.denominator)) a b
    _ = _ := by ring1

/-- Negating the same original coefficient identity preserves its displayed denominator owners. -/
theorem neg {left right : RationalFunction arity} (identity : left.Identity right) :
    (RationalFunction.neg left).Identity (RationalFunction.neg right) := by
  have cross : Sparse.mul left.numerator right.denominator = Sparse.mul right.numerator left.denominator :=
    Sparse.ext (fun index => congrArg (Terms.coefficient index) identity)
  apply congrArg Sparse.terms
  change (-left.numerator) * right.denominator = (-right.numerator) * left.denominator
  calc
    _ = -(left.numerator * right.denominator) := by ring1
    _ = -(right.numerator * left.denominator) := congrArg (fun polynomial : Sparse Rational arity => -polynomial) cross
    _ = _ := by ring1

/-- Subtracting the two original coefficient identities preserves their actual rational cross-products. -/
theorem sub {left first right second : RationalFunction arity}
    (one : left.Identity first) (two : right.Identity second) :
    (RationalFunction.sub left right).Identity (RationalFunction.sub first second) :=
  one.add two.neg

end Identity

end Purelib.RationalFunctions.Multivariate.RationalFunction
