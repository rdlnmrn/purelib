module

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Polynomial.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Polynomial.Multivariate.Monomial
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational substitution in original sparse polynomial coefficients

The original finite monomial exponents construct powers of the supplied
rational coordinate owners. Each original term coefficient is retained, and
substitution folds the same original ordered coefficient list. Its exact
reading and domain laws refer to those actual coordinate denominator domains.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {targetArity : Nat}

namespace Monomial

/-- Substitute the original finite exponents by powers of their same supplied rational coordinate expressions. -/
@[expose] def substitute : {arity : Nat} → Monomial arity →
    (Fin arity → RationalFunction targetArity) → RationalFunction targetArity
  | 0, .nil, _ => RationalFunction.constant 1
  | _ + 1, .cons exponent tail, coordinates =>
      RationalFunction.mul (RationalFunction.pow (coordinates 0) exponent)
        (substitute tail (fun index => coordinates index.succ))

/-- Monomial substitution is defined wherever every original supplied coordinate is defined. -/
theorem substitute_defined {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute monomial coordinates).Defined environment := by
  induction monomial with
  | nil => exact RationalFunction.defined_constant environment 1
  | cons exponent tail ih =>
      exact RationalFunction.defined_mul _ _ _
        (RationalFunction.defined_pow environment (coordinates 0) (defined 0) exponent)
        (ih (fun index => coordinates index.succ) (fun index => defined index.succ))

/-- The substituted monomial reads the original monomial at the actual original coordinate readings. -/
theorem substitute_eval {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (substitute monomial coordinates).eval environment =
      monomial.eval (fun index => (coordinates index).eval environment) := by
  induction monomial with
  | nil => exact RationalFunction.eval_constant environment 1
  | cons exponent tail ih =>
      change (RationalFunction.mul (RationalFunction.pow (coordinates 0) exponent)
        (substitute tail (fun index => coordinates index.succ))).eval environment =
          (coordinates 0).eval environment ^ exponent *
            tail.eval (fun index => (coordinates index.succ).eval environment)
      rewrite [RationalFunction.eval_mul, RationalFunction.eval_pow, ih]
      rfl

/-- Unit readings of the original coordinate denominators leave the actual substituted monomial denominator unit. -/
private theorem substitute_denominator_eq_one {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (monomial.substitute coordinates).denominator.eval environment = 1 := by
  induction monomial with
  | nil => exact Sparse.eval_constant environment 1
  | cons exponent tail ih =>
      change (Sparse.mul (RationalFunction.pow (coordinates 0) exponent).denominator
        (tail.substitute (fun index => coordinates index.succ)).denominator).eval environment = 1
      rewrite [Sparse.eval_mul, RationalFunction.pow_denominator, Sparse.eval_pow, unit 0,
        ih (fun index => coordinates index.succ) (fun index => unit index.succ), one_pow]
      exact Fraction.Field.one_mul 1

/-- Original coordinate denominators at least one give the same lower bound for the actual monomial denominator. -/
private theorem substitute_denominator_one_le {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment) :
    1 ≤ (monomial.substitute coordinates).denominator.eval environment := by
  induction monomial with
  | nil =>
      change (1 : Rational) ≤ (Sparse.constant 1).eval environment
      rewrite [Sparse.eval_constant]
      exact le_rfl
  | cons exponent tail ih =>
      change 1 ≤ (Sparse.mul (RationalFunction.pow (coordinates 0) exponent).denominator
        (tail.substitute (fun index => coordinates index.succ)).denominator).eval environment
      rewrite [Sparse.eval_mul, RationalFunction.pow_denominator, Sparse.eval_pow]
      have power := Arithmetic.pow_le_pow_direct
        (by decide : (0 : Rational) ≤ 1) (lower 0) exponent
      rewrite [one_pow] at power
      have remaining := ih (fun index => coordinates index.succ) (fun index => lower index.succ)
      have product := Arithmetic.mul_le_mul_direct power remaining
        (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans power)
      rewrite [Fraction.Field.one_mul] at product
      exact product

end Monomial

namespace Term

/-- Substitute the same original monomial while retaining its actual rational coefficient. -/
@[expose] def substitute {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) : RationalFunction targetArity :=
  RationalFunction.mul (RationalFunction.constant term.coefficient) (term.monomial.substitute coordinates)

/-- The original coefficient and coordinate domains define the same substituted term. -/
theorem substitute_defined {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute term coordinates).Defined environment :=
  RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant environment term.coefficient)
    (term.monomial.substitute_defined coordinates environment defined)

/-- The substituted term reads the original coefficient times its same monomial at the coordinate readings. -/
theorem substitute_eval {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (substitute term coordinates).eval environment =
      term.eval (fun index => (coordinates index).eval environment) := by
  dsimp only [substitute, eval]
  rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant, Monomial.substitute_eval]
  rfl

/-- The same original constant coefficient preserves unit denominator readings under monomial substitution. -/
private theorem substitute_denominator_eq_one {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (term.substitute coordinates).denominator.eval environment = 1 := by
  change (Sparse.mul (Sparse.constant 1) (term.monomial.substitute coordinates).denominator).eval environment = 1
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Monomial.substitute_denominator_eq_one _ _ _ unit]
  exact Fraction.Field.one_mul 1

/-- The original constant coefficient preserves the lower bound of the same substituted monomial denominator. -/
private theorem substitute_denominator_one_le {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment) :
    1 ≤ (term.substitute coordinates).denominator.eval environment := by
  change 1 ≤ (Sparse.mul (Sparse.constant 1) (term.monomial.substitute coordinates).denominator).eval environment
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.one_mul]
  exact Monomial.substitute_denominator_one_le _ _ _ lower

/-- The actual substituted term partial obeys the two-coordinate chain rule on the original coordinate domains. -/
theorem derivative_substitute (term : Term Rational 2) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (direction : Fin 2) :
    ((term.substitute coordinates).derivative direction).eval environment =
      (term.derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (term.derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative direction).eval environment := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              have firstDefined := RationalFunction.defined_pow environment (coordinates 0) (defined 0) first
              have secondDefined := RationalFunction.defined_pow environment (coordinates 1) (defined 1) second
              have oneDefined : (RationalFunction.constant 1 : RationalFunction 2).Defined environment :=
                RationalFunction.defined_constant environment 1
              have remainingDefined := RationalFunction.defined_mul _ _ _ secondDefined oneDefined
              have productDefined := RationalFunction.defined_mul _ _ _ firstDefined remainingDefined
              change ((RationalFunction.mul (RationalFunction.constant coefficient)
                (RationalFunction.mul (RationalFunction.pow (coordinates 0) first)
                  (RationalFunction.mul (RationalFunction.pow (coordinates 1) second)
                    (RationalFunction.constant 1)))).derivative direction).eval environment =
                ((coefficient * (first : Rational)) * ((coordinates 0).eval environment ^ (first - 1) *
                  ((coordinates 1).eval environment ^ second * 1))) *
                    ((coordinates 0).derivative direction).eval environment +
                ((coefficient * (second : Rational)) * ((coordinates 0).eval environment ^ first *
                  ((coordinates 1).eval environment ^ (second - 1) * 1))) *
                    ((coordinates 1).derivative direction).eval environment
              rewrite [RationalFunction.derivative_eval_mul direction environment _ _
                (RationalFunction.defined_constant environment coefficient) productDefined,
                RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
                RationalFunction.derivative_eval_mul direction environment _ _ firstDefined remainingDefined,
                RationalFunction.derivative_eval_mul direction environment _ _ secondDefined oneDefined,
                RationalFunction.derivative_eval_constant,
                RationalFunction.derivative_eval_pow direction environment _ (defined 0) first,
                RationalFunction.derivative_eval_pow direction environment _ (defined 1) second]
              simp only [RationalFunction.eval_mul, RationalFunction.eval_pow, RationalFunction.eval_constant]
              ring1

/-- The actual substituted term second partial reads the original Hessian and coordinate second variations.

The original coefficient and finite monomial powers construct both ordered
partials. Their genuine second product and power laws give four Hessian
occurrences and two coordinate second-partial occurrences on the original
coordinate domains.
-/
theorem derivative_substitute_second (term : Term Rational 2) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (outer inner : Fin 2) :
    (((term.substitute coordinates).derivative inner).derivative outer).eval environment =
      ((term.derivative 0).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      ((term.derivative 0).derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      (((term.derivative 1).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment +
        ((term.derivative 1).derivative 1).eval (fun index => (coordinates index).eval environment) *
          ((coordinates 1).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment) +
      ((term.derivative 0).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 0).derivative inner).derivative outer).eval environment +
        (term.derivative 1).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 1).derivative inner).derivative outer).eval environment) := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first tail =>
          cases tail with
          | cons second tail =>
              cases tail
              have firstDefined := RationalFunction.defined_pow environment (coordinates 0) (defined 0) first
              have secondDefined := RationalFunction.defined_pow environment (coordinates 1) (defined 1) second
              have oneDefined : (RationalFunction.constant 1 : RationalFunction 2).Defined environment :=
                RationalFunction.defined_constant environment 1
              have remainingDefined := RationalFunction.defined_mul _ _ _ secondDefined oneDefined
              have productDefined := RationalFunction.defined_mul _ _ _ firstDefined remainingDefined
              change (((RationalFunction.mul (RationalFunction.constant coefficient)
                (RationalFunction.mul (RationalFunction.pow (coordinates 0) first)
                  (RationalFunction.mul (RationalFunction.pow (coordinates 1) second)
                    (RationalFunction.constant 1)))).derivative inner).derivative outer).eval environment = _
              simp only [RationalFunction.derivative_eval_second_mul outer inner environment _ _
                  (RationalFunction.defined_constant environment coefficient) productDefined,
                RationalFunction.derivative_eval_second_mul outer inner environment _ _ firstDefined remainingDefined,
                RationalFunction.derivative_eval_second_mul outer inner environment _ _ secondDefined oneDefined,
                RationalFunction.derivative_eval_mul outer environment _ _ firstDefined remainingDefined,
                RationalFunction.derivative_eval_mul inner environment _ _ firstDefined remainingDefined,
                RationalFunction.derivative_eval_mul outer environment _ _ secondDefined oneDefined,
                RationalFunction.derivative_eval_mul inner environment _ _ secondDefined oneDefined,
                RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_constant,
                RationalFunction.derivative_eval_second_pow outer inner environment _ (defined 0) first,
                RationalFunction.derivative_eval_second_pow outer inner environment _ (defined 1) second,
                RationalFunction.derivative_eval_pow outer environment _ (defined 0) first,
                RationalFunction.derivative_eval_pow inner environment _ (defined 0) first,
                RationalFunction.derivative_eval_pow outer environment _ (defined 1) second,
                RationalFunction.derivative_eval_pow inner environment _ (defined 1) second,
                RationalFunction.eval_mul, RationalFunction.eval_pow, RationalFunction.eval_constant,
                Term.derivative, ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
                ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide),
                Monomial.exponent, Term.eval, Monomial.eval, Nat.sub_sub, -eq_self, -iff_self]
              rewrite [show (0 : Fin 1).succ = (1 : Fin 2) by rfl]
              ring1

end Term

namespace Terms

/-- Substitute and add the same original ordered finite term occurrences. -/
@[expose] def substitute {arity : Nat} (coordinates : Fin arity → RationalFunction targetArity) :
    List (Term Rational arity) → RationalFunction targetArity
  | [] => RationalFunction.constant 0
  | term :: remaining => RationalFunction.add (term.substitute coordinates) (substitute coordinates remaining)

/-- The actual original finite substitution sum multiplies unit denominator readings to a unit reading. -/
private theorem substitute_denominator_eq_one {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (substitute coordinates terms).denominator.eval environment = 1 := by
  induction terms with
  | nil => exact Sparse.eval_constant environment 1
  | cons term remaining ih =>
      change (Sparse.mul (term.substitute coordinates).denominator
        (substitute coordinates remaining).denominator).eval environment = 1
      rewrite [Sparse.eval_mul, Term.substitute_denominator_eq_one _ _ _ unit, ih]
      exact Fraction.Field.one_mul 1

/-- The actual original substitution sum multiplies denominator readings that are each at least one. -/
private theorem substitute_denominator_one_le {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment) :
    1 ≤ (substitute coordinates terms).denominator.eval environment := by
  induction terms with
  | nil =>
      change (1 : Rational) ≤ (Sparse.constant 1).eval environment
      rewrite [Sparse.eval_constant]
      exact le_rfl
  | cons term remaining ih =>
      change 1 ≤ (Sparse.mul (term.substitute coordinates).denominator
        (substitute coordinates remaining).denominator).eval environment
      rewrite [Sparse.eval_mul]
      have first := Term.substitute_denominator_one_le term coordinates environment lower
      have product := Arithmetic.mul_le_mul_direct first ih
        (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans first)
      rewrite [Fraction.Field.one_mul] at product
      exact product

/-- The original coordinate domains define the complete same retained term-list substitution. -/
theorem substitute_defined {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute coordinates terms).Defined environment := by
  induction terms with
  | nil => exact RationalFunction.defined_constant environment 0
  | cons term remaining ih =>
      exact RationalFunction.defined_add _ _ _ (term.substitute_defined coordinates environment defined) ih

/-- The substituted finite sum reads the original ordered term list at the same actual coordinate readings. -/
theorem substitute_eval {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute coordinates terms).eval environment =
      eval (fun index => (coordinates index).eval environment) terms := by
  induction terms with
  | nil => exact RationalFunction.eval_constant environment 0
  | cons term remaining ih =>
      dsimp only [substitute, eval]
      rewrite [RationalFunction.eval_add _ _ _ (term.substitute_defined coordinates environment defined)
        (substitute_defined remaining coordinates environment defined), Term.substitute_eval, ih]
      rfl

/-- The substituted term-list partial sums its two original coefficient partials times coordinate variations. -/
theorem derivative_substitute (terms : List (Term Rational 2)) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (direction : Fin 2) :
    ((substitute coordinates terms).derivative direction).eval environment =
      partialEval 0 (fun index => (coordinates index).eval environment) terms *
        ((coordinates 0).derivative direction).eval environment +
      partialEval 1 (fun index => (coordinates index).eval environment) terms *
        ((coordinates 1).derivative direction).eval environment := by
  induction terms with
  | nil =>
      change ((RationalFunction.constant 0 : RationalFunction 2).derivative direction).eval environment =
        0 * ((coordinates 0).derivative direction).eval environment +
          0 * ((coordinates 1).derivative direction).eval environment
      rewrite [RationalFunction.derivative_eval_constant]
      ring1
  | cons term remaining ih =>
      change ((RationalFunction.add (term.substitute coordinates) (substitute coordinates remaining)).derivative
        direction).eval environment =
          ((term.derivative 0).eval (fun index => (coordinates index).eval environment) +
            partialEval 0 (fun index => (coordinates index).eval environment) remaining) *
              ((coordinates 0).derivative direction).eval environment +
          ((term.derivative 1).eval (fun index => (coordinates index).eval environment) +
            partialEval 1 (fun index => (coordinates index).eval environment) remaining) *
              ((coordinates 1).derivative direction).eval environment
      rewrite [RationalFunction.derivative_eval_add direction environment _ _
        (term.substitute_defined coordinates environment defined)
        (substitute_defined remaining coordinates environment defined),
        term.derivative_substitute coordinates environment defined direction, ih]
      ring1

/-- The same ordered term-list partial separates its original head and retained tail. -/
private theorem partialEval_cons (direction : Fin 2) (environment : Fin 2 → Rational)
    (term : Term Rational 2) (remaining : List (Term Rational 2)) :
    partialEval direction environment (term :: remaining) =
      (term.derivative direction).eval environment + partialEval direction environment remaining := rfl

/-- The actual substituted term-list second partial sums its original Hessian and coordinate variations.

The original retained list order and coefficient occurrences stay fixed.
The true second sum rule combines each original term's second chain law
with the same retained tail on the original coordinate domains.
-/
theorem derivative_substitute_second (terms : List (Term Rational 2)) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (outer inner : Fin 2) :
    (((substitute coordinates terms).derivative inner).derivative outer).eval environment =
      partialEval 0 (fun index => (coordinates index).eval environment) (terms.map (Term.derivative 0)) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      partialEval 1 (fun index => (coordinates index).eval environment) (terms.map (Term.derivative 0)) *
        ((coordinates 1).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      (partialEval 0 (fun index => (coordinates index).eval environment) (terms.map (Term.derivative 1)) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment +
        partialEval 1 (fun index => (coordinates index).eval environment) (terms.map (Term.derivative 1)) *
          ((coordinates 1).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment) +
      (partialEval 0 (fun index => (coordinates index).eval environment) terms *
          (((coordinates 0).derivative inner).derivative outer).eval environment +
        partialEval 1 (fun index => (coordinates index).eval environment) terms *
          (((coordinates 1).derivative inner).derivative outer).eval environment) := by
  induction terms with
  | nil =>
      change (((RationalFunction.constant 0 : RationalFunction 2).derivative inner).derivative outer).eval
        environment = 0 * _ * _ + 0 * _ * _ + (0 * _ * _ + 0 * _ * _) + (0 * _ + 0 * _)
      rewrite [RationalFunction.derivative_eval_second_constant]
      ring1
  | cons term remaining ih =>
      change (((RationalFunction.add (term.substitute coordinates) (substitute coordinates remaining)).derivative
        inner).derivative outer).eval environment = _
      rewrite [RationalFunction.derivative_eval_second_add outer inner environment _ _
        (term.substitute_defined coordinates environment defined)
        (substitute_defined remaining coordinates environment defined),
        term.derivative_substitute_second coordinates environment defined outer inner, ih]
      simp only [List.map_cons, partialEval_cons]
      ring1

end Terms

namespace Sparse

/-- Substitute rational coordinates in the original canonical sparse coefficient table. -/
@[expose] def substitute {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) : RationalFunction targetArity :=
  Terms.substitute coordinates polynomial.terms

/-- Unit original coordinate-denominator readings give a unit actual denominator for the same sparse substitution.

The original finite exponent and coefficient occurrences are retained. This
is an exact denominator reading of their original substitution procedure;
it does not replace the coordinate quotients by polynomial owners.
-/
theorem substitute_denominator_eq_one {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (polynomial.substitute coordinates).denominator.eval environment = 1 :=
  Terms.substitute_denominator_eq_one polynomial.terms coordinates environment unit

/-- Lower bounds of one for the original coordinate denominators bound the actual sparse substitution denominator.

The proof follows the same original finite exponents, coefficients and
ordered term list. It does not normalize or replace the supplied quotients.
-/
theorem substitute_denominator_one_le {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment) :
    1 ≤ (polynomial.substitute coordinates).denominator.eval environment :=
  Terms.substitute_denominator_one_le polynomial.terms coordinates environment lower

/-- Sparse substitution retains the same original rational coordinate denominator domains. -/
theorem substitute_defined {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute polynomial coordinates).Defined environment :=
  Terms.substitute_defined polynomial.terms coordinates environment defined

/-- The rational substituted expression reads the original sparse polynomial at the original coordinate readings. -/
theorem substitute_eval {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    (substitute polynomial coordinates).eval environment =
      polynomial.eval (fun index => (coordinates index).eval environment) :=
  Terms.substitute_eval polynomial.terms coordinates environment defined

/-- Unit coordinate denominators identify the actual substituted numerator with the original polynomial reading. -/
theorem substitute_numerator_of_unit_denominators {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (polynomial.substitute coordinates).numerator.eval environment =
      polynomial.eval (fun index => (coordinates index).eval environment) := by
  have defined : ∀ index, (coordinates index).Defined environment := by
    intro index
    change (coordinates index).denominator.eval environment ≠ 0
    rewrite [unit index]
    decide
  have value := polynomial.substitute_eval coordinates environment defined
  change (polynomial.substitute coordinates).numerator.eval environment /
    (polynomial.substitute coordinates).denominator.eval environment = _ at value
  rewrite [polynomial.substitute_denominator_eq_one coordinates environment unit] at value
  calc
    _ = ((polynomial.substitute coordinates).numerator.eval environment / 1) * 1 :=
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (1 : Rational) ≠ 0)).symm
    _ = _ := (Fraction.Field.mul_one_direct _).trans value

/-- The actual sparse rational substitution partial obeys the original two-coordinate polynomial chain rule. -/
theorem derivative_substitute (polynomial : Sparse Rational 2) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (direction : Fin 2) :
    ((polynomial.substitute coordinates).derivative direction).eval environment =
      (polynomial.derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (polynomial.derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative direction).eval environment := by
  rewrite [Sparse.eval_partial, Sparse.eval_partial]
  exact Terms.derivative_substitute polynomial.terms coordinates environment defined direction

/-- The actual sparse rational substitution second partial reads its original Hessian and map second variations.

Each canonical original coefficient occurrence is substituted by the same
coordinate owners. The actual ordered sparse Hessian readings and the two
coordinate second partials give the complete second chain rule.
-/
theorem derivative_substitute_second (polynomial : Sparse Rational 2) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment)
    (outer inner : Fin 2) :
    (((polynomial.substitute coordinates).derivative inner).derivative outer).eval environment =
      ((polynomial.derivative 0).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      ((polynomial.derivative 0).derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      (((polynomial.derivative 1).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment +
        ((polynomial.derivative 1).derivative 1).eval (fun index => (coordinates index).eval environment) *
          ((coordinates 1).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment) +
      ((polynomial.derivative 0).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 0).derivative inner).derivative outer).eval environment +
        (polynomial.derivative 1).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 1).derivative inner).derivative outer).eval environment) := by
  rewrite [eval_partial_second, eval_partial_second, eval_partial_second, eval_partial_second,
    eval_partial, eval_partial]
  exact Terms.derivative_substitute_second polynomial.terms coordinates environment defined outer inner

end Sparse

namespace Monomial

/-- Unit coordinate denominators make the original monomial substitution exactly its polynomial composition. -/
private theorem substitute_of_unit_coordinates {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    monomial.substitute coordinates =
      RationalFunction.ofPolynomial (monomial.compose (fun index => (coordinates index).numerator)) := by
  induction monomial with
  | nil => rfl
  | cons exponent remaining ih =>
      change RationalFunction.mul (RationalFunction.pow (coordinates 0) exponent)
          (remaining.substitute (fun index => coordinates index.succ)) = _
      rewrite [ih (fun index => coordinates index.succ) (fun index => unit index.succ)]
      change (⟨Sparse.mul (RationalFunction.pow (coordinates 0) exponent).numerator
          (remaining.compose (fun index => (coordinates index.succ).numerator)),
        Sparse.mul (RationalFunction.pow (coordinates 0) exponent).denominator (Sparse.constant 1)⟩ :
          RationalFunction targetArity) =
        ⟨Sparse.mul (Sparse.pow (coordinates 0).numerator exponent)
          (remaining.compose (fun index => (coordinates index.succ).numerator)), Sparse.constant 1⟩
      apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction targetArity))
      · exact congrArg (fun first => Sparse.mul first
          (remaining.compose (fun index => (coordinates index.succ).numerator)))
          (RationalFunction.pow_numerator (coordinates 0) exponent)
      · rewrite [RationalFunction.pow_denominator, unit 0, ← Sparse.pow_eq]
        change (1 : Sparse Rational targetArity) ^ exponent * 1 = 1
        rewrite [one_pow]
        exact one_mul _

end Monomial

namespace Term

/-- Unit coordinate denominators retain the exact original coefficient and composed monomial numerator. -/
private theorem substitute_of_unit_coordinates {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    term.substitute coordinates =
      RationalFunction.ofPolynomial (term.compose (fun index => (coordinates index).numerator)) := by
  change RationalFunction.mul (RationalFunction.constant term.coefficient) (term.monomial.substitute coordinates) = _
  rewrite [Monomial.substitute_of_unit_coordinates term.monomial coordinates unit]
  change (⟨Sparse.mul (Sparse.constant term.coefficient)
      (term.monomial.compose (fun index => (coordinates index).numerator)),
    Sparse.mul (Sparse.constant 1) (Sparse.constant 1)⟩ : RationalFunction targetArity) =
    ⟨Sparse.mul (Sparse.constant term.coefficient)
      (term.monomial.compose (fun index => (coordinates index).numerator)), Sparse.constant 1⟩
  have product : Sparse.mul (Sparse.constant (arity := targetArity) (1 : Rational)) (Sparse.constant 1) =
      Sparse.constant 1 := one_mul _
  rewrite [product]
  rfl

end Term

namespace Terms

/-- Unit coordinate denominators preserve the whole original ordered substitution's exact polynomial value. -/
private theorem substitute_of_unit_coordinates {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    substitute coordinates terms =
      RationalFunction.ofPolynomial (compose (fun index => (coordinates index).numerator) terms) := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change RationalFunction.add (term.substitute coordinates) (substitute coordinates remaining) = _
      rewrite [Term.substitute_of_unit_coordinates term coordinates unit, ih]
      change (⟨(term.compose (fun index => (coordinates index).numerator)) * 1 +
          (compose (fun index => (coordinates index).numerator) remaining) * 1, 1 * 1⟩ :
        RationalFunction targetArity) =
        ⟨term.compose (fun index => (coordinates index).numerator) +
          compose (fun index => (coordinates index).numerator) remaining, 1⟩
      rewrite [mul_one, mul_one, one_mul]
      rfl

end Terms

namespace Sparse

/-- Unit coordinate denominators identify the complete original sparse substitution with polynomial adoption.

The same original coordinate numerator tables and ordered source coefficients
construct both sides. This is an exact numerator-and-denominator value law,
without an evaluation identity or a replacement coordinate owner.
-/
theorem substitute_of_unit_coordinates {arity : Nat} (input : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = constant 1) :
    input.substitute coordinates =
      RationalFunction.ofPolynomial (input.compose (fun index => (coordinates index).numerator)) :=
  Terms.substitute_of_unit_coordinates input.terms coordinates unit

end Sparse

end Purelib.Polynomial.Multivariate

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)

namespace Monomial

/-- The original monomial substitution multiplies its same coordinate denominator powers. -/
private theorem substitute_denominator {arity targetArity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (monomial.substitute coordinates).denominator.eval environment =
      monomial.eval (fun index => (coordinates index).denominator.eval environment) := by
  induction monomial with
  | nil => exact Sparse.eval_constant environment 1
  | cons exponent tail ih =>
      change (Sparse.mul (RationalFunction.pow (coordinates 0) exponent).denominator
        (tail.substitute (fun index => coordinates index.succ)).denominator).eval environment =
          (coordinates 0).denominator.eval environment ^ exponent *
            tail.eval (fun index => (coordinates index.succ).denominator.eval environment)
      rewrite [Sparse.eval_mul, RationalFunction.pow_denominator, Sparse.eval_pow,
        ih (fun index => coordinates index.succ)]
      rfl

end Monomial

namespace Term

/-- The original rational coefficient retains the same monomial substitution denominator. -/
private theorem substitute_denominator {arity targetArity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (term.substitute coordinates).denominator.eval environment =
      term.monomial.eval (fun index => (coordinates index).denominator.eval environment) := by
  change (Sparse.mul (Sparse.constant 1) (term.monomial.substitute coordinates).denominator).eval environment = _
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Monomial.substitute_denominator]
  exact Fraction.Field.one_mul _

end Term

namespace Terms

/-- Ordered original term substitution multiplies the retained monomial denominator readings. -/
private theorem substitute_denominator {arity targetArity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (Terms.substitute coordinates terms).denominator.eval environment =
      (terms.map (fun term => term.monomial.eval
        (fun index => (coordinates index).denominator.eval environment))).foldr
          (fun first last : Rational => first * last) 1 := by
  induction terms with
  | nil => exact Sparse.eval_constant environment 1
  | cons term remaining ih =>
      change (Sparse.mul (term.substitute coordinates).denominator
        (Terms.substitute coordinates remaining).denominator).eval environment =
          term.monomial.eval (fun index => (coordinates index).denominator.eval environment) *
            (remaining.map (fun term => term.monomial.eval
              (fun index => (coordinates index).denominator.eval environment))).foldr
                (fun first last : Rational => first * last) 1
      rewrite [Sparse.eval_mul, Term.substitute_denominator, ih]
      rfl

end Terms

namespace Sparse

/-- The literal sparse substitution denominator is the ordered product of its original monomial readings.

Every original term occurrence contributes its actual exponent powers of
the supplied coordinate-denominator readings. The identity includes zero,
negative and subunit readings; it neither cancels poles nor assumes a domain
or replaces the original quotient construction.
-/
theorem substitute_denominator {arity targetArity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational) :
    (polynomial.substitute coordinates).denominator.eval environment =
      (polynomial.terms.map (fun term => term.monomial.eval
        (fun index => (coordinates index).denominator.eval environment))).foldr
          (fun first last : Rational => first * last) 1 :=
  Terms.substitute_denominator polynomial.terms coordinates environment

end Sparse

end Purelib.Polynomial.Multivariate
