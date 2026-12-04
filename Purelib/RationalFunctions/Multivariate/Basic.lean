module

public import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational functions with original finite multivariate coefficients

Each function retains its displayed sparse numerator and denominator. Arithmetic
constructs finite coefficient expressions without a quotient of expressions.
The actual denominator reading supplies the domain condition. Coordinate
derivatives use the checked partials of those original coefficient tables.
-/

public section

namespace Purelib.RationalFunctions.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A displayed numerator and denominator in their original finite variable order. -/
structure RationalFunction (arity : Nat) where
  /-- The original sparse numerator, including its exact coefficient data. -/
  numerator : Sparse Rational arity
  /-- The original sparse denominator, including its exact coefficient data. -/
  denominator : Sparse Rational arity

constructive_injectivity RationalFunction

namespace RationalFunction

variable {arity : Nat}

/-- Read the original displayed quotient at an exact coordinate environment. -/
@[expose] def eval (environment : Fin arity → Rational) (input : RationalFunction arity) : Rational :=
  input.numerator.eval environment / input.denominator.eval environment

/-- Pointwise equal original coordinate readings preserve the same retained numerator and denominator quotient. -/
theorem eval_congr (input : RationalFunction arity) (left right : Fin arity → Rational)
    (agree : ∀ index, left index = right index) : input.eval left = input.eval right :=
  congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
    (Sparse.eval_congr input.numerator left right agree) (Sparse.eval_congr input.denominator left right agree)

/-- The displayed denominator is nonzero at the retained coordinate environment. -/
@[expose] def Defined (input : RationalFunction arity) (environment : Fin arity → Rational) : Prop :=
  input.denominator.eval environment ≠ 0

/-- Decide the original denominator condition by exact finite rational arithmetic. -/
instance definedDecidable (input : RationalFunction arity) (environment : Fin arity → Rational) :
    Decidable (input.Defined environment) := inferInstanceAs (Decidable (_ ≠ (0 : Rational)))

/-- Pointwise transport of original coordinate readings preserves the same original denominator-domain certificate. -/
theorem defined_congr (input : RationalFunction arity) (left right : Fin arity → Rational)
    (agree : ∀ index, left index = right index) (defined : input.Defined left) : input.Defined right :=
  fun zero => defined ((Sparse.eval_congr input.denominator left right agree).trans zero)

/-- The actual original numerator reads the quotient times its same nonzero denominator. -/
theorem numerator_eval (input : RationalFunction arity) (environment : Fin arity → Rational)
    (defined : input.Defined environment) :
    input.numerator.eval environment = input.eval environment * input.denominator.eval environment :=
  (Fraction.Field.div_mul_cancel_of_ne _ _ defined).symm

/-- Retain a sparse polynomial as a rational function with denominator one. -/
@[expose] def ofPolynomial (input : Sparse Rational arity) : RationalFunction arity :=
  ⟨input, Sparse.constant 1⟩

/-- A supplied literal unit-denominator witness identifies the same original numerator's polynomial adoption. -/
theorem ofPolynomial_eq (input : RationalFunction arity) (unit : input.denominator = Sparse.constant 1) :
    ofPolynomial input.numerator = input := by
  cases input with
  | mk numerator denominator =>
      change denominator = Sparse.constant 1 at unit
      cases unit
      rfl

/-- A constant rational function at the original finite arity. -/
@[expose] def constant (value : Rational) : RationalFunction arity := ofPolynomial (Sparse.constant value)

/-- The rational coordinate function at its original finite variable index. -/
@[expose] def coordinate (index : Fin arity) : RationalFunction arity := ofPolynomial (Sparse.atom index)

/-- Add the two original quotients using their retained numerator and denominator tables. -/
@[expose] def add (left right : RationalFunction arity) : RationalFunction arity :=
  ⟨Sparse.add (Sparse.mul left.numerator right.denominator) (Sparse.mul right.numerator left.denominator),
    Sparse.mul left.denominator right.denominator⟩

/-- Negate the original numerator while retaining the original denominator. -/
@[expose] def neg (input : RationalFunction arity) : RationalFunction arity :=
  ⟨Sparse.neg input.numerator, input.denominator⟩

/-- Subtract the two displayed quotients using their original coefficient owners. -/
@[expose] def sub (left right : RationalFunction arity) : RationalFunction arity := add left (neg right)

/-- Multiply the two original quotients by finite numerator and denominator convolution. -/
@[expose] def mul (left right : RationalFunction arity) : RationalFunction arity :=
  ⟨Sparse.mul left.numerator right.numerator, Sparse.mul left.denominator right.denominator⟩

/-- Exchange the original numerator and denominator to construct the reciprocal. -/
@[expose] def inv (input : RationalFunction arity) : RationalFunction arity :=
  ⟨input.denominator, input.numerator⟩

/-- Divide by the displayed reciprocal without selecting a different expression owner. -/
@[expose] def div (left right : RationalFunction arity) : RationalFunction arity := mul left (inv right)

/-- Construct a natural power by retaining the original quotient and each preceding finite product. -/
@[expose] def pow (input : RationalFunction arity) : Nat → RationalFunction arity
  | 0 => constant 1
  | exponent + 1 => mul (pow input exponent) input

/-- Construct a coordinate derivative by the original finite quotient rule. -/
@[expose] def derivative (index : Fin 2) (input : RationalFunction 2) : RationalFunction 2 :=
  ⟨Sparse.sub (Sparse.mul (Sparse.derivative index input.numerator) input.denominator)
      (Sparse.mul input.numerator (Sparse.derivative index input.denominator)),
    Sparse.mul input.denominator input.denominator⟩

/-- Rational-function addition uses the original finite numerator and denominator constructor. -/
instance : Add (RationalFunction arity) := ⟨add⟩

/-- Rational-function subtraction uses the original finite quotient difference constructor. -/
instance : Sub (RationalFunction arity) := ⟨sub⟩

/-- Rational-function multiplication uses the original finite coefficient convolution constructor. -/
instance : Mul (RationalFunction arity) := ⟨mul⟩

/-- Rational-function negation retains the original denominator owner. -/
instance : Neg (RationalFunction arity) := ⟨neg⟩

/-- The original polynomial coefficient table has the same exact quotient reading. -/
theorem eval_ofPolynomial (environment : Fin arity → Rational) (input : Sparse Rational arity) :
    eval environment (ofPolynomial input) = input.eval environment := by
  change input.eval environment / (Sparse.constant (1 : Rational)).eval environment = _
  rewrite [Sparse.eval_constant]
  change input.eval environment * (1 : Rational)⁻¹ = _
  rewrite [show (1 : Rational)⁻¹ = 1 by decide, mul_one]
  rfl

/-- A displayed constant reads its retained rational value at every environment. -/
theorem eval_constant (environment : Fin arity → Rational) (value : Rational) :
    eval environment (constant value) = value :=
  (eval_ofPolynomial environment _).trans (Sparse.eval_constant environment value)

/-- A displayed coordinate reads its original indexed coordinate value. -/
theorem eval_coordinate (environment : Fin arity → Rational) (index : Fin arity) :
    eval environment (coordinate index) = environment index :=
  (eval_ofPolynomial environment _).trans (Sparse.eval_atom environment index)

/-- Every polynomial quotient has a nonzero displayed denominator. -/
theorem defined_ofPolynomial (environment : Fin arity → Rational) (input : Sparse Rational arity) :
    (ofPolynomial input).Defined environment := by
  change (Sparse.constant (1 : Rational)).eval environment ≠ 0
  rewrite [Sparse.eval_constant]
  decide

/-- Every displayed rational constant has its original nonzero denominator one. -/
theorem defined_constant (environment : Fin arity → Rational) (value : Rational) :
    (constant value).Defined environment := defined_ofPolynomial environment _

/-- Addition retains a nonzero denominator when both original quotients are defined. -/
theorem defined_add (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightDefined : right.Defined environment) :
    (add left right).Defined environment := by
  change (Sparse.mul left.denominator right.denominator).eval environment ≠ 0
  rewrite [Sparse.eval_mul]
  exact Field.mul_ne_zero_direct leftDefined rightDefined

/-- Negation retains exactly the original denominator condition. -/
theorem defined_neg (environment : Fin arity → Rational) (input : RationalFunction arity)
    (defined : input.Defined environment) : (neg input).Defined environment := defined

/-- Subtraction retains a nonzero denominator on the two original domains. -/
theorem defined_sub (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightDefined : right.Defined environment) :
    (sub left right).Defined environment :=
  defined_add environment left (neg right) leftDefined rightDefined

/-- A nonzero original quotient reading supplies the reciprocal's displayed denominator. -/
theorem defined_inv (environment : Fin arity → Rational) (input : RationalFunction arity)
    (nonzero : input.eval environment ≠ 0) : (inv input).Defined environment := by
  intro numeratorZero
  change input.numerator.eval environment = 0 at numeratorZero
  apply nonzero
  change input.numerator.eval environment * (input.denominator.eval environment)⁻¹ = 0
  rewrite [numeratorZero, Field.zero_mul_direct]
  rfl

/-- Multiplication retains a nonzero denominator when both original quotients are defined. -/
theorem defined_mul (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightDefined : right.Defined environment) :
    (mul left right).Defined environment := defined_add environment left right leftDefined rightDefined

/-- Division is defined when the two original quotients are defined and the divisor reading is nonzero. -/
theorem defined_div (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightNonzero : right.eval environment ≠ 0) :
    (div left right).Defined environment :=
  defined_mul environment left (inv right) leftDefined (defined_inv environment right rightNonzero)

/-- Differentiation retains a nonzero denominator on the original denominator domain. -/
theorem defined_derivative (index : Fin 2) (environment : Fin 2 → Rational) (input : RationalFunction 2)
    (defined : input.Defined environment) : (derivative index input).Defined environment := by
  change (Sparse.mul input.denominator input.denominator).eval environment ≠ 0
  rewrite [Sparse.eval_mul]
  exact Field.mul_ne_zero_direct defined defined

/-- Every finite quotient power retains a nonzero denominator on the original input domain. -/
theorem defined_pow (environment : Fin arity → Rational) (input : RationalFunction arity)
    (defined : input.Defined environment) (exponent : Nat) : (pow input exponent).Defined environment := by
  induction exponent with
  | zero => exact defined_constant environment 1
  | succ exponent ih => exact defined_mul environment (pow input exponent) input ih defined

/-- A constructed sum reads the sum of the two actual quotient readings on their domain. -/
theorem eval_add (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightDefined : right.Defined environment) :
    eval environment (add left right) = eval environment left + eval environment right := by
  change (Sparse.add _ _).eval environment / (Sparse.mul _ _).eval environment = _
  rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  unfold eval
  apply Field.mul_right_cancel_of_ne (Field.mul_ne_zero_direct leftDefined rightDefined)
  rewrite [Field.div_mul_cancel_of_ne _ _ (Field.mul_ne_zero_direct leftDefined rightDefined)]
  calc
    _ = (left.numerator.eval environment / left.denominator.eval environment *
          left.denominator.eval environment) * right.denominator.eval environment +
        (right.numerator.eval environment / right.denominator.eval environment *
          right.denominator.eval environment) * left.denominator.eval environment := by
      rewrite [Field.div_mul_cancel_of_ne _ _ leftDefined, Field.div_mul_cancel_of_ne _ _ rightDefined]
      rfl
    _ = _ := by ring1

/-- Negating the original numerator negates the exact quotient reading. -/
theorem eval_neg (environment : Fin arity → Rational) (input : RationalFunction arity) :
    eval environment (neg input) = -eval environment input := by
  change (Sparse.neg input.numerator).eval environment / input.denominator.eval environment = _
  rewrite [Sparse.eval_neg]
  exact Compatibility.negativeDiv _ _

/-- A constructed difference reads the difference of the original quotients on their domains. -/
theorem eval_sub (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (leftDefined : left.Defined environment) (rightDefined : right.Defined environment) :
    eval environment (sub left right) = eval environment left - eval environment right := by
  rewrite [sub, eval_add environment left (neg right) leftDefined rightDefined, eval_neg]
  rfl

/-- The constructed product reads the product of the two original quotient readings. -/
theorem eval_mul (environment : Fin arity → Rational) (left right : RationalFunction arity) :
    eval environment (mul left right) = eval environment left * eval environment right := by
  change (Sparse.mul left.numerator right.numerator).eval environment /
    (Sparse.mul left.denominator right.denominator).eval environment = _
  rewrite [Sparse.eval_mul, Sparse.eval_mul]
  exact (Field.div_mul_div_direct _ _ _ _).symm

/-- Exchanging the retained numerator and denominator reads the reciprocal on the original nonzero domain. -/
theorem eval_inv (environment : Fin arity → Rational) (input : RationalFunction arity)
    (defined : input.Defined environment) (nonzero : input.eval environment ≠ 0) :
    eval environment (inv input) = (eval environment input)⁻¹ := by
  have numeratorNonzero : input.numerator.eval environment ≠ 0 := defined_inv environment input nonzero
  apply Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (input.denominator.eval environment / input.numerator.eval environment) *
        (input.numerator.eval environment / input.denominator.eval environment) := rfl
    _ = ((input.denominator.eval environment / input.numerator.eval environment) *
        input.numerator.eval environment) / input.denominator.eval environment := by
      simp only [Field.div_eq_mul_inv_direct]
      ring1
    _ = input.denominator.eval environment / input.denominator.eval environment := by
      rewrite [Field.div_mul_cancel_of_ne _ _ numeratorNonzero]
      rfl
    _ = 1 := Fraction.Field.mul_inv_cancel (input.denominator.eval environment) defined
    _ = _ := (Fraction.Field.inv_mul_cancel (input.eval environment) nonzero).symm

/-- A retained quotient of rational functions reads the quotient of the same original scalar readings. -/
theorem eval_div (environment : Fin arity → Rational) (left right : RationalFunction arity)
    (rightDefined : right.Defined environment) (rightNonzero : right.eval environment ≠ 0) :
    eval environment (div left right) = eval environment left / eval environment right := by
  rewrite [div, eval_mul, eval_inv environment right rightDefined rightNonzero]
  rfl

/-- The derivative reading is the quotient rule for the original numerator and denominator. -/
theorem eval_derivative (index : Fin 2) (environment : Fin 2 → Rational) (input : RationalFunction 2) :
    eval environment (derivative index input) =
      ((Sparse.derivative index input.numerator).eval environment * input.denominator.eval environment -
        input.numerator.eval environment * (Sparse.derivative index input.denominator).eval environment) /
          (input.denominator.eval environment * input.denominator.eval environment) := by
  change (Sparse.sub _ _).eval environment / (Sparse.mul _ _).eval environment = _
  rewrite [Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  rfl

/-- Every original finite quotient power reads the natural power of that same quotient. -/
theorem eval_pow (environment : Fin arity → Rational) (input : RationalFunction arity) (exponent : Nat) :
    (pow input exponent).eval environment = input.eval environment ^ exponent := by
  induction exponent with
  | zero => exact (eval_constant environment 1).trans (pow_zero _).symm
  | succ exponent ih =>
      dsimp only [pow]
      rewrite [eval_mul, ih, pow_succ]
      rfl

/-- Quotient powers retain the same original finite sparse numerator power. -/
theorem pow_numerator (input : RationalFunction arity) : ∀ exponent,
    (input.pow exponent).numerator = Sparse.pow input.numerator exponent
  | 0 => rfl
  | exponent + 1 => by
      change Sparse.mul (input.pow exponent).numerator input.numerator =
        Sparse.mul input.numerator (Sparse.pow input.numerator exponent)
      rewrite [pow_numerator input exponent]
      exact mul_comm _ _

/-- Quotient powers retain the same original finite sparse denominator power. -/
theorem pow_denominator (input : RationalFunction arity) : ∀ exponent,
    (input.pow exponent).denominator = Sparse.pow input.denominator exponent
  | 0 => rfl
  | exponent + 1 => by
      change Sparse.mul (input.pow exponent).denominator input.denominator =
        Sparse.mul input.denominator (Sparse.pow input.denominator exponent)
      rewrite [pow_denominator input exponent]
      exact mul_comm _ _

end RationalFunction

end Purelib.RationalFunctions.Multivariate
