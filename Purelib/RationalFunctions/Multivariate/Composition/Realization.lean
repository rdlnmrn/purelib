module
import Purelib.RationalFunctions.Multivariate.Identity

public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Construction provenance for original quotient compositions

The actual result remains an original rational function. Its construction is
either the original literal composition or the retained guarded homogeneous
procedure. Both alternatives derive readings and genuine coordinate partials
on the same original source and outer domains.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- Construction provenance indexed by the original outer function, shared source caches and actual result.

The guarded alternative retains its actual homogeneous construction bank.
Neither alternative accepts a desired evaluator equality, derivative equation
or formal identity as an independent premise.
-/
inductive Realization (input : RationalFunction 2) {arity : Nat}
    {coordinates : Fin 2 → RationalFunction arity} (source : Source coordinates)
    (result : RationalFunction arity) where
  /-- The actual result is the original literal composition of those same original owners. -/
  | original (same : result = input.compose coordinates)
  /-- The actual result adopts the supplied original guarded construction and all its caches. -/
  | guarded (bank : Guarded input source) (same : result = bank.result)

namespace Realization

variable {arity : Nat} {coordinates : Fin 2 → RationalFunction arity}
variable {input : RationalFunction 2} {source : Source coordinates} {result : RationalFunction arity}

/-- Adopt the actual supplied guarded quotient without constructing a literal composition. -/
@[expose] def ofGuarded (bank : Guarded input source) : Realization input source bank.result :=
  .guarded bank rfl

/-- Literal or guarded provenance certifies the same original finite rational-function identity. -/
theorem identity (value : Realization input source result) : result.Identity (input.compose coordinates) := by
  cases value with
  | original same => rewrite [same]; rfl
  | guarded bank same => rewrite [same]; exact bank.identity

/-- Every admitted original source and outer point defines the retained actual quotient. -/
theorem defined (value : Realization input source result) (environment : Fin arity → Rational)
    (sourceDefined : source.Defined environment)
    (inputDefined : input.Defined (fun axis => (coordinates axis).eval environment)) :
    result.Defined environment := by
  cases value with
  | original same =>
      rewrite [same]
      exact input.defined_compose coordinates environment (source.coordinate_defined environment sourceDefined)
        inputDefined
  | guarded bank same => rewrite [same]; exact (bank.defined_iff environment).mpr ⟨sourceDefined, inputDefined⟩

/-- Both actual construction alternatives read the original outer quotient at the same original coordinate readings. -/
theorem eval (value : Realization input source result) (environment : Fin arity → Rational)
    (sourceDefined : source.Defined environment)
    (inputDefined : input.Defined (fun axis => (coordinates axis).eval environment)) :
    result.eval environment = input.eval (fun axis => (coordinates axis).eval environment) := by
  cases value with
  | original same =>
      rewrite [same]
      exact input.eval_compose coordinates environment (source.coordinate_defined environment sourceDefined)
        inputDefined
  | guarded bank same => rewrite [same]; exact bank.eval environment ⟨sourceDefined, inputDefined⟩

/-- Either retained construction preserves a nonnegative lower outer-denominator reading.

Both original source-coordinate denominators must read at least one. The
literal branch follows its actual sparse substitutions; the guarded branch
uses its retained shared source guard and homogeneous denominator power.
-/
theorem denominator_lower (value : Realization input source result) (environment : Fin arity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment)
    (outerNonnegative : 0 ≤ input.denominator.eval (fun index => (coordinates index).eval environment)) :
    input.denominator.eval (fun index => (coordinates index).eval environment) ≤
      result.denominator.eval environment := by
  cases value with
  | original same =>
      rewrite [same]
      exact input.compose_denominator_lower coordinates environment lower outerNonnegative
  | guarded bank same =>
      have sourceLower : 1 ≤ source.denominator.eval environment := by
        rewrite [source.denominator_eq, Sparse.eval_mul]
        have product := Arithmetic.mul_le_mul_direct (lower 0) (lower 1)
          (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans (lower 0))
        rewrite [Fraction.Field.one_mul] at product
        exact product
      have sourceDefined : source.Defined environment := by
        apply (source.defined_iff environment).mpr
        intro zero
        rewrite [zero] at sourceLower
        exact (by decide : ¬ (1 : Rational) ≤ 0) sourceLower
      have power := Arithmetic.pow_le_pow_direct
        (by decide : (0 : Rational) ≤ 1) sourceLower bank.degree
      rewrite [one_pow] at power
      rewrite [same, bank.result_denominator, Sparse.eval_mul, bank.denominator_eval environment sourceDefined]
      have first := Arithmetic.mul_le_mul_of_nonneg_left_direct power outerNonnegative
      rewrite [Fraction.Field.mul_one_direct] at first
      have second := Arithmetic.mul_le_mul_of_nonneg_right_direct sourceLower
        (outerNonnegative.trans first)
      rewrite [Fraction.Field.one_mul] at second
      exact first.trans second

/-- Actual composition provenance gives the genuine original quotient-partial chain rule. -/
theorem derivative_eval {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    {result : RationalFunction 2} (value : Realization input source result) (environment : Fin 2 → Rational)
    (sourceDefined : source.Defined environment)
    (inputDefined : input.Defined (fun axis => (coordinates axis).eval environment)) (direction : Fin 2) :
    (result.derivative direction).eval environment =
      (input.derivative 0).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (input.derivative 1).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 1).derivative direction).eval environment := by
  cases value with
  | original same =>
      rewrite [same]
      exact input.derivative_eval_compose coordinates environment (source.coordinate_defined environment sourceDefined)
        inputDefined direction
  | guarded bank same => rewrite [same]; exact bank.derivative_eval environment ⟨sourceDefined, inputDefined⟩ direction

/-- Either retained composition recovers exactly the outer domain on its original source-coordinate domains.

Literal and guarded results retain their own denominator exclusions.
The same supplied source domains justify the inverse implication without
constructing either quotient or replacing a retained clearing cache.
-/
theorem defined_iff (value : Realization input source result) (environment : Fin arity → Rational)
    (sourceDefined : source.Defined environment) :
    result.Defined environment ↔ input.Defined (fun axis => (coordinates axis).eval environment) := by
  cases value with
  | original same =>
      rewrite [same]
      exact input.defined_compose_iff coordinates environment (source.coordinate_defined environment sourceDefined)
  | guarded bank same =>
      rewrite [same]
      constructor
      · intro defined
        exact ((bank.defined_iff environment).mp defined).2
      · intro defined
        exact (bank.defined_iff environment).mpr ⟨sourceDefined, defined⟩

end Realization

end Purelib.RationalFunctions.Multivariate.RationalFunction.Composition

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Composition.Realization

open Purelib.Data.Rat.Fraction (Rational)

/-- Either retained composition has the full ordered second quotient-chain reading on its actual domains.

The original source clearing and outer quotient define both the saved
result and its literal coefficient comparison. Their finite formal identity
retains all four Hessian and both inner-second terms without reconstructing
the guarded result or any derivative cache.
-/
theorem second_derivative_eval {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    {input result : RationalFunction 2} (value : Realization input source result) (environment : Fin 2 → Rational)
    (sourceDefined : source.Defined environment)
    (inputDefined : input.Defined (fun axis => (coordinates axis).eval environment)) (outer inner : Fin 2) :
    ((result.derivative inner).derivative outer).eval environment =
      ((input.derivative 0).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      ((input.derivative 0).derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative outer).eval environment * ((coordinates 0).derivative inner).eval environment +
      (((input.derivative 1).derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment +
        ((input.derivative 1).derivative 1).eval (fun index => (coordinates index).eval environment) *
          ((coordinates 1).derivative outer).eval environment * ((coordinates 1).derivative inner).eval environment) +
      ((input.derivative 0).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 0).derivative inner).derivative outer).eval environment +
        (input.derivative 1).eval (fun index => (coordinates index).eval environment) *
          (((coordinates 1).derivative inner).derivative outer).eval environment) := by
  have coordinatesDefined := source.coordinate_defined environment sourceDefined
  exact (value.identity.second_derivative_eval outer inner environment
    (value.defined environment sourceDefined inputDefined)
    (input.defined_compose coordinates environment coordinatesDefined inputDefined)).trans
      (input.derivative_eval_second_compose coordinates environment coordinatesDefined inputDefined outer inner)

end Purelib.RationalFunctions.Multivariate.RationalFunction.Composition.Realization
