module

public import Purelib.Polynomial.Multivariate.Rational.Substitution
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Evaluation

/-!
# Composition of original multivariate rational functions

The original sparse numerator and denominator are substituted separately using
the actual rational coordinate owners. Their same retained readings then form
the quotient. Domain and evaluation laws require the original coordinate denominator domains
and the original outer denominator condition at their actual image.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

variable {arity targetArity : Nat}

/-- Compose the same original numerator and denominator with the supplied rational coordinate expressions. -/
@[expose] def compose (input : RationalFunction arity) (coordinates : Fin arity → RationalFunction targetArity) :
    RationalFunction targetArity :=
  let numerator := input.numerator.substitute coordinates
  let denominator := input.denominator.substitute coordinates
  div numerator denominator

/-- Unit readings of every original coordinate denominator identify the actual composed denominator exactly.

The original coordinate quotients and original unreduced composition remain
unchanged. Their finite substitution denominators read one at the supplied
environment, so the displayed result denominator reads the original outer
denominator at the actual coordinate image, including an outer zero.
-/
theorem compose_denominator_of_unit_coordinates (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (unit : ∀ index, (coordinates index).denominator.eval environment = 1) :
    (input.compose coordinates).denominator.eval environment =
      input.denominator.eval (fun index => (coordinates index).eval environment) := by
  change (Sparse.mul (input.numerator.substitute coordinates).denominator
    (input.denominator.substitute coordinates).numerator).eval environment = _
  rewrite [Sparse.eval_mul, Sparse.substitute_denominator_eq_one _ _ _ unit,
    Sparse.substitute_numerator_of_unit_denominators _ _ _ unit]
  exact Fraction.Field.one_mul _

/-- The original literal composition denominator dominates the nonnegative outer denominator reading.

Every supplied original coordinate denominator must read at least one. The
actual finite substitution denominators then contribute factors at least
one, retaining their original unreduced quotient construction.
-/
theorem compose_denominator_lower (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (lower : ∀ index, 1 ≤ (coordinates index).denominator.eval environment)
    (outerNonnegative : 0 ≤ input.denominator.eval (fun index => (coordinates index).eval environment)) :
    input.denominator.eval (fun index => (coordinates index).eval environment) ≤
      (input.compose coordinates).denominator.eval environment := by
  have defined : ∀ index, (coordinates index).Defined environment := by
    intro index zero
    have impossible := lower index
    rewrite [zero] at impossible
    exact (by decide : ¬ (1 : Rational) ≤ 0) impossible
  have numeratorLower := input.numerator.substitute_denominator_one_le coordinates environment lower
  have denominatorLower := input.denominator.substitute_denominator_one_le coordinates environment lower
  change _ ≤ (Sparse.mul (input.numerator.substitute coordinates).denominator
    (input.denominator.substitute coordinates).numerator).eval environment
  rewrite [Sparse.eval_mul, numerator_eval _ environment
    (input.denominator.substitute_defined coordinates environment defined),
    Sparse.substitute_eval input.denominator coordinates environment defined]
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower outerNonnegative
  rewrite [Fraction.Field.mul_one_direct] at first
  have second := Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorLower
    (outerNonnegative.trans first)
  rewrite [Fraction.Field.one_mul] at second
  exact first.trans second

/-- Rational composition retains every original coordinate domain and the outer denominator at the actual image. -/
theorem defined_compose (input : RationalFunction arity) (coordinates : Fin arity → RationalFunction targetArity)
    (environment : Fin targetArity → Rational) (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (inputDefined : input.Defined (fun index => (coordinates index).eval environment)) :
    (compose input coordinates).Defined environment := by
  dsimp only [compose]
  apply defined_div _ _ _ (Sparse.substitute_defined input.numerator coordinates environment coordinatesDefined)
  rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined]
  exact inputDefined

/-- The actual composed quotient reads the original outer function at the same original rational coordinate readings. -/
theorem eval_compose (input : RationalFunction arity) (coordinates : Fin arity → RationalFunction targetArity)
    (environment : Fin targetArity → Rational) (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (inputDefined : input.Defined (fun index => (coordinates index).eval environment)) :
    (compose input coordinates).eval environment = input.eval (fun index => (coordinates index).eval environment) := by
  have denominatorNonzero : (input.denominator.substitute coordinates).eval environment ≠ 0 := by
    rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined]
    exact inputDefined
  dsimp only [compose]
  rewrite [eval_div _ _ _ (Sparse.substitute_defined input.denominator coordinates environment coordinatesDefined)
    denominatorNonzero, Sparse.substitute_eval input.numerator coordinates environment coordinatesDefined,
    Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined]
  rfl

private theorem chainQuotients (n q nx qx ny qy dx dy : Rational) (nonzero : q ≠ 0) :
    ((nx * dx + ny * dy) * q - n * (qx * dx + qy * dy)) / (q * q) =
      ((nx * q - n * qx) / (q * q)) * dx + ((ny * q - n * qy) / (q * q)) * dy := by
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
  calc
    _ = (nx * dx + ny * dy) * q - n * (qx * dx + qy * dy) :=
      Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero
    _ = (((nx * q - n * qx) / (q * q)) * (q * q)) * dx +
        (((ny * q - n * qy) / (q * q)) * (q * q)) * dy := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
      ring1
    _ = _ := by ring1

/-- The actual rational quotient composition obeys the two-coordinate chain rule on its original domains.

The original numerator and denominator substitution partials obey their sparse
chain rules. Applying the actual quotient rule and cancelling its same original
nonzero denominator gives the original outer partials at the actual image.
-/
theorem derivative_eval_compose (input : RationalFunction 2) (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (inputDefined : input.Defined (fun index => (coordinates index).eval environment)) (direction : Fin 2) :
    ((compose input coordinates).derivative direction).eval environment =
      (input.derivative 0).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (input.derivative 1).eval (fun index => (coordinates index).eval environment) *
        ((coordinates 1).derivative direction).eval environment := by
  have numeratorDefined := Sparse.substitute_defined input.numerator coordinates environment coordinatesDefined
  have denominatorDefined := Sparse.substitute_defined input.denominator coordinates environment coordinatesDefined
  have denominatorNonzero : (input.denominator.substitute coordinates).eval environment ≠ 0 := by
    rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined]
    exact inputDefined
  dsimp only [compose]
  rewrite [derivative_eval_div direction environment _ _ numeratorDefined denominatorDefined denominatorNonzero,
    Sparse.derivative_substitute input.numerator coordinates environment coordinatesDefined direction,
    Sparse.derivative_substitute input.denominator coordinates environment coordinatesDefined direction,
    Sparse.substitute_eval input.numerator coordinates environment coordinatesDefined,
    Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined,
    eval_derivative 0, eval_derivative 1]
  exact chainQuotients _ _ _ _ _ _ _ _ inputDefined

/-- Contract the four ordered scalar Hessian readings and the two coordinate second variations. -/
private def secondChain (xx yx xy yy x y ax bx ay byValue axy bxy : Rational) : Rational :=
  xx * ax * ay + yx * bx * ay + (xy * ax * byValue + yy * bx * byValue) + (x * axy + y * bxy)

set_option genInjectivity false in
/-- Value, first partials, and ordered second partials of a bivariate scalar jet. -/
private structure ScalarJet2 where
  /-- Function value. -/
  val : Rational
  /-- First partial with respect to the first coordinate. -/
  dx : Rational
  /-- First partial with respect to the second coordinate. -/
  dy : Rational
  /-- Second partial with respect to `(0, 0)`. -/
  dxx : Rational
  /-- Mixed second partial with respect to `(1, 0)`. -/
  dyx : Rational
  /-- Mixed second partial with respect to `(0, 1)`. -/
  dxy : Rational
  /-- Second partial with respect to `(1, 1)`. -/
  dyy : Rational

set_option genInjectivity false in
/-- First and second directional variations of two coordinate functions. -/
private structure CoordVariation2 where
  /-- Outer derivative of the first coordinate. -/
  ax : Rational
  /-- Outer derivative of the second coordinate. -/
  bx : Rational
  /-- Inner derivative of the first coordinate. -/
  ay : Rational
  /-- Inner derivative of the second coordinate. -/
  byValue : Rational
  /-- Second derivative of the first coordinate. -/
  axy : Rational
  /-- Second derivative of the second coordinate. -/
  bxy : Rational

/-- The original first and second quotient equations contract to the same coordinate second chain equation. -/
private theorem chainSecondRelation (f q n : ScalarJet2) (c : CoordVariation2)
    (first : f.dx * q.val + f.val * q.dx = n.dx) (second : f.dy * q.val + f.val * q.dy = n.dy)
    (xx : f.dxx * q.val + f.dx * q.dx + (f.dx * q.dx + f.val * q.dxx) = n.dxx)
    (yx : f.dyx * q.val + f.dx * q.dy + (f.dy * q.dx + f.val * q.dyx) = n.dyx)
    (xy : f.dxy * q.val + f.dy * q.dx + (f.dx * q.dy + f.val * q.dxy) = n.dxy)
    (yy : f.dyy * q.val + f.dy * q.dy + (f.dy * q.dy + f.val * q.dyy) = n.dyy) :
    secondChain f.dxx f.dyx f.dxy f.dyy f.dx f.dy c.ax c.bx c.ay c.byValue c.axy c.bxy * q.val +
      (f.dx * c.ay + f.dy * c.byValue) * (q.dx * c.ax + q.dy * c.bx) +
      ((f.dx * c.ax + f.dy * c.bx) * (q.dx * c.ay + q.dy * c.byValue) +
        f.val * secondChain q.dxx q.dyx q.dxy q.dyy q.dx q.dy c.ax c.bx c.ay c.byValue c.axy c.bxy) =
      secondChain n.dxx n.dyx n.dxy n.dyy n.dx n.dy c.ax c.bx c.ay c.byValue c.axy c.bxy := by
  dsimp only [secondChain]
  calc
    _ = (f.dxx * q.val + f.dx * q.dx + (f.dx * q.dx + f.val * q.dxx)) * c.ax * c.ay +
        (f.dyx * q.val + f.dx * q.dy + (f.dy * q.dx + f.val * q.dyx)) * c.bx * c.ay +
        ((f.dxy * q.val + f.dy * q.dx + (f.dx * q.dy + f.val * q.dxy)) * c.ax * c.byValue +
          (f.dyy * q.val + f.dy * q.dy + (f.dy * q.dy + f.val * q.dyy)) * c.bx * c.byValue) +
        ((f.dx * q.val + f.val * q.dx) * c.axy + (f.dy * q.val + f.val * q.dy) * c.bxy) := by ring1
    _ = _ := by rewrite [first, second, xx, yx, xy, yy]; rfl

/-- Cancel the same two retained scalar tail occurrences from an original second quotient equation. -/
private theorem secondCancel (left right first second : Rational)
    (equality : left + first + second = right + first + second) : left = right := by
  calc
    left = (left + first + second) - first - second := by ring1
    _ = (right + first + second) - first - second :=
      congrArg (fun value : Rational => value - first - second) equality
    _ = right := by ring1

/-- The actual rational quotient composition has the full ordered second chain reading on its original domains.

The genuine second sparse substitution laws differentiate the same original
numerator and denominator. Their actual quotient equation and the original
outer quotient's first and second denominator equations derive all four
Hessian and both coordinate second-partial occurrences.
-/
theorem derivative_eval_second_compose (input : RationalFunction 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (inputDefined : input.Defined (fun index => (coordinates index).eval environment)) (outer inner : Fin 2) :
    (((compose input coordinates).derivative inner).derivative outer).eval environment =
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
  have numeratorDefined := Sparse.substitute_defined input.numerator coordinates environment coordinatesDefined
  have denominatorDefined := Sparse.substitute_defined input.denominator coordinates environment coordinatesDefined
  have denominatorNonzero : (input.denominator.substitute coordinates).eval environment ≠ 0 := by
    rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined]
    exact inputDefined
  have relation := derivative_eval_second_div_relation outer inner environment _ _
    numeratorDefined denominatorDefined denominatorNonzero
  change (((compose input coordinates).derivative inner).derivative outer).eval environment *
      (input.denominator.substitute coordinates).eval environment +
    ((compose input coordinates).derivative inner).eval environment *
      ((input.denominator.substitute coordinates).derivative outer).eval environment +
    (((compose input coordinates).derivative outer).eval environment *
        ((input.denominator.substitute coordinates).derivative inner).eval environment +
      (compose input coordinates).eval environment *
        (((input.denominator.substitute coordinates).derivative inner).derivative outer).eval environment) =
      (((input.numerator.substitute coordinates).derivative inner).derivative outer).eval environment at relation
  rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined,
    derivative_eval_compose input coordinates environment coordinatesDefined inputDefined inner,
    derivative_eval_compose input coordinates environment coordinatesDefined inputDefined outer,
    eval_compose input coordinates environment coordinatesDefined inputDefined,
    Sparse.derivative_substitute input.denominator coordinates environment coordinatesDefined outer,
    Sparse.derivative_substitute input.denominator coordinates environment coordinatesDefined inner,
    Sparse.derivative_substitute_second input.denominator coordinates environment coordinatesDefined outer inner,
    Sparse.derivative_substitute_second input.numerator coordinates environment coordinatesDefined outer inner]
      at relation
  have candidate := chainSecondRelation ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ ⟨0, _, _, _, _, _, _⟩
    ⟨(((coordinates 0).derivative outer).eval environment),
      (((coordinates 1).derivative outer).eval environment),
      (((coordinates 0).derivative inner).eval environment),
      (((coordinates 1).derivative inner).eval environment),
      ((((coordinates 0).derivative inner).derivative outer).eval environment),
      ((((coordinates 1).derivative inner).derivative outer).eval environment)⟩
    (derivative_eval_denominator 0 _ input inputDefined)
    (derivative_eval_denominator 1 _ input inputDefined)
    (derivative_eval_second_denominator 0 0 _ input inputDefined)
    (derivative_eval_second_denominator 1 0 _ input inputDefined)
    (derivative_eval_second_denominator 0 1 _ input inputDefined)
    (derivative_eval_second_denominator 1 1 _ input inputDefined)
  dsimp only [secondChain] at candidate
  apply Fraction.Field.mul_right_cancel_of_ne inputDefined
  have equality := relation.trans candidate.symm
  exact secondCancel _ _ _ _ equality

/-- Unit coordinate denominators retain the complete composed numerator and denominator tables.

Both tables are the original polynomial-coordinate compositions of the
supplied quotient. The original rational composition is unchanged, and
neither outer nor composed denominator is assumed nonzero.
-/
theorem compose_of_unit_coordinates (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    input.compose coordinates =
      ⟨input.numerator.compose (fun index => (coordinates index).numerator),
        input.denominator.compose (fun index => (coordinates index).numerator)⟩ := by
  dsimp only [compose]
  rewrite [Sparse.substitute_of_unit_coordinates input.numerator coordinates unit,
    Sparse.substitute_of_unit_coordinates input.denominator coordinates unit]
  change (⟨(input.numerator.compose (fun index => (coordinates index).numerator)) * 1,
      1 * (input.denominator.compose (fun index => (coordinates index).numerator))⟩ :
    RationalFunction targetArity) = _
  rewrite [mul_one, one_mul]
  rfl

/-- An original finite coefficient identity survives the same unit-denominator coordinate substitution.

The proof transports the complete original polynomial cross-product
certificate through finite convolution-preserving composition. It uses
neither transitivity of raw quotient identities nor evaluation extensionality.
-/
theorem Identity.compose_of_unit_coordinates {left right : RationalFunction arity}
    (identity : left.Identity right) (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    (left.compose coordinates).Identity (right.compose coordinates) := by
  have product : Sparse.mul left.numerator right.denominator = Sparse.mul right.numerator left.denominator :=
    Sparse.ext (fun index => congrArg
      (Purelib.Polynomial.Multivariate.Terms.coefficient index) identity)
  have composed := congrArg (fun polynomial : Sparse Rational arity =>
    polynomial.compose (fun index => (coordinates index).numerator)) product
  rewrite [Sparse.compose_mul, Sparse.compose_mul] at composed
  rewrite [RationalFunction.compose_of_unit_coordinates left coordinates unit,
    RationalFunction.compose_of_unit_coordinates right coordinates unit]
  exact congrArg Sparse.terms composed

/-- Unit-denominator substitution preserves the complete original quotient multiplication procedure. -/
theorem compose_mul_of_unit_coordinates (left right : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    (mul left right).compose coordinates = mul (left.compose coordinates) (right.compose coordinates) := by
  rewrite [compose_of_unit_coordinates, compose_of_unit_coordinates, compose_of_unit_coordinates]
  change (⟨(Sparse.mul left.numerator right.numerator).compose _,
    (Sparse.mul left.denominator right.denominator).compose _⟩ : RationalFunction targetArity) = _
  rewrite [Sparse.compose_mul, Sparse.compose_mul]
  rfl
  all_goals exact unit

/-- Unit-denominator substitution preserves the complete original quotient subtraction procedure. -/
theorem compose_sub_of_unit_coordinates (left right : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    (sub left right).compose coordinates = sub (left.compose coordinates) (right.compose coordinates) := by
  rewrite [compose_of_unit_coordinates, compose_of_unit_coordinates, compose_of_unit_coordinates]
  change (⟨(Sparse.add (Sparse.mul left.numerator right.denominator)
      (Sparse.mul right.numerator.neg left.denominator)).compose _,
    (Sparse.mul left.denominator right.denominator).compose _⟩ : RationalFunction targetArity) = _
  rewrite [Sparse.compose_add, Sparse.compose_mul, Sparse.compose_mul, Sparse.compose_neg, Sparse.compose_mul]
  rfl
  all_goals exact unit

/-- Unit-denominator substitution preserves the exact original constant quotient. -/
theorem compose_constant_of_unit_coordinates (value : Rational)
    (coordinates : Fin arity → RationalFunction targetArity)
    (unit : ∀ index, (coordinates index).denominator = Sparse.constant 1) :
    (constant value).compose coordinates = constant value := by
  rewrite [compose_of_unit_coordinates (constant value) coordinates unit]
  change (⟨(Sparse.constant value).compose _, (Sparse.constant (1 : Rational)).compose _⟩ :
    RationalFunction targetArity) = _
  rewrite [Sparse.compose_constant, Sparse.compose_constant]
  rfl

/-- Literal composition excludes exactly the outer denominator on the supplied original coordinate domains.

The retained unreduced composition may omit an unused coordinate guard.
The coordinate domains therefore remain explicit; its own denominator
exclusion then recovers the outer domain at the actual coordinate image.
-/
theorem defined_compose_iff (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment) :
    (input.compose coordinates).Defined environment ↔
      input.Defined (fun index => (coordinates index).eval environment) := by
  constructor
  · intro defined zero
    apply defined
    change (Sparse.mul (input.numerator.substitute coordinates).denominator
      (input.denominator.substitute coordinates).numerator).eval environment = 0
    rewrite [Sparse.eval_mul, numerator_eval _ environment
      (Sparse.substitute_defined input.denominator coordinates environment coordinatesDefined),
      Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined, zero,
      Fraction.Field.zero_mul_direct]
    exact Fraction.Field.mul_zero_direct _
  · exact defined_compose input coordinates environment coordinatesDefined

end Purelib.RationalFunctions.Multivariate.RationalFunction

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original literal rational composition retains both ordered substitution-denominator factors.

The outer denominator is evaluated at the actual supplied coordinate
readings. Both original term tables contribute their own monomial factors;
true inner-coordinate domains are retained separately, including when the
outer denominator vanishes. No pole or common factor is cancelled.
-/
theorem compose_denominator {arity targetArity : Nat} (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction targetArity) (environment : Fin targetArity → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment) :
    (input.compose coordinates).denominator.eval environment =
      (input.numerator.terms.map (fun term => term.monomial.eval
        (fun index => (coordinates index).denominator.eval environment))).foldr
          (fun first last : Rational => first * last) 1 *
        (input.denominator.eval (fun index => (coordinates index).eval environment) *
          (input.denominator.terms.map (fun term => term.monomial.eval
            (fun index => (coordinates index).denominator.eval environment))).foldr
              (fun first last : Rational => first * last) 1) := by
  change (Sparse.mul (input.numerator.substitute coordinates).denominator
    (input.denominator.substitute coordinates).numerator).eval environment = _
  rewrite [Sparse.eval_mul, Sparse.substitute_denominator]
  have reading := (input.denominator.substitute coordinates).numerator_eval environment
    (input.denominator.substitute_defined coordinates environment coordinatesDefined)
  rewrite [Sparse.substitute_eval input.denominator coordinates environment coordinatesDefined,
    Sparse.substitute_denominator] at reading
  exact congrArg (fun value : Rational =>
    (input.numerator.terms.map (fun term => term.monomial.eval
      (fun index => (coordinates index).denominator.eval environment))).foldr
        (fun first last : Rational => first * last) 1 * value) reading

end Purelib.RationalFunctions.Multivariate.RationalFunction
